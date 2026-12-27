import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s19108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297942731852075089960) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 8117360110635189665818) (lf 97318524477583) (lf 97318524477583)) (lf 8120868889) (lf 70926621089889)) (node (node (lf 83418980732527781374738436) (lf 1062947928283119636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1368215) (lf 990882084149657636) (lf 1368215) (lf 1368215)) (lf 15504023779) (lf 3350935)) (node (node (lf 10805813397) (lf 120958292295760) (lf 10805813397) (lf 10805813397)) (node (lf 70922862469153) (lf 8781650099156684619868) (lf 70922862469153) (lf 70922862469153)) (lf 139104396091565) (lf 3383707)) (node (node (lf 1351717) (lf 1062927584633421838) (lf 1351717) (lf 1351717)) (lf 1925315) (lf 16980582645) (lf 1026927930309902400))) (node (node (node (lf 4630683653) (lf 8412670159695316156468) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 8707863086577828479002) (lf 4362477615) (lf 4362477615)) (lf 1810525) (lf 9482770506747171700928)) (node (node (lf 5838725143) (lf 98417028661280) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 891809488611885104) (lf 16711622837) (lf 16711622837)) (lf 7449927751) (lf 3293511)) (node (node (lf 122606352326811) (lf 666610814739972110) (lf 122606352326811) (lf 122606352326811)) (lf 565315) (lf 131407411994799) (lf 878297595452440606)) (node (node (lf 1026919682631073957) (lf 6493974571253223391252) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 6375989319) (lf 2023639) (lf 1026937276360065108))) (node (node (node (lf 11275534470) (lf 8855473093253559795784) (lf 11275534470) (lf 11275534470)) (node (lf 864788446912544936) (lf 891800691847757856) (lf 864788446912544936) (lf 864788446912544936)) (lf 105785658228184424664121374) (lf 3162395)) (node (node (lf 101715631349909) (lf 990890335318802468) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550774941) (lf 9445795912016963928112) (lf 12550774941) (lf 12550774941)) (lf 8121016361) (lf 3178845)) (node (node (lf 8191210140077751713934) (lf 720654010268516366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7896134315035445444742) (lf 7584194609) (lf 900827139401121836)) (node (node (lf 11342766245) (lf 792714903646765076) (lf 11342766245) (lf 11342766245)) (lf 14430150867) (lf 17249050845) (lf 1035953271707844708))) (node (node (node (lf 927837191354310790) (lf 1112477078420455438) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443154597) (lf 8707863089876363362336) (lf 16443154597) (lf 16443154597)) (lf 6510338081) (lf 3260715)) (node (node (lf 981886983952621714) (lf 1112519961656279088) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592287) (lf 1071986461069115460) (lf 4362592287) (lf 4362592287)) (lf 1941613) (lf 3260781)) (node (node (lf 123705863954589) (lf 8117360104038119899150) (lf 123705863954589) (lf 123705863954589)) (lf 647245) (lf 2007251) (lf 878307492533633076)) (node (node (lf 59926672416805) (lf 8781713109969049321492) (lf 59926672416805) (lf 59926672416805)) (lf 1108007568553951430) (lf 70927023841401) (lf 7822122132363240767512)))) (node (node (node (node (lf 286727) (lf 8412724196293774934056) (lf 286727) (lf 286727)) (node (lf 131404458745999) (lf 9445525683944693301274) (lf 131404458745999) (lf 131404458745999)) (lf 8120770585) (lf 141304358969585)) (node (node (lf 99516071190675) (lf 1112485875318915098) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 1153011673150914596) (lf 1515577) (lf 1515577)) (lf 7315693637) (lf 3522881)) (node (node (lf 1286293) (lf 135805658841168) (lf 1286293) (lf 1286293)) (lf 11806492703664302850080) (lf 9298240007368015970476) (lf 878300893584719896)) (node (node (lf 55528894341157) (lf 8707854072781503954958) (lf 55528894341157) (lf 55528894341157)) (lf 6241787981) (lf 16980549861) (lf 1135014321366990912))) (node (node (node (lf 4765048839) (lf 8855446067257749012544) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 738678305187987488) (lf 4362477609) (lf 4362477609)) (lf 105181121531399715726983244) (lf 3162371)) (node (node (lf 14429659287) (lf 98417028759584) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 999895880608383024) (lf 12416524441) (lf 12416524441)) (lf 1108016365720846502) (lf 3260747)) (node (node (lf 87421577519247) (lf 9445399576558056931342) (lf 87421577519247) (lf 87421577519247)) (lf 1859779) (lf 9372026984762365821102) (lf 1035935127282958366)) (node (node (lf 6912598055) (lf 8117288049742616723476) (lf 6912598055) (lf 6912598055)) (lf 6375989263) (lf 1153058410315284664) (lf 1135023667417153620))) (node (node (node (lf 1409180) (lf 8855446079352376918102) (lf 1409180) (lf 1409180)) (node (lf 483379) (lf 1062937480237973536) (lf 483379) (lf 483379)) (lf 140202699579551) (lf 3293467)) (node (node (lf 1269787) (lf 135801497747504) (lf 1269787) (lf 1269787)) (node (lf 12953428125) (lf 1062958370958917700) (lf 12953428125) (lf 12953428125)) (lf 7584129065) (lf 3293533)) (node (node (lf 35736342749213) (lf 8191075022739054264334) (lf 35736342749213) (lf 35736342749213)) (lf 1646665) (lf 8657969233) (lf 1116999921515298860)) (node (node (lf 12416524453) (lf 9445525680646158417940) (lf 12416524453) (lf 12416524453)) (lf 6241820693) (lf 70927023726687) (lf 1135032463510175844))) (node (node (node (lf 5436219425) (lf 891811142040076302) (lf 5436219425) (lf 5436219425)) (node (lf 93696104730989123072213014) (lf 8117360116132747804708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657838173) (lf 3457327)) (node (node (lf 51129237069845) (lf 16576544836) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 1062958370958999622) (lf 8523341883) (lf 8523341883)) (lf 68727060930661) (lf 3244399)) (node (node (lf 106113677893785) (lf 9445525677347623534606) (lf 106113677893785) (lf 106113677893785)) (lf 647235) (lf 2056419) (lf 1026927929504596020)) (node (node (lf 15906250925) (lf 7305631313796454940698) (lf 15906250925) (lf 15906250925)) (lf 9076798001593970114710) (lf 70927023808625) (lf 7822194192156302082076)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855446056262632734764) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176731410574) (lf 1062934181703090202) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1794139) (lf 141304358904001)) (node (node (lf 810733705035423890) (lf 990890334647713818) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639541) (lf 8781713118765142343716) (lf 8120639541) (lf 8120639541)) (lf 130307497681061) (lf 3227973)) (node (node (lf 18144022454287) (lf 1153042462899437660) (lf 18144022454287) (lf 18144022454287)) (lf 17248559289) (lf 62129856897071) (lf 1035935126880305176)) (node (node (lf 99517145063587) (lf 9445804900524521013262) (lf 99517145063587) (lf 99517145063587)) (lf 7315628109) (lf 16443416757) (lf 1008916280780783688))) (node (node (node (lf 1630343) (lf 8855473088855513284672) (lf 1630343) (lf 1630343)) (node (lf 132503030849709) (lf 792721499911225376) (lf 132503030849709) (lf 132503030849709)) (lf 123709890928797) (lf 3547567)) (node (node (lf 14429708439) (lf 1112518861070893088) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 8191345257408394657840) (lf 4228341787) (lf 4228341787)) (lf 7584145509) (lf 3211601)) (node (node (lf 122608365592731) (lf 693632412504244238) (lf 122608365592731) (lf 122608365592731)) (lf 97926681079912863791333380) (lf 62129856946257) (lf 878307491728326696)) (node (node (lf 15503532199) (lf 6493992585651732906004) (lf 15503532199) (lf 15503532199)) (lf 13893165199) (lf 8523849851) (lf 1144031966183538774))) (node (node (node (lf 13691617436) (lf 9298240000213807661152) (lf 13691617436) (lf 13691617436)) (node (lf 1466515) (lf 8707755003485306273824) (lf 1466515) (lf 1466515)) (lf 9371950412022486253726) (lf 3440927)) (node (node (lf 10404368998033204142098) (lf 135801497845808) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16979959965) (lf 129749620490308) (lf 16979959965) (lf 16979959965)) (lf 8121098281) (lf 3277151)) (node (node (lf 4362346527) (lf 738668409583337486) (lf 4362346527) (lf 4362346527)) (lf 5436416071) (lf 141303419363505) (lf 900827139535339566)) (node (node (lf 3959808045) (lf 8117459186528457113620) (lf 3959808045) (lf 3959808045)) (lf 134155184283858) (lf 141304358887615) (lf 1135033563021803622))) (node (node (node (lf 10403094675) (lf 1062947927880466446) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 891802890871013412) (lf 1515671) (lf 1515671)) (lf 70925010313249) (lf 3424565)) (node (node (lf 88521223397525) (lf 129754385449028) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114341567) (lf 1062970465587003472) (lf 17114341567) (lf 17114341567)) (lf 110016824881924623630630988) (lf 3482023)) (node (node (lf 864779649745649816) (lf 999877188910612494) (lf 864779649745649816) (lf 864779649745649816)) (lf 876635) (lf 1859763) (lf 1135014320561684532)) (node (node (lf 15906218149) (lf 738675005847797786) (lf 15906218149) (lf 15906218149)) (lf 6510272585) (lf 70927023743041) (lf 8855446047466539712540)))) (node (node (node (node (lf 1597587) (lf 9150422825756193669166) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 1062934181703188506) (lf 26941189365801) (lf 26941189365801)) (lf 14832853147) (lf 141304224686273)) (node (node (lf 954862087519273109) (lf 1062947928685772826) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639513) (lf 999895880608284720) (lf 8120639513) (lf 8120639513)) (lf 134155788370084) (lf 3162439)) (node (node (lf 86441664369572614550798358) (lf 5682263785514463297550) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197695649) (lf 110621361578709332567638062) (lf 878307490923020316)) (node (node (lf 810742502202319010) (lf 693635711844433940) (lf 810742502202319010) (lf 810742502202319010)) (lf 5436465223) (lf 974935) (lf 1117002671837872200))) (node (node (node (lf 13355901063) (lf 8265096218100487585864) (lf 13355901063) (lf 13355901063)) (node (lf 106114751766697) (lf 8191147090228696973344) (lf 106114751766697) (lf 106114751766697)) (lf 53332690001951) (lf 3227925)) (node (node (lf 88520954929301) (lf 1112485875990003748) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953542837) (lf 8707863098672456384560) (lf 12953542837) (lf 12953542837)) (lf 8121098343) (lf 3178841)) (node (node (lf 8191075032088930599054) (lf 8781343811501069385742) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 98531217821735768226848834) (lf 7584210993) (lf 1080971124227833896)) (node (node (lf 15503581351) (lf 8191093040436098662420) (lf 15503581351) (lf 15503581351)) (lf 6510223433) (lf 2072701) (lf 1080987068958376032))) (node (node (node (lf 95668115988614) (lf 9372026979807314968678) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416622757) (lf 1071944679627030560) (lf 12416622757) (lf 12416622757)) (lf 70925010329693) (lf 3326245)) (node (node (lf 837756402579759250) (lf 1112511165563125808) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1135009372759752860) (lf 1062970465587003460) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 13282196226605524254760) (lf 3309929)) (node (node (lf 4362346521) (lf 9445471634152094990350) (lf 4362346521) (lf 4362346521)) (lf 5436416069) (lf 140753663525040) (lf 1080971124630487086)) (node (node (lf 1417261) (lf 1062930883168305172) (lf 1417261) (lf 1417261)) (lf 134155184283796) (lf 9445881521099733975230) (lf 1144046259834699888))) (node (node (node (lf 29139004497941) (lf 806234503185203220) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 1062939679261229092) (lf 1466519) (lf 1466519)) (lf 140752589668572) (lf 3506487)) (node (node (lf 10537361557) (lf 140749501890628) (lf 10537361557) (lf 10537361557)) (node (lf 12819226783) (lf 1153043558988234832) (lf 12819226783) (lf 12819226783)) (lf 110016824868412175078228012) (lf 3219847)) (node (node (lf 1335331) (lf 8191246159524894654478) (lf 1335331) (lf 1335331)) (lf 1794253) (lf 8389599349) (lf 900827140743299136)) (node (node (lf 7449485359) (lf 8707601877799440515098) (lf 7449485359) (lf 7449485359)) (lf 8120885273) (lf 70926889590849) (lf 8412490009113151242280))))) (node (node (node (node (node (lf 155653) (lf 9371729708147047514152) (lf 155653) (lf 155653)) (node (lf 105015240155279) (lf 8191147086930162090010) (lf 105015240155279) (lf 105015240155279)) (lf 8120967241) (lf 70926621089857)) (node (node (lf 83418980840616371454885892) (lf 1112518860265586708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023591) (lf 999889283538616356) (lf 2023591) (lf 2023591)) (lf 15369789603) (lf 3408193)) (node (node (lf 1319069) (lf 129754385449040) (lf 1319069) (lf 1319069)) (node (lf 11806208975238511067168) (lf 9445732885811436437596) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 139104127590573) (lf 3408255)) (node (node (lf 29140078370853) (lf 1071934784022380558) (lf 29140078370853) (lf 29140078370853)) (lf 1053962173398220994) (lf 16712114405) (lf 1035935129564659776))) (node (node (node (lf 4630814725) (lf 8412670166292385923136) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 8781713113267584204826) (lf 7583703087) (lf 7583703087)) (lf 68725987057755) (lf 9482770506746634698944)) (node (node (lf 10268893331) (lf 135800424005664) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8707755012281399296048) (lf 12953526441) (lf 12953526441)) (lf 131407143526599) (lf 3162443)) (node (node (lf 88521357582479) (lf 666610815545278478) (lf 88521357582479) (lf 88521357582479)) (lf 581699) (lf 140203773452463) (lf 878307491057238046)) (node (node (lf 1368103) (lf 720657308803399700) (lf 1368103) (lf 1368103)) (lf 7449731143) (lf 2039929) (lf 1035944475614822484))) (node (node (node (lf 13423018118) (lf 8855446078252865290324) (lf 13423018118) (lf 13423018118)) (node (lf 1080961229026328744) (lf 87966299488288) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202833862871) (lf 3195163)) (node (node (lf 12416393365) (lf 96761587064880) (lf 12416393365) (lf 12416393365)) (node (lf 16980074669) (lf 9445804919216218685488) (lf 16980074669) (lf 16980074669)) (lf 6912811049) (lf 3195229)) (node (node (lf 1318945) (lf 7305631307199385174030) (lf 1318945) (lf 1318945)) (lf 8486430125394151096454) (lf 70926084186193) (lf 1026927928967725100)) (node (node (lf 11879653543) (lf 8117360107336654782484) (lf 11879653543) (lf 11879653543)) (lf 14430134419) (lf 16980549869) (lf 1080989262411497539))) (node (node (node (lf 3288604687) (lf 806234502782550030) (lf 3288604687) (lf 3288604687)) (node (lf 16443154581) (lf 8781713116566119088160) (lf 16443154581) (lf 16443154581)) (lf 70925010329681) (lf 3309867)) (node (node (lf 1286173) (lf 108863664209988) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1153051255569743940) (lf 8523358271) (lf 8523358271)) (lf 68726792478821) (lf 3309933)) (node (node (lf 106113677910169) (lf 8191147080333092323342) (lf 106113677910169) (lf 106113677910169)) (lf 630851) (lf 2007219) (lf 900827139937992756)) (node (node (lf 11879686309) (lf 6051252716781923729434) (lf 11879686309) (lf 11879686309)) (lf 1108007568553951382) (lf 70927023841393) (lf 8855301930079440338968)))) (node (node (node (node (lf 286739) (lf 7822203208151649861676) (lf 286739) (lf 286739)) (node (lf 855780697969049742) (lf 84667764604954) (lf 855780697969049742) (lf 855780697969049742)) (lf 12691792315561036808216) (lf 141304358969569)) (node (node (lf 99516339658901) (lf 98416626008090) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 8707854084876131860516) (lf 4362543157) (lf 4362543157)) (lf 7315693605) (lf 3547567)) (node (node (lf 14832345237) (lf 140749501890640) (lf 14832345237) (lf 14832345237)) (lf 141300197744801) (lf 9298226494919463764140) (lf 878307490654584856)) (node (node (lf 88255274378863047984037892) (lf 9445723835731228196878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315529805) (lf 16980549845) (lf 1144021520621748288))) (node (node (node (lf 1171591) (lf 9150593972437638709312) (lf 1171591) (lf 1171591)) (node (lf 7583834161) (lf 8117306070738196004896) (lf 7583834161) (lf 7583834161)) (lf 105180088500219139439820828) (lf 3318163)) (node (node (lf 10671546515) (lf 135800424103968) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 1062946276331094064) (lf 16711622825) (lf 16711622825)) (lf 1108012517094375590) (lf 3293515)) (node (node (lf 122606218076311) (lf 5903651735997144842254) (lf 122606218076311) (lf 122606218076311)) (lf 55531042054213) (lf 9372022478413690945710) (lf 1080971123556745246)) (node (node (lf 11342766243) (lf 8707583860102396117012) (lf 11342766243) (lf 11342766243)) (lf 7449731087) (lf 1153058410315284664) (lf 1035945575126450262))) (node (node (node (lf 1671324) (lf 9150621006130030886998) (lf 1671324) (lf 1671324)) (node (lf 1482931) (lf 1071944679626932256) (lf 1482931) (lf 1482931)) (lf 9371954918371161194702) (lf 3326235)) (node (node (lf 32437673631771) (lf 891811144321777712) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123821) (lf 1071965570347876420) (lf 16980123821) (lf 16980123821)) (lf 8121000009) (lf 3342685)) (node (node (lf 2214846489) (lf 8707583856803861233678) (lf 2214846489) (lf 2214846489)) (lf 44535120453701) (lf 8657969201) (lf 1135014320024813612)) (node (node (lf 12416589993) (lf 81369229721620) (lf 12416589993) (lf 12416589993)) (lf 5704818709) (lf 115457138711704186634747966) (lf 1144039662764933220))) (node (node (node (lf 1204243) (lf 1112497969141694478) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 8191147092427720228900) (lf 1515699) (lf 1515699)) (lf 6510321697) (lf 3178801)) (node (node (lf 51129505521685) (lf 120958292295748) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228243487) (lf 1071965570347958342) (lf 4228243487) (lf 4228243487)) (lf 62129722662957) (lf 3285391)) (node (node (lf 123705863938201) (lf 891790796243107854) (lf 123705863938201) (lf 123705863938201)) (lf 745551) (lf 2056403) (lf 1035935128759353396)) (node (node (lf 15906250925) (lf 720660608143589402) (lf 15906250925) (lf 15906250925)) (lf 5839167561) (lf 70927023808609) (lf 7822203199355556839452)))) (node (node (node (node (lf 1204359) (lf 8486529189186280128556) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 1071941381092048922) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6376104027) (lf 141304358772929)) (node (node (lf 954848893111279762) (lf 1112510064575086618) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362543145) (lf 891809487940780080) (lf 4362543145) (lf 4362543145)) (lf 134706081079461) (lf 3260741)) (node (node (lf 52229017165851) (lf 1112518865231642718) (lf 52229017165851) (lf 52229017165851)) (lf 12953460897) (lf 69826572574767) (lf 1080971123154092056)) (node (node (lf 99517413531813) (lf 5903651739295679725588) (lf 99517413531813) (lf 99517413531813)) (lf 1810637) (lf 991351) (lf 1026930679290298440))) (node (node (node (lf 10134610055) (lf 9150666030031676768320) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783081) (lf 7305703374689027883040) (lf 106114751783081) (lf 106114751783081)) (lf 9298167940976811278492) (lf 3383707)) (node (node (lf 1253401) (lf 1112519960582537248) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 8707854091473201627184) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8121016421) (lf 3244369)) (node (node (lf 122606218043535) (lf 693632413309550606) (lf 122606218043535) (lf 122606218043535)) (lf 97926681115943859833552900) (lf 62129856946225) (lf 900827139132686376)) (node (node (lf 11745419427) (lf 738671707312914452) (lf 11745419427) (lf 11745419427)) (lf 16040845519) (lf 8389615675) (lf 1026943873429831776))) (node (node (node (lf 1171471) (lf 9372026976508780085344) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 990879885126402080) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3490079)) (node (node (lf 10404369013426501148690) (lf 990890336124108848) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 864793395117523100) (lf 130849266335812) (lf 864793395117523100) (lf 864793395117523100)) (lf 8120770601) (lf 3318163)) (node (node (lf 2214830105) (lf 8117306060842591354894) (lf 2214830105) (lf 2214830105)) (lf 5436416071) (lf 132507124990128) (lf 1008913530592428078)) (node (node (lf 1342130966160048162) (lf 8707754996888236507156) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 120960574963860) (lf 141304358756543) (lf 1144040762276560998))) (node (node (node (lf 14161191059) (lf 1153019920428040206) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 90165322743844) (lf 2023609) (lf 2023609)) (lf 8657838161) (lf 3506485)) (node (node (lf 10805813403) (lf 135805524607044) (lf 10805813403) (lf 10805813403)) (node (lf 12819325103) (lf 1071977664975962192) (lf 12819325103) (lf 12819325103)) (lf 110016824881924623630630956) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 1062927584633323534) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12175328519692063703106) (lf 1728691) (lf 878307492936286266)) (node (node (lf 1941677) (lf 738675006653104154) (lf 1941677) (lf 1941677)) (lf 8120967255) (lf 70927023611969) (lf 8412490003615593103390)))) (node (node (node (node (lf 1597603) (lf 8265096203806836424750) (lf 1597603) (lf 1597603)) (node (lf 35737416622125) (lf 1071941381092147226) (lf 35737416622125) (lf 35737416622125)) (lf 14967070875) (lf 141303956250817)) (node (node (lf 1237015) (lf 806234503990509600) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1062946276330995760) (lf 12953526453) (lf 12953526453)) (lf 1099008066820260004) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 5903624714399380570126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 141300197630113) (lf 140203907735783) (lf 1008913529384468508)) (node (node (lf 1026915284316102818) (lf 8117261028144852451348) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6376005711) (lf 2040055) (lf 1135017070347386952))) (node (node (node (lf 13356032135) (lf 8412670170690432434248) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 8707655924293503942688) (lf 132503030833321) (lf 132503030833321)) (lf 69825364451359) (lf 3277077)) (node (node (lf 10268893333) (lf 98417297096740) (lf 10268893333) (lf 10268893333)) (node (lf 12953542829) (lf 8781650074967428808752) (lf 12953542829) (lf 12953542829)) (lf 7584145481) (lf 3211609)) (node (node (lf 8191210140627843104918) (lf 9445426598155821203470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98530627489893313900199942) (lf 70926084202545) (lf 1116999921246863400)) (node (node (lf 8486285992611741450374) (lf 8707601874500905631764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7583965257) (lf 70926889492573) (lf 1117015865977405536))) (node (node (node (lf 113260302033030) (lf 9372063014101892137072) (lf 113260302033030) (lf 113260302033030)) (node (lf 12416622741) (lf 1153009474127659040) (lf 12416622741) (lf 12416622741)) (lf 53332690051105) (lf 3162411)) (node (node (lf 981871590655615122) (lf 1062947930162167856) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1135012671294636188) (lf 1071977664975962180) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 7449976939) (lf 3178861)) (node (node (lf 6510092321) (lf 792711604306575374) (lf 6510092321) (lf 6510092321)) (lf 598085) (lf 2023669) (lf 1116999921649516590)) (node (node (lf 3288703013) (lf 1071938082557263892) (lf 3288703013) (lf 3288703013)) (lf 1761367) (lf 9445881518900173848766) (lf 1135043458626453624))) (node (node (node (lf 46731190542357) (lf 806241100255068180) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 1071946878650187812) (lf 1564839) (lf 1564839)) (lf 123709958095008) (lf 3359035)) (node (node (lf 1286299) (lf 108863664291910) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 1071986461069115472) (lf 17114325167) (lf 17114325167)) (lf 110016824881924623227781164) (lf 3416479)) (node (node (lf 303139) (lf 9445624756539425865742) (lf 303139) (lf 303139)) (lf 1925325) (lf 8389566565) (lf 954870336271843392)) (node (node (lf 26941189316623) (lf 8781388854094412939290) (lf 26941189316623) (lf 26941189316623)) (lf 8120967253) (lf 70926889525345) (lf 8412499016312405999656))))) (node (node (node (node (node (lf 286725) (lf 8412670153098246389800) (lf 286725) (lf 286725)) (node (lf 131403519221903) (lf 8707655920994969059354) (lf 131403519221903) (lf 131403519221903)) (lf 6510157849) (lf 70926620958785)) (node (node (lf 83418980840616371656237060) (lf 806232304564568090) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023575) (lf 1062939679261327396) (lf 2023575) (lf 2023575)) (lf 15504007331) (lf 3440961)) (node (node (lf 14832378013) (lf 135805524607056) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705568800) (lf 8781713149551467921500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9298240007368016167116) (lf 3539327)) (node (node (lf 55528357437477) (lf 1152999578523009038) (lf 55528357437477) (lf 55528357437477)) (lf 1679437) (lf 16712114389) (lf 1080971125838446656))) (node (node (node (lf 4764852231) (lf 8855392024062220468288) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 6493992592248802672672) (lf 35737416605737) (lf 35737416605737)) (lf 68725987057693) (lf 9482770504547611443392)) (node (node (lf 10671562903) (lf 891811143248035872) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 9445624775231123537968) (lf 12953526425) (lf 12953526425)) (lf 131407143297191) (lf 3195211)) (node (node (lf 105014166282383) (lf 8117234003248553295886) (lf 105014166282383) (lf 105014166282383)) (lf 1630403) (lf 9372026984762366017742) (lf 900827138461597726)) (node (node (lf 3154452519) (lf 7305631310497920057364) (lf 3154452519) (lf 3154452519)) (lf 5302181903) (lf 1056889) (lf 1080980471888609364))) (node (node (node (lf 13423149190) (lf 8855464092651374805076) (lf 13423149190) (lf 13423149190)) (node (lf 1080969475564863656) (lf 990879885126303776) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 123710025162911) (lf 3244315)) (node (node (lf 12416458905) (lf 98418102403120) (lf 12416458905) (lf 12416458905)) (node (lf 12953493677) (lf 108857020432452) (lf 12953493677) (lf 12953493677)) (lf 8121098341) (lf 3244381)) (node (node (lf 18144022470681) (lf 720654011073822734) (lf 18144022470681) (lf 18144022470681)) (lf 8486466154191170060422) (lf 70926084186161) (lf 1035935128222482476)) (node (node (lf 101716705222821) (lf 8191147083631627206676) (lf 101716705222821) (lf 101716705222821)) (lf 1744981) (lf 9445872513900345131228) (lf 1080989267981631588))) (node (node (node (lf 5436088335) (lf 806241099852414990) (lf 5436088335) (lf 5436088335)) (node (lf 9002839869819446395028) (lf 792723698934480932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332689952801) (lf 3326251)) (node (node (lf 18143888236565) (lf 135802974158916) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 990900775847329862) (lf 4228341807) (lf 4228341807)) (lf 59930565189677) (lf 3342701)) (node (node (lf 123705863954585) (lf 8707655914397899292686) (lf 123705863954585) (lf 123705863954585)) (lf 745549) (lf 2023635) (lf 954870335466537012)) (node (node (lf 11879686309) (lf 6493974574551758274586) (lf 11879686309) (lf 11879686309)) (lf 1108003719927611542) (lf 70927023841377) (lf 8412724187497681911832)))) (node (node (node (node (lf 548883) (lf 8412499018511429255212) (lf 548883) (lf 548883)) (node (lf 1071961176731410598) (lf 990876586591420442) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12691900407449786056728) (lf 141304358969537)) (node (node (lf 117108525703317) (lf 135800021352474) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 8781641061171104284708) (lf 3825639465) (lf 3825639465)) (lf 6778560549) (lf 3178821)) (node (node (lf 1810589) (lf 1062970470351863900) (lf 1810589) (lf 1810589)) (lf 12953526449) (lf 1957999) (lf 954870333587488792)) (node (node (lf 88255274414894044026257412) (lf 8707863079980758712334) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6241755205) (lf 16443547861) (lf 954873085252239432))) (node (node (node (lf 1237127) (lf 9371954901322555981888) (lf 1237127) (lf 1237127)) (node (lf 91882494649641645491191848) (lf 8191093047033168429088) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 105181121517887267174711324) (lf 3326211)) (node (node (lf 14429642899) (lf 990890335050367008) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1071953475720052784) (lf 16711622809) (lf 16711622809)) (lf 1108016365720617126) (lf 3342667)) (node (node (lf 105014032031887) (lf 6051225688587089690638) (lf 105014032031887) (lf 105014032031887)) (lf 97926681115943860034904130) (lf 1974385) (lf 1116999920575774750)) (node (node (lf 11745435815) (lf 8781370836397368541204) (lf 11745435815) (lf 11745435815)) (lf 14966972615) (lf 136905708437688) (lf 1117010368419266646))) (node (node (node (lf 1671340) (lf 8855464099248444571744) (lf 1671340) (lf 1671340)) (node (lf 1532083) (lf 1153009474127560736) (lf 1532083) (lf 1532083)) (lf 8265145767599913156766) (lf 3490077)) (node (node (lf 50031738724379) (lf 1112497971423395888) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148121757) (lf 120952453726276) (lf 12148121757) (lf 12148121757)) (lf 8120999977) (lf 3162463)) (node (node (lf 35736342749209) (lf 6493992582353198022670) (lf 35736342749209) (lf 35736342749209)) (lf 4899528773) (lf 7583965233) (lf 878304193596047406)) (node (node (lf 828759099802173604) (lf 1062930883168206868) (lf 828759099802173604) (lf 828759099802173604)) (lf 51132995510293) (lf 115457101795695841518534718) (lf 1080990367493259366))) (node (node (node (lf 1812111379) (lf 98415820800014) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 8707655926492527198244) (lf 1564857) (lf 1564857)) (lf 70925010313297) (lf 3375413)) (node (node (lf 10478164982626875818004) (lf 122057803939908) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575599) (lf 8781650087062056714310) (lf 12953575599) (lf 12953575599)) (lf 68727060930605) (lf 3309935)) (node (node (lf 123708011454621) (lf 78070694838286) (lf 123708011454621) (lf 123708011454621)) (lf 876623) (lf 2056371) (lf 1080971125033140276)) (node (node (lf 1417381) (lf 8117288053041151606810) (lf 1417381) (lf 1417381)) (lf 8120885333) (lf 70927023808577) (lf 8265096193911231774748)))) (node (node (node (node (lf 1335431) (lf 8855464070661142249516) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 891797393983979546) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6241869851) (lf 141304224751809)) (node (node (lf 954862087250813074) (lf 999897533902471194) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 96762392510512) (lf 4362543129) (lf 4362543129)) (lf 134156258156770) (lf 3293509)) (node (node (lf 52229017165839) (lf 1071986465699643500) (lf 52229017165839) (lf 52229017165839)) (lf 17248559281) (lf 69826438291503) (lf 1116999920173121560)) (node (node (lf 125905692598437) (lf 6051225691885624573972) (lf 125905692598437) (lf 125905692598437)) (lf 1941709) (lf 1040503) (lf 1035937878545055816))) (node (node (node (lf 11208351879) (lf 9372026958916594040896) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849705) (lf 792721500716531744) (lf 132503030849705) (lf 132503030849705)) (lf 9298154428528259072156) (lf 3162383)) (node (node (lf 2214797333) (lf 1153019921635999776) (lf 2214797333) (lf 2214797333)) (node (lf 16845856923) (lf 8781641067768174051376) (lf 16845856923) (lf 16845856923)) (lf 6913040457) (lf 3260753)) (node (node (lf 122608365592719) (lf 8117261024846317568014) (lf 122608365592719) (lf 122608365592719)) (lf 1630279) (lf 8657969263) (lf 1026927928699289640)) (node (node (lf 15503515811) (lf 738671708118220820) (lf 15503515811) (lf 15503515811)) (lf 14966972559) (lf 17114833147) (lf 1035951072684589152))) (node (node (node (lf 3154370575) (lf 9372063005305799114848) (lf 3154370575) (lf 3154370575)) (node (lf 11363716797751741530148) (lf 999887084515360800) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6510338141) (lf 3227941)) (node (node (lf 87421711769747) (lf 1112510066051481648) (lf 87421711769747) (lf 87421711769747)) (node (lf 1135012671697354924) (lf 140746078945348) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 13282160192310947151912) (lf 3514795)) (node (node (lf 35736342732825) (lf 8191093037137563779086) (lf 35736342732825) (lf 35736342732825)) (lf 598087) (lf 1153054011731837104) (lf 1026927929101942830)) (node (node (lf 1342130966965354530) (lf 990873288056635412) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 134154714497172) (lf 140203773386943) (lf 1117024662070427760))) (node (node (node (lf 7748434236364146507923) (lf 1153057303823384590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 990882084149559332) (lf 1564851) (lf 1564851)) (lf 6510223393) (lf 3359031)) (node (node (lf 10805813403) (lf 130853897093188) (lf 10805813403) (lf 10805813403)) (node (lf 12819325087) (lf 1153042459476590672) (lf 12819325087) (lf 12819325087)) (lf 110016382146554406048989228) (lf 3449251)) (node (node (lf 1008911880453079192) (lf 1071934784022282254) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1695949) (lf 9224480056518695862450) (lf 1035935129162006586)) (node (node (lf 1433647) (lf 8117306067439661121562) (lf 1433647) (lf 1433647)) (lf 8120885321) (lf 70926889590897) (lf 8855473070163815612446)))) (node (node (node (node (lf 106663500726406) (lf 8855392014166615818286) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737416622121) (lf 1153006175592775706) (lf 35737416622121) (lf 35737416622121)) (lf 14698569883) (lf 141303956119745)) (node (node (lf 2080579607) (lf 806241101060374560) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 1071953475719954480) (lf 12416622761) (lf 12416622761)) (lf 134156258156708) (lf 3227975)) (node (node (lf 88521357615247) (lf 6051198666989325418510) (lf 88521357615247) (lf 88521357615247)) (lf 9445602264933327044768) (lf 132507192058031) (lf 1080971123422527516)) (node (node (lf 1026919682362613922) (lf 8191048004439824875540) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 7449747535) (lf 2089207) (lf 1144024269602144328))) (node (node (node (lf 13490266247) (lf 8855392028460266979400) (lf 13490266247) (lf 13490266247)) (node (lf 132504104607917) (lf 8781442900588476366880) (lf 132504104607917) (lf 132504104607917)) (lf 69825364418591) (lf 3326229)) (node (node (lf 10805780631) (lf 135800692441124) (lf 10805780631) (lf 10805780631)) (node (lf 12953542813) (lf 9445732861622180626480) (lf 12953542813) (lf 12953542813)) (lf 7584145449) (lf 3227993)) (node (node (lf 8191210140627843104910) (lf 6051252710184853962766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 98531217785703672605851654) (lf 62129856716849) (lf 1135014319756378152)) (node (node (lf 1384489) (lf 8781388850795878055956) (lf 1384489) (lf 1384489)) (lf 7584096337) (lf 14020102025499227619436) (lf 1135030264486920288))) (node (node (node (lf 113261375774854) (lf 806225706689396750) (lf 113261375774854) (lf 113261375774854)) (node (lf 101716973625493) (lf 8191345248612301635616) (lf 101716973625493) (lf 101716973625493)) (lf 6510338129) (lf 3195179)) (node (node (lf 981886983952629915) (lf 1112518862144634928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592315) (lf 1062971565098647620) (lf 4362592315) (lf 4362592315)) (lf 893035) (lf 3195245)) (node (node (lf 88521357631641) (lf 7305703364793423233038) (lf 88521357631641) (lf 88521357631641)) (lf 663625) (lf 2056437) (lf 1135014320159031342)) (node (node (lf 7315267629) (lf 1153002877057892372) (lf 7315267629) (lf 7315267629)) (lf 6376054855) (lf 9408965512754617893054) (lf 1144050657881211000))) (node (node (node (lf 46732801155093) (lf 1112485874916261908) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 891802891542118436) (lf 1564823) (lf 1564823)) (lf 1153045214564941984) (lf 3440955)) (node (node (lf 14832345243) (lf 135802974240838) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 1153051255569743952) (lf 17114325151) (lf 17114325151)) (lf 139104396091621) (lf 3539325)) (node (node (lf 11208532131) (lf 990869989521752078) (lf 11208532131) (lf 11208532131)) (lf 1695939) (lf 8389566549) (lf 963877535526600768)) (node (node (lf 7449468943) (lf 792718201376342042) (lf 7449468943) (lf 7449468943)) (lf 6510256153) (lf 70926889525313) (lf 8486285992607378423848))))) (node (node (node (node (node (lf 548869) (lf 8855392010868080934952) (lf 548869) (lf 548869)) (node (lf 131403384938639) (lf 8781442897289941483546) (lf 131403384938639) (lf 131403384938639)) (lf 8120967193) (lf 70926084087873)) (node (node (lf 86321931657363) (lf 806241100657721370) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361316282518) (lf 1071946878650286116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1876069) (lf 3473729)) (node (node (lf 14832378013) (lf 130853897093200) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705503264) (lf 8781713150650979549278) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 8855504637150434525356) (lf 878297595049787416)) (node (node (lf 55528894308389) (lf 8191345238716696985614) (lf 55528894308389) (lf 55528894308389)) (lf 5436448837) (lf 16712114357) (lf 1116999922857476160))) (node (node (node (lf 4764917767) (lf 8412724209487914467392) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 738678304382681120) (lf 4362477613) (lf 4362477613)) (lf 68725718556701) (lf 9482761497348356702400)) (node (node (lf 10268893319) (lf 1112497970349654048) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 990888681219424304) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846534) (lf 3244363)) (node (node (lf 122606352326799) (lf 8707529813608332689422) (lf 122606352326799) (lf 122606352326799)) (lf 1728707) (lf 8855513644349823500462) (lf 1008913529518686238)) (node (node (lf 6912548903) (lf 720657309608706068) (lf 6912548903) (lf 6912548903)) (lf 7449862223) (lf 140754200477940) (lf 1117009268907638868))) (node (node (node (lf 13423149208) (lf 9298239993616737894484) (lf 13423149208) (lf 13423149208)) (node (lf 434227) (lf 999887084515262496) (lf 434227) (lf 434227)) (lf 140202833862815) (lf 3277083)) (node (node (lf 828750302635278484) (lf 96765009756208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980123829) (lf 990900775847247940) (lf 16980123829) (lf 16980123829)) (lf 7584129097) (lf 3277149)) (node (node (lf 2214846493) (lf 8117288046444081840142) (lf 2214846493) (lf 2214846493)) (lf 8486466157489704943750) (lf 62129722499121) (lf 1080971124496269356)) (node (node (lf 11879653541) (lf 8707655917696434176020) (lf 11879653541) (lf 11879653541)) (lf 6241820741) (lf 2089087) (lf 1117018065000661092))) (node (node (node (lf 5436219407) (lf 98415820701710) (lf 5436219407) (lf 5436219407)) (node (lf 516153) (lf 792723699739787300) (lf 516153) (lf 516153)) (lf 6510321745) (lf 3440943)) (node (node (lf 51129505521691) (lf 12013142084) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 999907975236288582) (lf 4228341791) (lf 4228341791)) (lf 68726792478765) (lf 3211631)) (node (node (lf 123708011454623) (lf 8781442890692871716878) (lf 123708011454623) (lf 123708011454623)) (lf 876621) (lf 2023603) (lf 1008913530995081268)) (node (node (lf 1450157) (lf 720660607338283034) (lf 1450157) (lf 1450157)) (lf 1108007568553853078) (lf 70927023841345) (lf 8855473066865280729112)))) (node (node (node (node (lf 548899) (lf 8412670155297269645356) (lf 548899) (lf 548899)) (node (lf 1071953480082833550) (lf 999883785980379162) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12691900407449651839000) (lf 141304358904033)) (node (node (lf 117110136316053) (lf 98416626106394) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 8707863092075386617892) (lf 3825639449) (lf 3825639449)) (lf 59930162274341) (lf 3195205)) (node (node (lf 1302559) (lf 1112518865097424988) (lf 1302559) (lf 1302559)) (lf 12953526433) (lf 69826572574823) (lf 1026927927625547800)) (node (node (lf 95119098552483) (lf 9445795893325266255886) (lf 95119098552483) (lf 95119098552483)) (lf 7315497029) (lf 16443547829) (lf 963880284506996808))) (node (node (node (lf 1368199) (lf 8855464081656258527296) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 8707601881097975398432) (lf 97318524526761) (lf 97318524526761)) (lf 105181121531399715324264476) (lf 3514795)) (node (node (lf 10671546503) (lf 1062947929088426016) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1153018270220681264) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 3178833)) (node (node (lf 122606218076303) (lf 6493947546356924235790) (lf 122606218076303) (lf 122606218076303)) (lf 97926090784102505085681668) (lf 7584211053) (lf 1135014319085289502)) (node (node (lf 11342766215) (lf 9445453623052120358932) (lf 11342766215) (lf 11342766215)) (lf 16040714439) (lf 140754200477880) (lf 1135024766928781398))) (node (node (node (lf 13691617436) (lf 9150666047623862812768) (lf 13691617436) (lf 13691617436)) (node (lf 1466531) (lf 8117459193125526880288) (lf 1466531) (lf 1466531)) (lf 9371954918371161129118) (lf 3359007)) (node (node (lf 50031738707987) (lf 98418102501424) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980025517) (lf 122052099571780) (lf 16980025517) (lf 16980025517)) (lf 8121098313) (lf 3211615)) (node (node (lf 53328528793625) (lf 738668408778031118) (lf 53328528793625) (lf 53328528793625)) (lf 4899528773) (lf 70926083956785) (lf 878307492130979886)) (node (node (lf 3154485283) (lf 1071938082557165588) (lf 3154485283) (lf 3154485283)) (lf 134705007206549) (lf 141304358887647) (lf 1117019164512288870))) (node (node (node (lf 10134659219) (lf 990890333842407438) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 9445525689442251440164) (lf 1515687) (lf 1515687)) (lf 53332555735073) (lf 3391797)) (node (node (lf 1279072873855819802) (lf 135804584968260) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12953575583) (lf 999920069864292432) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 3342703)) (node (node (lf 123708011454617) (lf 990869989521653774) (lf 123708011454617) (lf 123708011454617)) (lf 876611) (lf 1859795) (lf 1116999922052169780)) (node (node (lf 15906218149) (lf 8707583863400931000346) (lf 15906218149) (lf 15906218149)) (lf 5839167513) (lf 70927023743073) (lf 8855392004271011168284)))) (node (node (node (node (lf 1597575) (lf 9150611975841031946284) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 990876586591518746) (lf 1450033) (lf 1450033)) (lf 6376087579) (lf 141304224686305)) (node (node (lf 954862087519248530) (lf 1112511164086730778) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705081) (lf 990888681219326000) (lf 8120705081) (lf 8120705081)) (lf 129757741858980) (lf 3342661)) (node (node (lf 52228882915343) (lf 1112519965682810988) (lf 52228882915343) (lf 52228882915343)) (lf 17248559265) (lf 110620845065368920025317422) (lf 1135014318682636312)) (node (node (lf 125906229469349) (lf 6493947549655459119124) (lf 125906229469349) (lf 125906229469349)) (lf 1695823) (lf 974951) (lf 1080973874818842696))) (node (node (node (lf 13355835527) (lf 9372062987713613070400) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 8117360113933724549152) (lf 132504104607919) (lf 132504104607919)) (lf 1826911) (lf 3178773)) (node (node (lf 10330428900450345598996) (lf 806241101328810020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 9445723854422925869104) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6913040425) (lf 3293521)) (node (node (lf 7010483411371519295630) (lf 8707556835206096961550) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 56630687899719) (lf 7584211025) (lf 1035935127954047016)) (node (node (lf 11745419399) (lf 8117306064141126238228) (lf 11745419399) (lf 11745419399)) (lf 16040714383) (lf 17114816699) (lf 1080987063388209219))) (node (node (node (lf 9961593105864873598982) (lf 9150666049822886068324) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716797751741530132) (lf 1062937480238071840) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 53332690051153) (lf 3309861)) (node (node (lf 102815008792731) (lf 999897535378866224) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671697354908) (lf 999920069864292420) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 13282196226605658472488) (lf 3228009)) (node (node (lf 6509830173) (lf 8707601871202370748430) (lf 6509830173) (lf 6509830173)) (lf 5436416069) (lf 140753663541424) (lf 1035935128356700206)) (node (node (lf 1342130966965370914) (lf 999880487445594132) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1098999269653364884) (lf 9445881521099734106302) (lf 1135039060579942512))) (node (node (node (lf 1220629) (lf 806232304161914900) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 999889283538518052) (lf 1466535) (lf 1466535)) (lf 141302345490593) (lf 3424567)) (node (node (lf 10537361557) (lf 135805658841156) (lf 10537361557) (lf 10537361557)) (node (lf 17114325179) (lf 1062971565098647632) (lf 17114325179) (lf 17114325179)) (lf 110016824881924623630434348) (lf 3187075)) (node (node (lf 1008911880453062808) (lf 1152999578522910734) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1679555) (lf 2007157) (lf 1116999922454822970)) (node (node (lf 3288719375) (lf 8191093043734633545754) (lf 3288719375) (lf 3288719375)) (lf 5839069209) (lf 70926889590881) (lf 6420241649148895789096)))) (node (node (node (node (lf 2483200005) (lf 8855473078959908634670) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688745) (lf 8707854079378573721626) (lf 62125695688745) (lf 62125695688745)) (lf 16846119067) (lf 141303419248833)) (node (node (lf 5838675991) (lf 1112485875721568288) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 1153018270220582960) (lf 12416622745) (lf 12416622745)) (lf 1892455) (lf 3260743)) (node (node (lf 105014166282395) (lf 6493920524759159963662) (lf 105014166282395) (lf 105014166282395)) (lf 1597507) (lf 140203907735727) (lf 1116999920441557020)) (node (node (lf 1026919682631049378) (lf 6051252713483388846100) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5436465167) (lf 2023655) (lf 1008922877850550356))) (node (node (node (lf 13490266265) (lf 8855464086054305038408) (lf 13490266265) (lf 13490266265)) (node (lf 132504104607913) (lf 9445525687243228184608) (lf 132504104607913) (lf 132504104607913)) (lf 105784551419033653416149022) (lf 3490073)) (node (node (lf 10805780629) (lf 98417297195044) (lf 10805780629) (lf 10805780629)) (node (lf 12550840493) (lf 8781713125362212110384) (lf 12550840493) (lf 12550840493)) (lf 8121016393) (lf 3277145)) (node (node (lf 8191210140627843072142) (lf 6493974567954688507918) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127008023060679) (lf 7584194641) (lf 1144021519011135528)) (node (node (lf 3288670245) (lf 792714902841458708) (lf 3288670245) (lf 3288670245)) (lf 101553901350691461298487368) (lf 16980599021) (lf 1144037463741677664))) (node (node (node (lf 113261375897743) (lf 806232303759261710) (lf 113261375897743) (lf 113261375897743)) (node (lf 12148056213) (lf 8707854082677108604960) (lf 12148056213) (lf 12148056213)) (lf 8657838175) (lf 3244331)) (node (node (lf 981886983818403986) (lf 1071955129416925232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592303) (lf 1071978764487606340) (lf 4362592303) (lf 4362592303)) (lf 909419) (lf 3244397)) (node (node (lf 106113677910173) (lf 792711605111881742) (lf 106113677910173) (lf 106113677910173)) (lf 1646790) (lf 2007267) (lf 1144021519413788718)) (node (node (lf 7315234853) (lf 8707854076080038838292) (lf 7315234853) (lf 7315234853)) (lf 122609976533143) (lf 2105473) (lf 1144052856904466556))) (node (node (node (lf 46732801187861) (lf 135799618699284) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 8707755005684329529380) (lf 2023615) (lf 2023615)) (lf 140752589668512) (lf 3506491)) (node (node (lf 10805813397) (lf 990900781685899334) (lf 10805813397) (lf 10805813397)) (node (lf 1581121) (lf 8707863122861712195676) (lf 1581121) (lf 1581121)) (lf 132507057823917) (lf 3359103)) (node (node (lf 1017911383462019235) (lf 999877188910710798) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1794243) (lf 8389566517) (lf 1008913531800387648)) (node (node (lf 91277957943850287122137102) (lf 792718202181648410) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8120868937) (lf 70926889394241) (lf 9150368779262130241576))))))
set_option maxRecDepth 524288 in
private def p19108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x845da401180221a5a5ebc06d01d203425eac0ab015e00725e9c1050726013a5e8c58d07ad139e1c885bb0a8a13ea272c3cd00420e4427384e5085a1b1c5764bcf8c822bb25e6c01300852f2e0bd81d297931a3420a8676978f11542154bc58062007203ac07500392f0e26e817b00221ab25e0c6a90d892efe1ba804a977b19dc36d4bb39766074a5ddc67717731b042154bb7805a01025dac4f5169a2bb25d9c6650d592ec607886f4968307f40e94b0f82fa0072375c0f10dd50c6620d831895db0f3419947018b92145a006cb13082a034400686768df3128419e46a18b921a8237bc1c700811bd603880da8de702fc02040c1840a017205cc0b901820a1a375c07101251b660e181cb050d1b5e1d8803700b51b5619086d88d9b00ac587431987660c6235fc59116810cbe190832e86670c84199432d86420cb2198c321066117362ca85cc8b9716542e5433986460ce219ec32306790956123825486770c8c19d468187322bb2316c6f50c59004634080108ccb1a0433246598d021962325c6810c9518f6340863c8d471be4351464d8daa1932327c7010c9d1af637586be8d571bcc36b46a98de61af234ec6f30d3919de37b86768c531bdc31446a78dee1b321b9c6a906e51a9635383728d471a941b946798d560dca33bc6a306e509a633c82688c5b19dc13440118c5a0042314c62900212eb61c78bac975f03cc025837901b516ae2cd85aa970b186c5a34b678b3e2d9a5bcc3c316f11bee2cf86fa9673166c59c4b438b362d0a59dc59f167512b62cf84ac868f0c941a342b7849a0ada2eec59d0bb9175e2ce85d68b5b166c2d645a78b36169a2edc59d0bb501d612880748957167c2554b0b8b3e2c2a257c59f095d129e2cf84a68953167c2544345864a0d121a0c325068105fe127817e87c316841f043e98b420fa21f1c5a107c50f9e2d083e6806b0edc01a45678ace2e12425c59310951b4637586d08d231a4437986df16311bb62d284d887070ebc1c146d384020a1a2e4c6d30dd914662e48518805b00b40178286975b0cc45d5cb4d09e900d601a820700b904a609482869753198c32446438df2190a5cec1d916651b1e36386eb0d25196e5ce865a967f09b410646e3805601021b4c59b167d0d861b6836906c21b8a1f2c5a107c92e9e0e480c30081005600a819a8ca71b543294ba588d610aa5bfc0a516fd2e8e21586c30d611b7636e86f90d612e861b6836906c22ccc24486db0dbe1bdc379865b0d22074c0028330973f06b410646398de618e2320c641173b1bdc3464b9b818e2cae137820c8dc72ccc24486e316560cb25ccc02b00b92e5e01580448dfb168437e4aed873a0e6c576431988ee0c625cac3290ae92e4e59a86da972302fc02146c38df21b0a5c7c02b00b52e360388b8b8836036a5c4c393020a012a5c3c489091a2a425c2c2770ae212a236cc6d90661191e3758646889f154429443198b9e113a185c30b06320a1a5c1c37717030944127801c9607119c23a8a5c95f30314021445f88be2be422e846716052be622f8af508aa2be222fc45f08e611a45774b7f808a010c15480c696fb048c092828696f71b4c3714b79815a0f8a31fc59d05ee18fa2ecc59d0bb12dde12d80c301210506138826d02811ab6356837296eb1a3c3584b478b362d1a2d7c59b0b5d2dce37c86dc8ceb19d412b45ab855a16aa5b8c2f10c220c72159c24901960aca5b7c24905651bfe38086fe8b53166c15585a896db09f418e4b6b80da0342347c6f90d1d1bf61e083e48d171b3437b86ae8d131a2434586fc8ce31bd4338467b8e0219ea5b4c2f904152d9e0d884aa84670bb40d6823304152d962cd85a896c7166c2d54b6185f6147c0d6821496bf0bec2934257848e095a09ec4ff033904e609c827d027915a62b485c48c6318c43444b5d8b36161c15085a88df7120425546758d0619be37d866e8c7f16dc2ec46338c6619d4134462f8c5e18fa5adc24d0b3a16dc2ba4265849609925acca9b0b762a5a108c4dd09ed083e107827b04212d5e0408b538d2618ee375863a967b106406d455f8b4202a41e083e2893b166c5a944858b362cf20dac59f036a12142544497892e157c24e4b55878e0f2c4924b53855616142d64853905a214c301885496a3163424a4b4f81fe012a36cc69509aa18ae31586d883e307c41ca804c969b1b7c5a5c6f30d212d261c9810b00952d1e15385ae8d771a3c37c86ba8ccf07fc13486670dea19da1a1c32506850f662cd82ab0b5d0f4e1e9856107b12d162ae856b07a11bc60f2804c8cd31bc433444ad836212b25a1c2ab0b592d0604783d4967f0ab42d74b3d855a16b259dc1b9090212a259cc5830b4d2c3e02d805d008a010c05882f905522c3a59bc54116652cd637b865a96670e3c24484f496631bac3634b2f8642123c1984b2d86420e3c24780230661198e315866296571b4c34a4b2980460c84198818d164f1a5432bc6d30cad197637c865c964b137c0fc81d28b5716042d54b23804606fc246818a964301140218b1f8552073234cc6f70d312c7600a8044963714cc27a4b1989ba13d258bc1c7008918d637b8634962b02f41434b138dee190232ac6f30ca92c4624584f4961f167c0d8828682d30a940b480c6961b16742918b0b837212ba425c5970b32212a40cc2dd05be2062584c18f0039) (ReplayFast.packedGroup 6 0xec4192805f11e223cc5688553006a14741a380b1050e0c6c3434b3d80d22922343c05f153601a452480c500810c6e02f8a9b11e607240348a4917f60f8c5bc856f02fe007202fcad106ba017a102c0651491017e568805f12e60194653405f80be1a1c35986a90d6e17243588ad1194614b459e80c115c2081456c804f8726013a102c02b0082081447888f309be2fcc5648beb07621b5c0fa8203014a145c60f831b13992fce26f832317e631fc20a8add184628425e9c38918fd017e568805f08ea292202fcbd300be25ca5e9cad100ca3294524412d804a04b2343cad1040a14b4343897300ca29245c48ad917630e2423383be8d0f2b44102852d0d0e29242318b3d83ce327a343cad1040a14b402f83bf03ce2f4a02fc8f111e6114c02f86870ddf00ac5df815d00b1118e23a83be840b0e741cf839915c225cc1028ac88637127c2508ac900620d1c02083db01660f242054205840a2faa082cc51077d017e568805f15ba118c64e8ae315b20c6c082817680bf049c62e83b5046e017a20ec0711762107459e8bfd07a2024a332c5170cca1bba654c0310685328e6518ca78d962922652cb8908ce2b625e9c38917a62b620bac0b308a605d2651cad1047608d40328973173232861ba804c993f0e140264c9d88ae2b4264dc02b0396070c5be805883ab198c0ea4b8d82060122597c25f03312ca607c8b8c892701bc05d80948923124c248857485b3008c59786950cc62dec247838f02f6077c26e8b2918de13e412982af0b720b6264cc41501ce034236ec6dd09e932061ed8c80992f008c5d64c95974a1b043628b1316960344001832e99270cbc36384289923049c36b4c0796960cb2172c2e503a900e601c8c0687070c941c14341806e0ec41a043e581520f92343c20104062c5219dc3a5067519a622382fd0bb517062e0894f0912255a2e0c48d091625ca2c9c393021a014214cc593053202743164107849a092c08344fb8cd21a1a279c0a7014600721b3c4f306ce13ea083c107062e170416b46b58c8e1ad2647c38f09120d641984c8d8c820342251c4a3068d322e055801c80af00941d2805699130e6c22e83be990f00846384c858b3e16742924c8389b60e7433b444f8b9e113a640c10f089931fe209839b0d450cf6012833c815f02bc0528042963f010c02281ad163d10be598842e809f04340f3804e98fb0f7419dc02506752f5e20a8bd698f70e54636c10300951b2e0818c6c8c97192c3654c79865e1b1c2154c77877e31d661a86b098e70e540254c71870e0cba637c4dd03a931b60f38048977f2efc5cc41eb872a07aa635c3b71731030601580c098d32d740cc4c67835a07325a1c41b01b9189600e8b8103660a1a104c209024a017a311c6250c4616045a14beb806e2faa2e5c5b10b95319652285bb149115862ae856108860f8c13e85d898c7146c2ed4c618b6a176262fc457077d108e21184f08deb19dc36d84f685eb0bd437a4c5d824e05d262dc41b18b303dc37a4c5786e63156598842898a703c409086f498432f1c2098c2098a319dc3574bc380da10545e146e583be0e2c29f84dd091613d462686598cb21b92627c6af077d31360bd818a98971a743594bad864212242a08bac9893106c09f4b2f871e2cba5c6c12f1719311e0e481c1161201bc14347018e0219e2622c1f50a4d2fd65fa843e977b078426d8bbd163530be26e86ad0c9619946174b27964e062a60ec1dd1839199e5d286c7065d0b96172866697e70e8c5f94c438266016a617cc2f01a1310626e81dd177a13d2199c023091e0cca61fc4dd0ced30f66148003177130ee252852a987303dc0254c378692011a61ac4dd0d4530ce5c782f9173104d61da8135171d074e26e81dd03a530c626e81d298530e34614832e8d9b0ec401886cc985f002c0e94c2d872603f40254c2b871a0f345f18c298d8e2f72238c5bb08e210ba601c489175900460bd801086cb01b40108c03182a18dc1b28b1301a1302e0368c0a984f16dc17b85d685eb0bd406f4be380422f8a612c6a7087d308e1da812f171d07ae0f5804c98432cc41b94b7f96fe010a5d2c3c717492c6e2478b1a983f00ac36986d901861b8a1f3c0b107cd2c6e26d8b1a8d770cbc35d840a97731054605845b16262ee260ec4dd166d306e20b8c19874e19da607c02b181e3042366c3410d9a0d0a369c05b0da6017260bc35f162d30561e58c0316a60cba609c63d0d95304601586f6981f016c02e80c301761b4e17c86d2962f00ac58b43c387860f925eec45b17b9303603880de9817044c20b80d09813137c0e946f9876e016a096c3a30df104a6096812898070f2c6014c0780760a1a602c06d0101300e05a808088b311642144c0187ba0ce25ffc2a303992ff6048859101252fee09383b5171d2fe61db803516fa2e3a060c3b701810ce61d184a106712fde1ee833a9683137c0bd8b4097eb1a8c3674bf389be1a8a5f8c56f07c52fbe26f867697c70e345f14bed876e2e3a5f5c3b100b92fa61e5832e97cf0d3c5f2400980120cf25f2c48d06612f8e1e6832e8bbb189c31285b50bb9120624084a897c3016c019828687830f041f14bdf8c8e0dca5eec41308552c560628b14978f104c5e34bdb865e1b4634c868c8d3f10fc368869e979f2f3c5eb4bd983ca01225dac48f02f613e45c981d28d2f)) (q (ReplayFast.packedGroup 6 0x13740ef8bca992b07d42a38c1d891213740ee8c1d000a2eaa4e2cb751659265e59680230b7b123c291c21f0d29148626d8baa86230ec41c3802b068a2e3c5cc810f19860c4451d8383138e2d242788ab3140a0f1c20a80e719290e0e23a810f07620e1c0108c87079602d41b28b4b0d76281435983db025e33d41a38ab9157e1484615838315650c4666183b1064a310c5c78c330622348c1d88b8f19860c442788325188630cc68f44f1864a310c2de431187622e640fa8b8f021e0c946218c33005627146118033062226844f284dd0a7e122401086411756331c51b43118a7e0e1c188899709122de44e183c7082a039c19686c717490c4623a83870042321c1e580b506ca1a543498b4b0d762dec35e86b307b6122426e84f1081e33d41a385b90b46169450381b90a46282428e8287062218824e2c10f070e271451c89a10a7e2e866808c88938b14fc1c3832108ea2714643836516961acc64483bf14062e84679c1d919bb03ec02449c5938a322426e86b10d5e2f4c67989c3185a265a661c3b1171e043c1928c431866330c66e8c231a42348e09981c102fa2cba690c069135627bc3208b7914bd337666183b1171e0c946218c33070e00ac1908d21169201a45308a5f0a9a0e6c22e8c89078e104c35886a30d86137c2158a6301c600d40248ba7188e337409d4d21870e01a44d58a61190e15345ba8c88983b30745c981d28b7b01c42de8ba69a3f00ac09d8cdd188e347608480489a37119458148fd91fa1a52680c6b10d1e321a50ac39b08ca0efa099c02b026628525d3c02b174e04a2573c4df15cd330e47e8695191e001460e86db166a330c0e94a15974e0a1a47ecb7b1839229e1d88d00868b28542cf85a1069200ac1a288a7069a23f268cc48f1a2f0e3c10f48a78b42167c1a4802b068a0d2c45380691199087e0f08b7b09ba087c58cc1dd16312dae0728b6a843f198c32b8c4d043e2f2a688c4151a21285650a8d1700562e0419288fb869a23ea68bc34b1a2a232c03488a49a2b00ac1928b809a271374626865909f11bd626d85330de93446073842a98b301c41bb8379003a31640be81289a1b2a1c54189f3145234344da4d0b83c213746854bbd86422ef2687cc830d5d2cbe0f68b2e9a17342c6824d0d89b62f7a58dc1f903ba2c6a685cb9317952f7e20b8bdf18152f760758bdc9a1301c407b80929a0f01c407c809097bb0f345ee4bf58826116c5fa4b1b98122e4c58d4d05891e078427a4cc383ea2faa573c1f90a2d28561a48d05072e0ec41da835919860c841a78aa115d22b9c2a0838f0912310420b8413142a03f45724d0586922cde0158b8f195a2e62591c1df02f6137459b865916450e0e1c98382988700ac5c040338066310a681ca8118562a0a680c59f0b4200dc1a34cff8406049402c464197c619045eb4cfd873a0e6c58046e3817e1b8a67dc48d183f05ec59342db99162fac10182010dae0ec4192802b19ba1b8c5c080c3183e0b6c67cc59f068d322e0e58beb0406080436b83b1064a03040158b8105b60d1c2cf81b5191533de1af8044981305ec6044cf5873a14dc1df4cf38736339620b86769833104c26f8c18838b07146724cf184a2093406f4cef815602940484ced876a04bc02d4ceb83920102674c02b1721339e2d2840e99cb09640d04ce385b60d1a5f0cb7d17c10b6e2d080b1050d035e16a80d705b5338635b83be8a330e9c28c4c8b8056322c36c4cdf8b121262643c3cb190d337605d86e299a302940634b2780462c9a20ec0f108392f3e0108bce982b008460a469787221a5a5dac38f17690a5e2fc829699070e2c6414bb981ce2ee21b2c0e506c913961b884e499970e3c6654bc7871a2f1a63ec3a518f92f9e0118be696370e3c58d4aed80422bb263fc39519a10cf61d2833c89470ebc2514333871e0cca104c3b704110c66090831897570e3c5d5833096f30e4c63f46fd81521bf22d4c5a116f110662c185a8870710641c14cdb814a04fa66cc2ed042510fe209843e8dd702fc3754b5f96be149266bc0e3009533562a084f49637078458d4cd396ea0efa615c0eb1855033603686950d1a1a4c33186770c76075c066808099a307cc0264ccf8212012a666c46107ba0e8421f4ccb87960cca664c2ad16c9331e0ec8592998b10545d2c38d1749330e015804b177e0dd46568b8e99830f2421546b58d6a302a65fc34b1659195632a865e978f0f1c5e34cbd811200725cac3271729302e0728c0a997703946024cb98b0a169a629c32308260e8433b4c03888e17625fbc41b18a52c9e5938330961f104c60c46898642300a2dec32500762c3a2bcc3a117ed0c162bf8256852f0a5c2bc85b3060a1a242de46158c2a0a9c5b14cb78b662dba65ac2fb0bb50bce17982b6996717f41844cb196ba0f640ce4bc3803e2f0a657c28104292ed60ef84df03fa2ed21f2cb4b0d490476192832707c9004e08e80f3175e012c009837500b532b617c8043008a02bc5bf80c3035a0a1a242c585090932ae140820c994f0aa41434c9d87b20c6e1b4804080bf017c54d88f111e62b4464e806700d225cc524831b076e00ac01a8209162a32961af8042994704745f64c9f84b207240cc4c9d80be154a63fc10d0d0d2c960bd8b2498bb07b40264bf3870214aa343c1ed00a1186630c817686372fac36b82f9006e) (ReplayFast.packedGroup 6 0x136c05588b9165a008c2478b4b17561acc0ec8a15077e013446c845306ea0de422540ab850609fc1068830814723746358bed03ea043c0518d011171028e5bc81ed11aa012408480fb10fa19044444087810e151c3fa806902a622ca043c069116100061a2832101460004555838f010e2ab426d80ab14ce2cb434680af15520e9c67289ff185a2c3c55340af965a1a5433183b5173a2e62055ca35010e2ab40578aa9025207d41d384db071e0c84244852f01562a9c2098c2b0e02270425084f107622a82094c3a709b60e3c015832117d60164550810f08c20f740948bf513822d2455340af810e233c01583b5026a349c5cc820d008206cc59780ae81570e4c5a4804d138207640108baa810f31ac0fa80871a02299a043cbed071e28d40158087155204cc05280ab008206440a58b79154d052e61589c102120242099caa9076e30cc5f68a350276052c61689c118562a9a043c3b7186600d45f688cf184604cc4ff80d1138100060518345010e00021c1c38f132e2a1a043c383067214e4043838f06422efc5cc839706ea013466781d901f6137464b8d0c8a73021c41844f1907e30cc59588408927136c299808a88730c941af4383876a021c5cc4339810e31aa188c54118390976299815383f23072097c0c304b904a605a833881a301b40728c1481130b340ce400380062c4c64c40878a820e0a019c489071e008447e83308003028c1a28a57120600043668033150a125c01181bf091a124c57b84610cce2bc423d83c7185220240a9803f0fc900ce00083b118662fac36b8a570056034457d8539006620fc1068b9f087209bc02084f1018d00ce4818553076230cc5f586d7064a295c0158c230066349c50c804101121f9c0578b3b0c4a2d241a3808715e2111423580e70fe103460878903005600d409780410392349c68f812915ee02ac50c819106ca03444ec400194ae2ba40008a8500460c4457d83a309262bdc23083dd0cce2bc41c683c7082630a419786bb028a30943464667969230b44ec8a1902260d92249c3b518462e3c50c810f06ca27645a48af1071a0f1c20a80e70ccd0c464818d2880032ba452b802b194a02cc0978afb07460c4457b846107ba2de4578838d00010c4657d8a570642308c0578a1916922bc41c6846b078e105407384df177504be48183b717da00d4619810f014a0a1c06189d906ca28640978c2d15ee30ac57840d19692124c6778af1078a038c1c68c3c81470d1418880a301a12b9e20a8c8294c3043c32048599a1e0efa420c02b186610e410680f704ee3164025483f84fa32aa418cb9906ea31723fac5470fe9207e34a8b7b06cd1fd61c18c6a8d73123c59340a38a7e028a0a5c3b717da00d40a584388147028c35c47e784de2cfa205c48f0a4102261da8b99171e00cc09a802b015e022409940af876a2e6401981351735028e015835f0816028c24b8b1f091231ac2a9883e81472e5c154802b015e0dd41be804b009a2c2404380a3018d02be5cb81c1005630cc5c780af0276052c5bf440b972e00ac1da8b9908162c7a35cc02b1949022604481b30339022e011848f03c22eaa044c0c30116022402583770c4912b60f68d1c887711bc5584439986604ec5c7440b8056349c5c18c5c81a30c441a280d080030f1c35d840b00021ae434c8578867300841e586ba829700ac5d380f71706012a07ec393021a012a068c38702961a345a58b130d321acc6928a3b14a215341cc83bf166e298422b8a5f07262d2402589ab01c603f44f7841700da0344087843917da0ce4531414b870e00ac190881f171e2fb402c8397076a154c0fa814b147629445318a610a9a128469684ad035a1fd410684df05f61c0421d885882972fb42a98d2d095a01a45518abf0a6e128442087f5007e052c3f3481f870e00ac0878d25115e28ec528854d17ce0e645178d2b14c6154c2508b3714c234b40e084ad039204a442089ef007e2b9c0558d1f05de0be44188221103d2b9e0c88cd70dce2b9a696c35f172d2cde45783b5166d34ae4578d29876e2cda66bc417070e1b0c3218cd713562d24048809514be038c1e284570855335e5f1806d14be03441c98cd69a4b34940348aa29a4f0ed409a80331a3d2f960118be49a4b34942a98069157e14dc250835f172e12b44204d25876e01a446d8b3786be2cda0c8c19103260074691c37700993486125824f0ac615c424a819c80df02ec03780929a3f07240e08286973b07d466149b181f2037a413c0a5050d097612e8090870707d460e4311870e00ac1a283b106222e3c5cc81f51362209c5368a3b0046123423a83830662271c34a869316962d2432b86630d7a2cc43598ab3078e2e7464a8bcb189a0dc42688ba502a6103a64ac1d91a392e7623a8387142a0efc55c836b18462e940738a04904f0ec45cc8b8f005626c424b838700d228bc01181bf091a153436a8331093e1a543498b4b068e198c315863b0d6613646448a61184611144f7882708ce101c1fd8a5f07262d2402589ab01c63012413c54d145e06fc0fa8809077e06b40e682a306da209c1138bca936307d464a89b11a0228924d8c1f51a0211d4244853f070e26c434a869316962dec59886b3077e0dac68f836d1739347e024804d01c60e4c5d28a6893630e1c643832d13620f1c5a48a689a032cb434a86631987))) (q (q (ReplayFast.packedGroup 6 0x1323f3c7e71731204e01181df1131102e011840a8a0f0ca41bb83810a12337c28347f990261fe4260881691bb28bc6048a6285b70b6c1af470187961c02217c42f17c9236657d8a85085e2f9454248d5855e0b5204ac2cd012923361e583c713bd224e2398ce68c4b18ec312486b88d2339a312c1c7002a068437b8253112505d65f18693166218ec1e6864100da052c0878175010118560fa8b35179506de31281b7050d16ae2d5861502ed15d6434886b0ae922e603880f1012115962b283d0890707d45cc4259862a09120e2c35f18221b5c5f580a50406031c64f8259061a071424184950aba162406b82b705a922ce125824f033122c60bd8c6e913f0d6447d4899891e330c32a8c4c912f071c67b465b89b612242978baa885f196c6044125962e10bc1af80bd02492256247827e810b1a4c31d808487bf2f245f1403980720f7c1a3489381660212448c4f506da0efa40fc48f103e2cb2444c4730a860efa290c4890a41210626d853109ed1f8e26d853109e911361ba844c8e030f1c4d446f584be341a344cbe509af2dd467a44938dae048c092439789ba049a092c02b072e2fec19288a71886049222ac523165910a6015839717f10e0e1d08ce486c309641434339869e2baa0d9c39d09ad049e29f868881a710545e740b9878a0cca002c25b013100061ad800501a600040098a1913fe0e3c43e899713e5001600080d31712210405c86d711122fb424984150fc60e3c190838309b614cc1e3808b14fa0e8c0d981dd03f22ecc3468004817321040008b8901a6043c093888901720d8424984150c821c0407f804903b21bd205cc8890002049c0878841071e2e2406480d3076e0ce446788d1154e299c55484150c820f1c596845513821a4c07f8b31085216e405c433986722102444c87d000121060008b8901a60c84578838d078e105442086d715d221f45428023065e1a345f68afb07462fba420cb8915e210541e3838d120a240c0648321021e049c3208af713b211545a780ff06ea21f45428023065e1a343498b31085216e405c8c1915f51fd60108be880e701cc1e847e3871e0c845338aad15422cb40d9868c89272a045798493154d0d861c783211552299c55683a706c11bd620a838f06420e0c26d853301162a0c1d38b0f03f21bd43468c2f1766109c002c005065d1c061c789d7136a276c1d38bbc81a70d5c0694667829613c63258bd689af136c28b440b8a62102a1b0c41709b6199a1a2c4dd0ccd082633181d28173082401a8be10172096c187809905ae2d1415b42b197c61b1c0a5425d89ba2eaa0a5c415079a03a421540d38002034c0a5838706422fec5c4801304ba0ac435d8a031576119c573853106890ac65588cfd14022ad422e84170a62216212ec013056209721a2c39d189d0ac62a383c708ce13740ee808b06c204a45fd838706420ac41df87e30d62105434789f7112a2f8c1a2899c84bb004c5c4825d17f633f42a383870642135c64486b10d1e2cb4643870113ea22441a2899a84bb2e245fd825c8297034c1c3832117f62e242788abf15722acc0a58ab3078e236c46e8c8718e2271c011834514d913c60098b8909e1190e5ba8c7089e32fec1c3832109e2190c22b839b070e1fd42a683be8feb0e1c19086b10d5e1a3c60c8c87122a245c4f083c7068a31c40118a908c8728845838415073a14f423384df020913c657f8b05143e33f429e841709be314464440d3870e034c32184f08fcf07d468047e3870e0c8426e8c350cee315c358868d077e13a41964643841200d40158bed0246190c5c486bb11aa234c58a88890081190e5fd802b11b2235c58a842f008229ac0de884089e300d410488dd11b600ac5c48bed19462c54559810f140a10bc020864114da06f44e3817b091a325459340d38672034a26bc39b09e2224a251cc7509c50ac644b841508ce31da069c02b171231ac5f68ca3021e048c3fa854d070e22641cd87e708ae0efc358868f190e1abc353843f07ba0f6c35b862b0c861b0c209802b17f600d410483b70286227c19288a7024a0d1c2518b15072e127c28e817f008200740de82a300d6034c01183c718e1034e4fc84d701a60f1c1fc82b108520a5c3f1489f8056274c1af8b90913300ac5fd80350412244c58a842f00822a3c0de87e48fcf00ac01a8209121e2c542178041151606f43f34889837a23544698d1f108229a243ec1ed1719097612e8b009083008c372483183f2137c0bd8bb28feb22644868b830c822d3c44047e7870e1f9624681db183d1a8e35186e68e03105c61a46bb8a7e04a2333c3e5165914e62dd813282530f1c233838706423224358812917a513c6644841718e9138e1cd8c5e88c31acc6444125864a0ec45f586d7024a2df431281b9089716a41a3442f80560e5c6528041064a0ec445386d70382310c0928be0872f0314675434580561b8c05f81c1039232945be86d684ff0e3c1988b4d09f106ce26d83a30ced06461e58cba82a714b4622414b98321a3209acbe3079a03ac2178692826713740ee84f682530dc434786c302170cb42718428815f0e4c08584348147121c196408781ee3032000c3450002021c05140ab965a008c68c869481472414051890904ba2342051c8d106722412043c001114e16742d08345070e021c46e889f119a0e6405188e10a62) (ReplayFast.packedGroup 6 0xf4c038812f0aca07145a2802d0cca023c05d82871a3e05f40ce801d0b1a2e52332c6f507a515962ad85648bdf19942f7882b0be22152303c387174117be2f78607106d199630186010bd220b2053c0a5014e016a320c05d05f2016a2eec58516c915d60b488e689af05a426b806718f61b2c46d44d782d231ec26b840d10e109465a480ff04a1135e0b48c7b11e109462b18573049609441e8809685b7106c126825105b512a60df87e4885b0e545a7440d80b20002189c24d0496079c189433581e6012a120c21504810c4e18982d285b70484070416982d2085c03480671142217c156cc7f0001036607d80d88487191c5eb4169866a090c03288a1066a090c032816903d622bc1c58201114a0ad444d839f197e0d2c3498b31009e079c19c88ad009221dc1e682ad01c60b6c1b8842c866b01640b442db8642013c07d88ad07be2212121c1690ae215b42b1857303d60ad4100887110c615d4433834b197e1a5432b81df091e008c26e8d01189a2eac0fa8242856b079410140d984ea09e4126825101b2312467842ad849a092c2dc85bb116a0c5416a4203838e22ca068c35701a10806192824f04a22f120e2c5630ae60f420b4c8c518fe000443280651139049603882b5136103561c48bd30d62138a060c085065d028e1c88bc280b3016401580a3114e225a004c4db0746145c37386e90cba1a740048c308147028c0928058814701640e38c11014603540e280c103e22f640f28ac900be05a436b41c585b6016206ac059038e080406a805909c20712100c1e51165035660783750de1030619a8c1700b3028c060805911ee1b2c02c80a311d2229c47283a3117a07ac479853103be035447783b5173207d433240d5814623a40f588f30716228c45388e5074611941a980e480b3028c060805911ea016406a8203014600ac0608a7b15960ec45f58c8b03d62e5c61981f504020104570834903be2c541c58cc31496198c59a853f091611d435b86db1121080e05180c115a5070e32c84f481cb077c26e848b0a7e1b741df40d580b2028c06080d50672273a06ac0c10146016453d8ad301aa1b2c52540d58182028c0bd81eb15c2077c191802b07320e2c06a8adf076a33b45cc805b142607d408780e5185e10540278ada81ab0e2c1cc84dd06462f7c5098c2d15b6104c5d981f501f62efa02cc05900562e0c40b40598672016203ac38b07122b6202cc02b00b233fc03a84d7008101d60158cff03861b6202cc07503d6028c53c852f00ea07ac051802b14e6125c35a8059144e26cc1ce838b07621b5c64581f506ba11d405a83bf0d6e1acc2e486a90366127c1a383db081a12cc26080d5088a202203ac07503d6028c01586b500be1b5c645804119a20a940f3824480eb122c29781eb0056030424b86b500b20c9436b8c8b0402010466880a5055a035467681e700ea077c3204075895206d42b7807481ab00ac64580410dae334415682a5014a0164101820107620c940f58497014603044708c2d08f61bbc00e80d5009208c4426882f10ae1774369860514991bbe0da817f17e20d1a369c84d02b620ba35ac02b06be016465688fa8d130034360446186a614dc23083551801199625084df0cca3022230c69d08c1190624587f889af2c5410086ee885f1ad464442db85b62c5a051c0a30673079c68e40cd83be3132051c0a318222f643788375085e05745c740a3819a0ce405180c1150e03040668339014607ac54889bd09ae1374010812689af0764024804d06ea0e4c07d8b8f151a29844fd433986922c5c5cb8c8b03970d641a78a7c81471b2c05141c38386072c0158cff04f20a1464d8be1045e3282051c0cd03d6028c2178a85145226d41c7833901a227ca19ccc23185a340a051c0cd064200ac1c380a309b614c42178339133e135c4dc8ced132a11d467a86b10d5e2dcc5738b33198e26da26bca150d621abc5e98688885f07ac0e24339805610bc1da8ced171e043c26b8021070e0ce464744d793c619040278a2a885f14c41ce84d681470e1c06681eb005610bc4dd89ab110622043788c11038e07941ba8393171e277c052846f0da633d414f86b10342233434780a2885f03340f5842f038b2c5c0f281c4885f0e741c381eb005628bc26f87e7151e33b421747e7864230ac5ef8a8b185a27e2344cc1b136e30b44ca44d7870e321c5a586b3077e322423a8a2c885f28bc06889f882d302940b48244867311d426b40cd8d9600ac06080cd085e0d240228c8b06b20ce2231c4dd1a02077c62681f509ea090e0de852d03ce090a217c42f019a07ac01580c114c62bec4f0838717ca1a4c59881e7009a0e4c582846f17ba052c5838ced144503361ad80cd085f22643f340cd83d6016447d810f019a0e1c1c689d914ae2bc41b28c2d14310336015805911f62dfc1af8c8b0082334414f82a5021e07d40c081eb018203344ec8a5711b20d940ec8cdd143103360158041016606040f5849701820e7421780cd184630b41e98c8707961a545a586630d66123429b83bf1042201468d818311b90336066842f935611d434440cd82f6137c1ce8023064210bc0ec82450a5a321c1e58b4b019a1acc23189ee91f700ac02d86d706ea0d7c026822f0089238602c820300562dfc09d835f014a322c020405980562fac02c835f16fd22661ba881783ce)) (q (ReplayFast.packedGroup 6 0xe2c0b4839d049a092c16b82d30b721f9c36d8b3511be136c13b827505b507be01e852d04ee09d4126824b03de08b446f88cf073a05a426b838b09b6041c18b88d30ace0b5c16985b90fce1b6c59a82db83da083445b8b4105b621945f588ca8acf040c0b4422d807a08b426b84e10aa50e96126824b062e0b5a116c03d0aa600f4483803d0ace158c13b827504d607e410687f70ffa13fc3fd84b30b5a1ffa0f7c03d0ada09dc13a85d70aaa138426b8907119e242c10681f9045a1fdc0f788be845b00f4296827704ea07e43f2820d0fee200c59a85010cd620042f3822c849f135c467413d89c2135c127824b037a06fc45f813d033100f663f86e9074a14b401e4251897e1f1a01ec20110f22e242b5838b00ce00f4206801317f6238c475888b11da1374191839906a6105422b8104807b2e2410085710ac615cc434886f06a61254128886710ba0f5c24483cd0f4220ec5c0803d1a4220140df88628ad708042ec856b11ce227c188487982d21bbc031886d0bb3103447343a58bb20e9402782b50dd2080443c89111202230447f838b07320d4c23980e490f30ad4100852d10f2137444382510912227c0b48bab004622fa43cc4dd0402221c244889f10f62eac0118878910f0e4447388bb11f2238c1cc835308da039243dc4890d2d15d61898574874b17642ac40a386460e9405145d98a5a154446781691712234c0b488db118a0944244887b09ba1a5a16dc32309ee1b6c629867711ae105416d88868ad707dc436444988920bf405885d90ad60fa2175c2eb013a18ca067c0cf18dd220651c8881146d22761948498913716ec4284899864e0ddc21983d6912f106c043489586ee142424d488585da08dc18e408580420f0c1e6808490ab000454d41c18382215200ac0150089142e1bb83810a1506ae1bb81aa85670b9c159488386fa2fca440c45b08ae28d243bca551472019c4a4487188ba2c0a42cca3714a6019c4a346f984161be4106485787261bc242ac17d0335058e0b18cd08e73121c42a84cd098a1ce242ac73b0faa13243e34841884e10943cf483186b60d74474482d83762a742988a948377151c2998ad2835f06ec2528cf6835706bc0d5482b871621623f1cae70db61f8a238c39108e1169e28f820c8b03169c59c85810a0920261db802b006a010c0228641014e329a0d5c1ab0039075626e81d482eb03a40ba46d198fa1b4459647f980462252367c0a50d37111c09d46598cb228bc2468a488cb312242458a268a2f0424639434586b6145a184c0cd0cb22c62001c003155e0d5c54f4003955e2a7c34d8abd105627241a28969165200045048309156e000c55288091059000e1a289690612000c55b43459056272442a839f0d9e1a6c55e882b1392019451f8bf71412105441589c901fe31cc5608321095a0d14537469b905627243fc8a3f01fe2abc1848ab70d362a946398a9f158200c45c883490d751fe63fc883112d11fe61848ab70d362a94001c7f9147e20ac4e483b1171e2104366810f01c603dc1a48a9f0006282234dcaaf0d9e2a7c55788710d362b0c1d0882b13920d2c1848ab710ee25a40328a3f01fe215c63986b1158214c42714877955e20ac4e48841000203dc0f88a09101229ba184c82b061121c6415887113911a6e41589c90d3621c6209885596922ada367c387153d1a6e34d882b13922d2455b838d153d1a6e42a86cf155e1a6c51f806512d22fb40878ccc8d371a6c3fc8969105e2a7a42bc32310ad215642a8969105627241d08323155e019451f80ff10af31cc61a8ac090ab20ac4e48109108331cc0008a9e905720ac54f483783be2d02418c065155d20ae4188a3f155e20ac55b80d1185a2822418c82b17122ada417c34d18f920ae4158aae905b07c4537482b90562af422b835710562af420983cd071a00841908be318f220b4346482b955e0d5c2338be30d262cc434a86631056052c5048121083603cc06e82af009601241ca81d9158221f44588a6e905728fc4158be30d262cc4557806508de25a40a58c23141120b620980e300960e545578ac1073630fa415c357155d208605a8cba81470094051480987120e641918415153e31fc5608cbf07cb13741f247f9953e31ec00046b9871e1ae2184cb4913910c1e125829d050d099e1848267060d199e1c6866681a30e1c068460786ae181a1c1c3230705052e1c6814a8fc70e2c3f147e787162102158c38d0561138e1c484e2852f0b7414b46cd9a2a1b32069c38d01a51f960ed8b24833b0a9c0ce431382060c4a17ac07105e901d61c380748deb0d5c64343c3871a2bb21e0c0b1078102b605683c28ddf05a445446e989ae240a373c111000711ac1e3838d082a2e9463c80030d811b7603882f501750d9608883648db30e242338cc0889f045c20b845d038906ce29881b287670ecc22746d380562be45fc46a183e2103228bc1bf071a1f921e0c445078105d601081748747092c14e8b7c82e302fc080817086772d74048412d825a1a841d1405786f20dd402b8c8106751366244832c880f101c26c43a38a5e128426d83a30a2d0226044819a8b13147c17d85d68ad316242b4849a8d6b19041064235846a2e7a34fc23518cd107e1ca8334824b107c092469d989631f2332c1f30b2515960ed8830838b0ea41ee869f0675067630d8b648177) (ReplayFast.packedGroup 6 0xd7c3ca44c5833a09dc25b81f3098a16943e744c586520c9426284a68a070ca419287c116ce1cd2262c329064a2d9c28d873b0e7a178439f419d86520c940ce84ab04de16ba0cec59b04ee00f425284b703e61f440ce87d30bce2d1c3c1419d896e1f442cd8277007a13143c1819d0a1513160f98327064a17fc3da836919721c443d183ef0f5612f622183e087e71f3c26287c084ef07a40f984bd03e6140c25b81e90652005c19287cd16ce12ac13b826f04f61a7439c83f30f0a0c7425285b502de010225bc1f303d212dc25ec54b0a922a5225bc1f3096e141c25e85a50fa9140e1c0837d190a14d225ec69d0a060a9c3c284bd0e61141e25b838106ee160425b83f3096612c43ea43f385fe07a40f986e107e5140e155869c87e70c9c3ea84910f8e152c2838503118a23241f946e18b4a07ca25bc7f3064a12dc1af82508987130c3b1822d851608b2261c7c9096a1e6a11fc38106fa08fc15188850a55094626182510f25130e25a86e0896f0f643f983250fee12dc26147f7802e1cd4259831b0e751fce1bb84ff00991f9e03e89b28f1f1e643cd85e10f391c262b3874e8c03180439e46fb8652006c63485830931130e261835f0f251b8625987988a6b0c9419484a711ca23dc25085350f991ab60e8875a8d3b0e041bb8b6316ca160c282460386be1e5a0f4c1e91a4517d62fa87d08c031cc42fc873a8beb1f3c2fc87828be31de43cc85f90f35124624887d70faa17e43c245b58b6a1eec3de85f50f7116d62da87d70c021f6a2dac5fb0bee1f52283c5070be2180c3ee45078f1617a43c3449189221e242fa87868923180c2fe87da87e7141c2da849087e30fcc20183f10f590fce3cc83f30f1d102e0d884ae83e70ddc02681e7081607cc33a8a5b0d3a000c000806313090236218808d07a51a7656a840b8d3a102c001469d8cea085c0348a4d03e61a72352c377009a0b24025469d8002019c198422f845e149a343c59107a919d61bb8c6c8cd7005c64e465383be344a2ebc27116d9170e34e8c888b7f105407486d88b5b03d40908b4280e7026403980908b0f0e346494135871a04d22bac1b90df614922b9c3cb13a915c654e81f712e911561548454847f0a8c11f8b708adb160c24a456b946e119c51a45678eba17e43ad429f8392011c58e829f0331092e60386a481530a94176824b050e02a422844fb8c5e02da279c67504cd13961ce882a833b160c0ce40ed996e03b4326867e8233032c08c407b80fe01ec38441b98a4a06e429444d795b2122c53a4127804613740ef812688ab06b4125425780fe095a04ac0950125102e1bb881686630ddc1988817127d0cc64a081f31296135c279893d165a1a5401185671a2d07ce0f98d2283ff25142b384d7128213cc49e802309ca0e1c198869516f6195c22a856b1296033426e81df1a020a4c3fc84f508160b7c0d281ff09f632ca2b5c45503d624fa22ac45518fe252a22ac56709ae2504279893d00460e1c22a450b894a07cc2854567928213cc246893c89e707b469144e589ca252c4a08377065212243c08b51092e1dec5bc8687128e04241e6891a89cb07cc4a0832710c2217c25285170cca142c48d8947079a2f443bd44d792820c944a1834b128912962df85c31729116620985bb08b1108e26e81dd175904661738b6f0232194c33f43a586b2049a1cbc0b5081d0d0e1c4845708260412189c5b305650b6e033894a85b30d6c3fa42d38c8204ea15ac1f7062100ee01d84a5068509fe1c48ba3077d002625081f9001102ae05589e303e209fc4f340ab815631fc4f7426598aa1b82055c0ab13d60d2413289e500ce24ac366835113d102ae05589e684ff09944f289eb000209fa055c2650156279213fc067125509964f5835d13d6016449581eb13de14fc13289e309160e2c13f8993073e279c1908be50d2a1a345a58b7b0d660efc15a81d9009a01241c980e313da13942118676856b27ac0f589ef04ca278c4f3827f1326007c1cb427f93d60d7413289e300b224ac1cf81eb169227bc4f682758716119c072426b89e6031a132c9e70de20e4c4f684ad132627ac0f589ef07160164495839f06ae119c37a8b4b049f1acc29f83be849b0a9c5b2424b85f2209a116c57f04a908562c28cc88407161c1508264826f136c1d586ac81b303642ba810681b3036437481eb020d0366270810700b215c42b1827504f2080c0b486ef10da0ad424d88bf091e077c06c8137111e04440f387f284070c4c08341b3893e06ca083c107116e233c43e8168820f231446780230402232c08381d902d2135c1a58b8909ba123c469827f0b76040c2dc83a50005041e08388cf11b606042b885630936231401e848f03be20540b483bb02060b62083c4e1049d00f610186e9020e00f40ec81dd171a05a446742038406138426b824c8407041c01e821509c2135c0ed88ce820f07ac083803d0dd2080c1898168842b00f40ef86e88407077c45f4107807a0764101403d820e016408381e7020e08b40f586e9056a22fc436824b007a15c42b1827704ea1264473848f042a07f4406424d83e222fa125c03d120e08b60b48313020d07be22d843e820f00f4083827704d6154c0f881cc827b12843ca4107820e07bc01e813d0aa5041e296803d119e135c2708555119e05a4083831711a6040c46f88cf09ae)))) (q (q (q (ReplayFast.packedGroup 6 0x12441948325095e17d40d481a70e12180417d8234816f07cc2488329064a165c2cc85f50f5a146c257844304f6176a04dc1f30bf2023c396809d029a0a54170818505fe124432886850606085c04d851f196a083c21b84cc81370bfc1108708811f07cc0c281af05fe12442fc832505fa058425b8581088e1124631851f0eee1eb42fa884b0e12206412481a9011e1c5414a809f0c5a19f465b80c90e7a04e2047c1f305fe12440d78185088e0bf4052873d027d01ee0f985f905fe0064071807b00ee059424881af030a023c048871517fa024c10981550eee0b7405b872d05fa111c631809a816f0c9c06580ed08420f42047c0e303e605940d7818503120bfc24880770bf20c9405b872d0292061c170808f0dfa1dbc08687ad048e0a2c18287770b320284336866f0b6e18fc319864f0d06162421b811b060607ec3844187829201dc0718019012e1e9c10984270eee0b7406580ec82cb038c00c8165042a2d7404b416581c6006419d409b8bea026c2cb80e303e606bc0c2818905fe124403b85f906520c9c21083cf16b61ddc12482dd021a023c38a829502aa03b4065872d096e0f0428f87ad0e12027c0d484fb04d1043603b80e300321dbc048828b060a19b433d83130e5a02de17e81650d9d026e2cb81f3030a06bc17f84910bf20c9c1e88b450b2215842c4876f0f5a1c24123828b060a0b7c0d4866d0c66028439682fd180501ee07181f30bf20bfc00d837f06ee0c9403d866b013610d43d3842713a20d3c130409b83e617e41e9809b021a1dba04dc0e303e606bc0c2818905fe12442fc8329064e0c94123828b060a19b405b819d0dfa1eb41ea85990aba16342c487c70e120b7c0c3860116ce0aa42fa809b035218ca05bc28b060a19cc31781f30bf206bc0c2832702aa0f542b087ad013e02da03dc07b16ba07cc2fc801b021a08741e587a6843b0c9c2c883d6821b038c1bf8377064e043203dc0e303e617e417f801b06fe0ddc1948327064a01ec219843504c612440c2876f0312091c1458079033a1bf43d683d50b3215742c685890f8e1c2416f81870c022d9c15485f50352026c319866d091a08b204dc09b0142031c0b2872c830f0b7c2cc828b048e061c0d2821d045a19b433786330d06026c05083030e5a050c17e869a80f707cc18d83d300f501fe3b3807f0f3d01ee1b4807a863717e43b7807f07a61e9a03dc07b0eca01e438643018f4a01fc3b642d18a021e2c3c485e50efd098e1bf8377064e10d42c283d484c30d7c2f8421386520c9c1318b5a83130dfc00c80df0b02036a0c2c4c50bf217b43ef410d8d0e10d2044c3290ad9006e00d810d0b3d006e2cf81890d4a006c168878880371a940c281f30036125c3c084d70b76017c3c284b10992134a00dc01b03e606142dc86a509221e1c2f0878b09561e0c2608601038e156200dc185065215b400d83d9011106262cf8213031207cc0c2826103ce2d62130c1f3030a0c040818c6484370c9c19284bc833f005c18d418983e617f40c2819f0436126c0c4805f0b7629d424581df0e85062624d87470f8a1cd427781890ed9086e0f985f90b721a940c284910e92017c2dd81df14e9067e0c2801b033e0984044419f8036086c20c819e843707cc2fc85b90d4a06142488749098a09dc2b3821b038e2d62109c59f05a21cdc109859e84ef0bec28f823484270ddc02681f30fb617b43ef84fd0f7a1a94248801706fa155411d827705f6147c0d6866900b6084a13bc1f30d4a12442aa823b0fb617b43ef84fd0f7a005c1be856708fa058402e872f044209da23ec6a50e7a07fc397844708f915560f987db0bda1f7c27e87bd0d4a12440c287390e2e05ac39e85550ace07fc39782fd014a111c09f45558462155239ec01706fa016c02e851f0cd11ce6059801700811cde2cf87311a460b3439b83d90ee2061424d87c90e7a061c1b483270e721cfe2c283d08e731c5c00c87a9012a1f9a24dc32909351cde0c283290ada006c658419f96ba067a24dc58309351cd608482028e630b442cf418980be29e40c4874685a30b4469141ff82a201540ff46fb81220f522ffc7d50fb217843eb45e786fe161444c45b583e60064048809702de08542da45af802e010a2d2c4e90e85167e1bb804a8aab147c2aa4581888e18fa255c329064a12aa2b8c7c509de1f5a130c3290036125c24a82610331155e2ab85710f7e17843de45718bd617dc3ef45578fb61f742f287ba8a9710043d24535802e0c9467b450b86520c9428e8b0a8a0314043ef85f30f7914062ff85e70f7d13f62ff86050fb506be0d787db0c0a1ef2266c053023513163ee85e70fb512de0f981af0bf2179c33487dc894f15c40fe81f912b5129654b81f712dd0b1e3a7822b0eb109de02a895a8433106437d41e987da1dea0d7c5f90bfe1eea0cec7150bf21c2a0c2c1e9096e09dc0ce81af0a0213f4163832900360c943e787c70e92129c5b3851d0e76066c3ad818504322992163c277035e00f425b81e9098a1334163859d094912ae28d84a6858f13f4280803d03e6141c2f684d309561cdc16388830aad0b1e151801b058e067c34f450786520c943e98b670e7d134e19483250f062d9c39844c589fa00f43e084ab8b3e12920d7c277064a0ca425b819d098a134c253851d095606f400d8017035d134e19287cf09a6) (ReplayFast.packedGroup 6 0x1ec419b8a9312d6019c5624147864a0d7c5b080610c1e1824194832516ce006c00b8043028e05343e784030f6905360a6878708061dfa0a6c4bf0f761d6c1dc822102930d6c54a4147864a1e643c883fb0f1a1bf41f84119807a006c00b837d00ba06b421c811906fa005c02d805d0f3a010c4188454828b1ad41074143952a123c555409592b60d2c4af407b80f601843c4405180c201443ef401b86ee14d400d823b009901f62458a72803714d40de8329064a2d9c0a1801b038e051c0a2803f00fa0fcc3e7814d0e2101f610b838106ee0ca425c84b10fb61c543e38061092e12642ef85090aee16342c782390f4e1dbc0a48786803714d40e3838106ee14d409385050286006c026832506522d9c0de8147028a00fc24e82170472006404a820300fa05543e4407d8962122424687110f461dac03e89ba82ab01842ef870f0f421e043b4857d0293056414a81548287006c19283290a6a2d9c1c0837706fa1f340a487d5024e14143e28489091a071c53f84a1170e08bc026412787020ddc19481270b0606540a14149864a0ca429a8b670f9a12fc25987970f8a071c0b0401b864a0ca429a8b67038e05243e6801b0faa12fc25987970f8a058601f84990e2616342a5401b864a0ca429a8b6702921f343eb81c70036177c10b8019024e1f1425a857b0f2e00fc24e87130f4a348c11c80950f0a080c0ac82950eda055603e84f2829b12642c684010f45052629a832506522d9c0e381bd028e10e40a241478976133c26387cf024e140a0a2c795097212c43cc81270f25050e2848494827304e43a585a50e8d04e62b884ed09d61f22094c4e915f5049e2c1889c807309e401c411985f6169a086c39108b103be1ac8126811302d404440ed854a058a01dc3af007501862dc806081cb0e341ef40cb87162242060c021018103261c580e4816f0e3463c403984e200e2050c0e70dcd027e1ae8892813b0e3c682408f871e342a046c35702510226010819080ef0ca41928b6680c31a9433581f300f601843c385f70efe01dc23f407f822e02aa03bc07b03e61e1c2fb877f00a21e2c221877d00fe1dcc03b808880ff01ec3c381f3092201443c58329064e2d6c613851b0bea12cc1f687810b1a1dea03bc07b00a21e2c0f987870bee1dfc221877d088e01dc04681e880ef0abc03d87230f0e1c640a3807680c301ec030807f011e1dfc1b4870b19720ff43bd408f80fe01ec030808f00a21e2c10d877d06d21dec1f7870a80ff01fc0b6859e80ff01fc5c2806080ff348c030837f06ee0b2416284330b6a179c153801b03e6093434e858300fe17ec38e83010f8a210424489de80ff1ee438d807f0f66210427489de80c31b84030408987f21c2a03bc07b0e461dcc2d987190566032c33e867f0ce219340778421084e1dec044870b021a1d841e9829100ee0c12044c2e70492014403d878b03e61244064829880c301ec352878680a301ec0f985c70112155c05b85ff01da17843c381190ede01440a1816702de05b439687150e3e02741478079060a13ec339405180c20ddc15d82bd00a101860f985e10ede16c42ca837f0652005c1be8019064a1ddc174813902920b2438f80df013e1cec1518b67047e221418e87cf0eb60bbc28a872d00c2032c50381f71271027e2eb857f048e0c94146814d0eb6069404f831d05de1cb415980cb0cfa02ac338862d028a095c05087150f4e1bf43d6409f848e09b4152871500f20c1433682eb013e18ca0a6c28d048e0bb428588850f9e0a940d3871500f20c14336867b0c660acc04fc09f0e5a1eb4222813a829307cc2f087770272175c3b782e90afe091c2d88595064e0c943a4814d0eb60bb428588850f9e09bc14482a3054a0524106873b0e2a19b428681a70dfe17343198437013e0fa43d6414d83e617843a481d10eed052614482a304aa060c39d4139847a08dc35687488233022403d81f301da17843c385c7016e17fc2ab829b0232221415c81f30bc21ddc3ad82c503a21d2208cc1f30bc2050c0b3816f02da1cb438a871f013a046415c8776823316c41938325023210dc21e83e10f59043619386be81db07cc04485c7064a04343d487db002e10e43c780ed008504360f980890b8e0c941af878f01120ffc3ed40b78bd2178c3ed4089968e171c03d801b03e61e2416885e3011e1e143bd808908721e04195877880f70bfc335807b08721f6c0f985f1064a02dc1ff87a901db1bf41fa87ae816f1f6c0f985f108121c5a047c327003208542c285dd016e0a8437d40898112086203dc07b011e0f6403d819f011d022627f8088816f0c9c218873e81370ca4192879516ce1cca047c1f30bf20bfc00b837d0e3e12440c2808f0e5a026c3bb85b70b12018417f8709030a0bdc2db82b701ea07fa04dc08f03e6061417f84910bf2026c0ce80b705260a2c300876f059a1d2413b81d10e1102de0f9810d04920bfc396849101da02dc3a48231002e0df408dc05b041d02de0f98185035e32d422187ad01420bfc1928329161a17d405b82e1092209dc30081a7044a18b43428151060503b60d7816b0e5a0bfc00b837d01d904360d7816b0e5a061417f8491002e0df428f80ed8e1201840ff409b84920bfc0f985f9035e061405b808f0e5a0b842488295013a026c31680c98192146c28f85f503521c22064c1a303e6)) (q (ReplayFast.packedGroup 6 0x1a343318677019e18a204ac64b16d501ee208841500c2280a03bca990002258a030c071010e036c17a813f014a0afc048405d80ba2a5c1e589c280bb0f1c1e489be80ab0d5c1df4051806e2fac1d881f503660d1a01fc47308d22a0200dc0fb18e500661998b4d0139005e398853500360e041be809b003206b402880610226005c176803f032a015403b860d00b90156194832500f62d9c02a407b86520c943ea8b6700f500fe00c801705da044c01f84e100a206b404d801b07020ca41be83250272049c04a80e10faa12545a885750ab6158c3d28d1f19b21004053871281c30e041be83250a8214fc29785751559025609c806106520c94586861309c20ca45a880e109da02543a240e18f721f541fd87a4802f00fc02880610032026c1948325002e04e40938621161a038427687d50f9a12fc30140e18e8a1d1c04ac4b90e91005e0898019035a026c00d838106fa065403b80170a4a026c00c8051007e0384030860b05f6025427081ad0036005c1058001087205644738808802f005c1be81448227044c00c81ad0036045c15581cc822f04741388119022e0b5400c809b00a2018431082fb0c4e06b400d801706fa082c02d84470235046604d803f09c2046424b8138823b00640d6801b0399045e01f8019035a026c00d829d022e064c0e6411787020ca409c81970b1e225201fc11700a2018400c81ad0136006c1bb8017007e09c413682ab053a188431386f9088e013408dc11905ae03ec081813a807f00640d6801b007e073208cc3770582012a08bc03f022700640d6801b17fd00fe1bb8119013601440308117012a0e041bb8505003206b400d837d007e038403b82ab16be044c10540e180c20ca41928621161a038204ac59b0b3a188201fc329064a2c2c0d6820f0002044c5708ad1007e0aac04a403f8a7a00fa08bc38101360ddc2828019035a006c151811719b200044798112822f0a8c1c0809b06ee141400c81ad00360df4642823302271ba400b837d00b600045be8a9b167a2b42070c055012901ee02a807b0f99025607087cc80ab01541f9405d8a4a0832028c09b0fae014411586a50f11014600d809b0fae10e43cd83bb029100fe000882d1535006604d838106fa00642948095023a049c01f838101360ddc08e81270a0a0df400c8529012a006c028813d00ba1f643e9875f022e1f2a02ec09b00320df41c08529012a04740938051027a0ddc282801b00ba044c3e687c50a2a2a742448abe8227006c04d837d070200642948095023a049c1bb850500a204f402e8513157e14fc556405d8eb21d5c3aa850f022501461c083770a0a01441be8529002e017400d861d0236051c3ac87530eae1d5428783bd0251051e1be801700ba006c0a687cd0a2a051a08dc37d070214a43ec87bf02361d7a08ec01900a2026c3528620822f1444089c4e9157d03863ea807b89661f1202ac4b109721f1a01fc7d70fa212c43e44019807e0bc403d811d0c16114c2e985d105ee00641bf82fd01c20df400b805d0136006c09e811700aa1d3c3ac875d0eb61c843a681510a7e0a5a02ac3250d02025400c837f01c20c7c253838702b601544b1896712ba24bc26f834b0226105c08285110a621f443c187cf052e1dd20adc0950e561ca425c872c822f04f41be801700ba27fc556895f1552045c0aa8720823b00fc178807b0ba2025404d801b087204f40ac811d155905660ac87b907721e5a0acc3bb077a1e4201fc6a5007d05560fe81f912bd051e1bb8155155a260c0318055028e29620aac15512ce01a418b833082ab0ddc033806500aa28f40a3c1470e5505361be801700ba006c1bb822302361ed42888aad12ce019402a8a3d0e4e051e0af804a8237088c1de8aad03fa257a04ac329064a102a01fc37d002e017404d801b064a04f433a8147007e02541988a3300aa1c8c0a68a3902360f743be414d8f0a111c51a83bd0efd025600d832502b6025421c8778807f051c04d813d0cea006c1be801700ba0c940ae803f02aa025604a8065029900fe0ae815906fa005c02e8381007e257c03b852703fa2ab201fc37d002e01741c0806500ee149c4b38161007e1e5c288879482c31c4c288871082bb0df400b805d07020ca4192833103fa28f45b3852682b728cc0aac95d00ca2a820a3c09b027a19d41be801700ba006c192874f02aa28cc0a8815b028e1c84223875282ab026c3ac813d003610e43a883bb029b0d3454a414782b205443838cdb0e4104f6163822104461e1208ec32515422a541ad835f0279026e21c809b0f3604743d783f707ea0fac38b87db090a1ea208ec017023a010a08dc327064a02c41f4409b864a0d7c194832516ce06f400d8377013609cc141859b039a051c08cc1950099026e01e8119037a006c00b837d029a026c0aa850d0a2a1d442d784550235055600b804302321a9400d8329064a2d9c0a6877905c601842ef85cb0e0619bc2e3838106ee005c1be82a902aa058402e852b0ea2259c556805500ca1c9451e815d00950586382863100c2177c01e84550e4a05441334155837a026c11382210e821d4434f8181032a064c261414d86aa0d6c192835d1589051e12885030f2a132c3e7411980c20c9408c861b0c3e18443ee87bf06be100c3ce411982320c940de81470a0e0d7c00d8017064a1e74021811d06b6) (ReplayFast.packedGroup 6 0x4b405384130a8e01d41cd8497027606dc5f586cd03ea0d2427186b10cba003a0dbc4970b8206da09dc4130a8e0e6c09d8a71091606de3e18c40825b0454000812d036e01a442c41b790fa04b400081150a8e029c1cd806712a611741ab81b3938a0152096c115014e151c046409181220d1a08ac0a7022a2b34096887d036625b401581ed18ba12b40248375139603ec5c78b99030e282c08781f5002e2f5c0bc82090c9106ce0318a42825b2b3453981e10722104c24b854109161f0c096836d074e0ea427a8ad312da1b6c30a8c6a825b29cc1c885410916310208ac0a7000204544be806314a621f409680310a822a04247802303c20e3c0df835b0d721b542908179093e2bcc00e83af089504b654081b315c9045600080a703d204540e481b6822b07a40538001022a2c8c4a8411588260ea4096811483d3029c43e838f000207244a881d18046123c1e381cf8a460cca0e4c54109120ea4209838f064231020dbc541128a116c0f681dd08f620420d9c34d0da104b62478023071e0c84096413b8646104c1cd8351094503560df8308812f137406a400f83ba30d40078c30812316a40488096825b137410f86788123157c04840a7814e04b455c80771532019451c80ef036504b6053813b00ce04b456e8001131904b60db897101de21f409641b7971200040098ad7141e21f42a38497036e29dc3e181e10fc62b7c63581c383ea00920dbc48b091229da0d9c87d14d504ee053813b00d221da09dc001014e01a452340a7955206cc567800112fe2e240db404d876e2fb40268c33185a029c09d41b395de06cc55441b780c629520d9caf7159e12241c883c706b623f419641af804600420afc15f14d506a629d83a709be07e43518518832b17bc0ca81a90c0a17cc42d41a9832a17bc41a85eb1065037607a80dc82c70e440b1416188d605820d3c3510b8501561c3805480230d5c008402583be009201cc3ad0071028e051842882d70e640b5418f8a621392072c32101c9026e0e4802d013501ee18a807a814f00ac02d864104e20a140538017031e2eda0d2c45d1531067601b819c83472204232843a80f7189c03d8620833b0ebc02d86410339067e2d08cf8833b00f41d78beb006a14746714197806a2f820c9c3af032e17540c9419785fa0be429441958bde214c42785ed1051064e1d78525067e11420c8c0710dba025a0c5c4730005062632286390111061e169805a81b70e3406d403b80762c820c2c1110ccd05be032800881c30d5c07040db87861b1c06d416d837e1bb203cc079081d05ae1cd839f12f102de1e68021016d059e20a827e823f01b420b8c8c81e3119c15840bb817e1bac078841d023e02ea08aca6700c628a203fc11500fd0596038801c82c70f1c26c416187920e5a0afc05912a9057602c895282b70f1c4b0415992e62fec56e415396e604ca0a8c13f1311042e27b83710215053642a8964829314fc29b8abe828f016448e41458a7e1534559410b8716119c1e3810a827f000456c413d80022b8209cc94f00b22992096ca77081a2552094c92d081a27c2093c1e719b904764b980591535030e4ab840d14f101be00f8820800b01bc14380c30009046e0f18258802f005c5ea4117802e06da082c01704d5029600b8cbc8147005c621409d802e2e0204dc017188d007600b801c804b13746618b93004901ee2e7847a80af0e2c4444011878e190c5d84009802201ec0f58a51071600241cf8a410642079c02783390092293c4d280fb0156105426e80e506e60ee4598814a804b0e2c29f8b108023002403d81e7009203ec055804d01c607ac02780a506720c8c1cf80110136009452289a3082a137433b86c10db100960e38323073e0d2c0128415023a0c8c26e8057013a26bc18a8551048902761cf854308da041202bc9ad03fa046a012c34b004a0c8c1cf89a909ba01b4010853f074a323c3468b4b0c6a1a6431483830d66073c52e8057077d026e5248a5f1356119c08b4011804a004404d8a45144e028c4d1409b804a0c8c1cf834b0136027408ec4dd01c9027604e899e813726a451581df003e026a008c3231492297c4d58a2f06962f8c010806d0021046e09689ac813b008c0ef809a80af114c02b400980f600244a1804f12820d2c4a381e70672012448d80e301f6008408d80aa80f701ec0048a3300ce250a03dc009013a047407e809d00ce28c41a5802507320c8c42c807b13422f8c3468699067a127c5f186950cc6008426e80e5015603ec024804b03b207b41ba837b144a123c5a08cc31756054c51e407b86960e1c1cc8323095a04245128049004632fc0ec86950d1a198c26e809b02f619dc62980ab18de01ec1578896823b019c63f8a3a813b03f44a08c7f129624fc42c854706960e6419184dd011624f40f684ad013a012208dc41501c1023e0fb808e82330d44227411786960ac2089c00f06de070c0c540db879a10aa004c05901fa002463581f517da043c0b48c7f000202945248a411462228c522854703ba1374191839910120d241a18a47184602ac20a8c2f0cee041436d842509ed002606d84e100022904518882d149607741a9800881b731fc06d40e1878e119c05b40db881a292204ec0fb013a246a067c17b03be13741728cc2814b0e241c58a5e813b0394055409b871e13740bd8b2d0d2a))) (q (q (ReplayFast.packedGroup 6 0x21442dd8ac707ba2b5a04dc5df0b560b2c63081948127153c5c4896f12d611b42dd839906a2024a022cb8900ea1034033808706ae122402284e70dbe2d2c0b14093877e054c358408783b22e3203fc95b1192231c4618107153a2fe414480ce8067000c0198aab152a0e3c5c48aa70b7621f45c68a6703b2050c01184dd0ca61fe427c81bd06921b7c0238b4b017e0f0c4e04033971200cc568812d15e101ce45c82bf010d00ce5c480030bbe15140198acd0b7611a403983d313960454423884302062e3416184790fde16b408f4073971200cc5668391000611a42dd85450bbe02fc07f804910fa01cc5398851026611e436d8bfb166a25b40fb8cc28067000c2a28b890bbe103401983d3007e21f40818b8d00961fbc1bc807f108e16ec0db8a8080ff0b0c1658569104a04841108229091e2074403807f150206b45b480e901ba27ca01fc1150ae500ce20680030a8a2e2407f804903b221f401985bb12fa023c5404033817e0e3c2a285df0066024c54089f3007e0f1c20a82650265024e247881f06ce0d2436f8bcd169602e40494073859e02642c5807280ff0e3c4da8023091e0c2203ec1f706b60c42019c10117ee01c4092845f08f22ff42e2885080072e2403e807f17f600cc00180a712ee262c1ab8467013624a45f182b10d2a2d2c49d8b7b0d66107c079898f0092151c0ec80cb091e21f44ac409b97f62e244c5846706ae0c8443a8873169e2fdc07f837906f60e5449d8049131e10542a3818f132202b41b68399011625ec4ac80310de62e440c9809a815b10542338357070e0c8463b40a780660634001403398f600ca022c4a912a500ce05e8b8900fe02ec23b807d17f6029c02283490066256c056896080670f4c2a6803312de05cc490403387a605d44c480331249029e05e8b8900fe02ec1e9847700fa2fec21b80a706be0624062896512b6056c29f883c818b0f4c062815912d625bc49889210a8e0e640bb40c58a9a2d5441e40bd971201fc05d83d308ee01f40c6805d017a2a6c54b84670a7e210a05ecb8900fe02ec0c6805d034a01f41e980ad156612240a280bc815b2e2403f80bb00ba01141a483d308ee01f40568149063214fc50280f1138d02f6422887d092d011601883ad033e080423b8ca90086011406280bd0362073468f830b0ba6188a0d2c07d171201fc05d847707a60d7c0d2806700ba20f41de8838834b019c101418986a206220c6c06700f906261ac896a82ef119c1e4841501d209fa0bacb55015905ce1e480ad88ce210a03ec07f00fa000c63d847717122a9c05d89c110fa040c18b8a67152a02b40b9814313fe043c069407d98f601fc03e8b8915ea2bf41c88ad502ea27741e6802110fa0724544417597f6261457e80bf10fa2a240fb88131a0206f461b407d80fe11dc5c4887d02060c5c02580ad011a0e1403e8af1159a2a044ea83cb0046072203ecb8907a6012c1c2807c823f03a4505407d822a125c090811f00fa2b4208fc4891432047c4ec4121908a08ac41140a781e60cd420d8121014e2e2a08fc35b02e904662028080822b0f241e389ca81eb00841ad8bac817711dc18b808c815b048407a8172814f02b4226408d817e05da03fcc7b00f3029c007807f00f228ec5558065029901e65c48aab1566115c1c4814d15360234551803106ae01e450282b1138e03fc3798049037a076443e8cfb14d901e65598a9b078e0d5c22b841301e60cd402481d90176271c01086f50c0e02dc34a86930cae1af443e8a6d091a31340bd818d09a201e205dc031017e22e403880bb0de60a740d581cc811b115c209834b0232071408a8a05021e00845d78071138d01fe0ff800f014e02340c4838b00fe047c54b8b49185a14fc4df835d085e27f208fc065000225846168b49125e034448f407f946228dc0008393127e2d244d08c2d00961bd4055807f01c6047a0c4ca35152a2a9c5a48c2d138227fc0c48c0a811b07fc00780a70842104c1c8847b011a000454a81a5073614fc1ae8bb10f6e31d2046c0a7001e07fc1048213011a01944ad4213811a28c2104c413152a257c1d483c706420e441ad8489041107fe053800f03fe0e6c5c4887d06ba084c534821588ba0322109c35d0736115c35d820b81922992104c4dd0495080e1a98359152507fe54a8b89154e0e4420983210002257c1d483c710fa299c1f2833283f70d6c0b1408d8a7e02320bbc10102ed07ce45388e483d3019c4a041cf96ea0152007c0fd001d072624781ce8033136c00c41b789ba0062007c0a7001e06dc5718ad100d2019c52489730026284456c8ad108ae01d41cd841311e61ba42a6835d077e1ac435786c30d4e16fc4e680bf19d21b8c5a780ff06be0dd45df86d7186606b4087812317c20c1c1858441055601cc04c85c70b1618820dbc00f036e05440338af0836f000400781b70392078603482da839321f405381b70736003c03380c30046153400841b78002003c4c081b700c6295a0dbc00f025b21f41a28a84822b0e341e3882f069a2f6a007c0a7022a04b400781b700d229120dbc0750736019c4b78013141a105c04b813b90fa29d204bc1dd09ba04ec1918ac7012e009209dc17b176615940fa8c6b15b5025e0fa8beb0949003e09681150a8e029c22b800f00d2019c00489410d9a11ec1a487b7012d003e43e811500ce) (ReplayFast.packedGroup 6 0x941cf81f51732256a039c0031462289c00483ad00ce00942418940803f0154039806500d2007a01ec0c9129d007e532895b137e007c611803d13f901ce001838b1462289c32c89a30a8e01ca02ac003148a01a454b401d81fa010c00e80550d960ce4041c07f06922f6407180590716020c23780a3024e019448c8b551a221b1c0b140a388de0e2c5f180b716960dac127408380fe0d7c01886f701660d245ec80e300b21c04041891b024e14fc233839f02ce02aa041c02101062f8a04fc127015501565ec80e30d9601fc1af80310dee02cc19c838b013e049c02c8054813f26a438082d90042020e0938693015618ec602407f83ca071c14f8047163a0ce4082405580ca24d40688924805f0f34017401d892e010c07e86cb00aa079c02480e3003a008c29f807e8103077c407407f80220dac070401d80b214fc0938339003a01940518146803b24f44cf801d015501560f380490212079c02480e306ae12241e9807f165a1a4c31d80810e020154407408180b2049c0328925011224d202ac357165a2d2c35986930c761a54315802300b2251c38089a90a7e0e7c0938055015601b404180810306101a03fc15d00ca28aa021c0fd014e01fc3658127038e016419c853f015a25044908931016a0f2402185bf073a1b144ba86a90122027c4bb40ad80ca02b44d1407f80b201fa053c0a70d96016429f8127067202c44d18065124102c602c8217015a250409c8931003e00f2056c39f00ca010c05540a780b203f403fc96f00ca01fa014c0f90051028e06881288083071c02080a3018d00e613e8281007206d4240819a8147078c0e3805904de09b41868240813709f465740998d96000a04bc0230cb500f61e480b5007a16fa00ec35d003902462a8811a811b291429c8a4c806f14c41ce86d7076200dc0c380b100a20d042e4834919c1015e02b84e28117077c596817b03aa1a52030c0f7187201241bc8060810f0e7c1cd807680ff1b2c5224075884211bc2b5405f8a5a150c03c40578d160e6c22b843e80971edc61f403d982632ea017c06d0042105407380db0786034c0a78b568053097c0c8402787a603dc36e401d873e05da009c1bf0916007c5e586550199000e63d801d081a004c0178a9317f6014c03b8a950406000c2968a9b0716322435786990af200a401386b10cba23242a98461014601fc532402f802600742068a951536124c5f581c314c90076009801d152a256c5c4839f152e0d7463d887d153609d4532401d98fe2e2400e8003002614b41ab887d171a0764017805d007a0e1c2448691065900f64b28ab314da00ee1cf81ae803b0d6c00980030a5a21f463d8b8d14ce2aac0ec814300460972009cb8900ae007409d8c7f0076012c5fd8057003a2b5c1cd8013141a105c03a8097027d007643e8c7f00ae012c01d80030aa6004c5fd802b000600f429683b7006a2fb463581230a3a017c04386d306be0d1c2d483e3003a15bc0bf408791de07cc43f888d07360d440bb405f800631ac28e8035076e2fec01580ff19d21b8c0e6835f04b6024202bc2ad009731fc43e804b011a253c01d800300be06fc0178921003e1b92025c87d007602341ab8075000614b40178099010e022c02b804a813312a44ab408b8b820d5c26e808b0d2e2472049c02301160db4008408d80ce00ea039c01f01a9015e010842302a1012e033892480870d740bb403b8076004c021887d18f6040c5c6840d15a2012c5df81d9159a282c4e58a7302f60dd40fa8c31171e198408782428087004c0018b4f017e10b407f86e306ea10345df80570aa62e3c47482070086028c1d18bff01320b5c5a282f2807731fc01d8acd15a20e44001852d10fa29cc01781bf0916272c00f83088087185c30c403b90fa000c2a9802f007e0f4c021803b06920234081804b070a0d140398af0811b254415a8a8480e70d2401185bd065d00ee018803a8087125c1ad835f0126123441d402f8006154c02b8b4f017e03fc1ba837906f601240398317017605c404681410c1e00bc1af80310de61a7c61d81cc805f010c023802f0399024e4a88a8503960ad202bcc7f0ab1011647e8162806704640a5400398fe000c019804500ae2a6c0a6887d073e2e245598a6d00461524008405790fa000c0228b8901262d64019854300ea299404d86b102062e340ec84dd09ee1b6c59a8cc303ea2efc4ad839f06ba015a04dc003006601140498b8916b2150c03a8b73171a0764108409390fa103401980030a8601145c48093129a2584011846d0b76056c1ab801106d6161a049c04500662e2403a8003073e2e340ec83570bbe062c2a183bf0d621b0c5b9868f165a29a42dd810a808b000c01980451712024c56c846d11e61ba42a780750bbe019c4b98159002600ac5fd8413142211e43db810300961fc41ba80e9035219044e6813d032e0c3c046409390fa103402280330006153c5c4807500ce030c4c4835700460f1c19786950c5617040b6404590fa00cc001854f1712177c0228067012600c40538c910762117c23c84970c8221340818b8d09ae026c44d40a780ce153c5c48075129e25bc2dd810300960dd41bd81330db61b7c59a86ab198607d425385270b82127c0df835d09a9024e022854f171201d42ef809300562fec22f847902062e3402583750c822e3c1f388490136)) (q (ReplayFast.packedGroup 6 0x2ba013c027001a015c02e83d3071e136c1d5850d00a60344058846b007203ac03480fb041e03cc3f540279692018402b838f09b6003408383ab019e034423583c7007201a462d841b026204ac013803f00c9009e03880f7004e04bc0c88d09050e00b40be80a480c3015c1c784db001a02641d5805316920184037815701a201a41e3803880df2d2402b838f09b600341d58321015603441e38c2080af003407f403b801a0042019c3c9017d003601d800d00ae00cc19c809900fe0d240508bd901c607ac235838d078e07940938093010e02d43fa8135182a030426d81fd0d2a16e42dd800b04a6198c03981d7062a2352019c3390065015e01d800d006e0ce404c807f0692215c020c0bb06ca010201fc03f066500ee006833903d6015c01981270076036406e8087091a00ba01dc46b071a0f1c1d584db007201dc0ef803a806707ac04c80b901b60084019809e80af07ac0298037015e02ec06680570202010609380748073039c08886891a21003619c800d00de0264062846b017e0f2403f81e5017a10841e981c700a614341af803103fa010401c809b08f6206a037c857004900360748099075602fc062806703d60f2407580c909b60e440938095022201bc006863681d3014c0578024800f0d8c003400f842e003a072c321049500ce26d83c7071a0c841d5841501ca03a403681030cee18f4360803282070e4409b4007800e044a057c037009e02bc031866501a902be02780f301fe018c1c7832109b60eac0328cc702f620dc5da8bb30cbe16e42088b4b19960ccc05883c5015d04066658b53011103fe03180d281f32d2461680b106ca01a201fc6950cc620da00cc53300310026004803e81e700240aa40f180121762077c00914b1038600488aa81bb002454240db8012295a06cc00913b103560048aaa81a7002454a40d180122a9a067c00911a103360048af08197002452a40c980122b42063c009159d03160048a42818700244b640bf8012272a05ec00911d102ee00489d4817300244d340b180122702056c00915a502ae0048aa8814f002451a40a38012296a04bc00914a502560048a0a812700244cc408d801224ca043c0091431020e0048a1a80ef00244f940758012285a039c009143901a600489fe80cf002453940658012299a02fc0091451015e0048a8080ab002449140518012260a026c0091289012e0048950808b00244be40438012260201ec00912bd00ee1ad8096806f00ec07e8036807700ec0048aa70d96294a01dc0091712013c51a40378012085c0018a52804b0024566401f80122b5200ec0091589004600480031469002663f8009003a1034008821700060782008c011003a1034004801f00ca259200fc011003a1034004801f00ca0ce4493401f803e00742068009004a11bc1588065024e24da012c01d081a0024032804f1311007e1ab801c8023007c00e80090022013c093887d095a2f640558a5f1356038c20a802101c1004600f801d001200441de83bb009e049c19c86cb14be02ac15889aa8023007c00e840d00121b2c4a58a2f073e013c011801114bd007e004800314750076004801d042e000c59e401d8012047410280090d962a6a004c01d0012103400f805f006e0094032803b06b201a402a896080770e2c1ac8a150d621a3c647802100ca01a45a4891e804b00740048025003e10345bc803a804b00dc1cd801f00be10341ac802508ca01940d98069129900961ac839b000603f4012845703662894033893c806f103400f803700ca01a403b4037800621da00fc6cb081a00dc3788393003e00f419c86f10726020c4d48065124900f61cd83590a7e0e2c0108c8f10e2334a00fc6f107260ce4041801e806f1b2c20680370086013c19c839b06b214fc01e84570366267c032891c808714fc303403d87360d6429f89b7135211940d940378d96085c077815f00ca28b200fc98700ca2972004c01d003e00f410b80030a8e0e2c034806700120d74523894100620ec45f586d708ba322408786b10d6e2dcc2e48037148a015c1ed8051068e292c28e80790bbe023201bc00902d20e2c1c98c2d009a00dc525403d842e000c034835d148e289c1cd8214803f007400f80fd00620e2c02180030346017c54c8a3106ba021c54b847b077e104c03286b70d5e256c2e486a717d61b5c1d8810f03de0f6c0288347153a1474025401f803a0e2c01e8059003e05ac022896f12e225ac209853f06ba0c8c63a8c88808b05bc365803d86be03641c5805f153223245498461034e2a74404895a803f2e24004835f00b201fc0b5806506ba11d401e401d803a007c00080fd007601141ab806900020156244853f08de0e2c032815b065a1a543498b4b16f62cc43598d11019633cc497404581fa007400f800100e600ee0128357008a000c51b835700ea24fc0b1839f0a7e073a00fc01f003a03f401d8069007601540018009075a024c6118b8f0156043c25689a309e216fa049c00303d100ee0018055146200ec4ad83b518462e3c4fe810f082a12b44df80950b7d00ee00180651461007e00e801f01fa0d6400080a3000200ec034803b00ca03bc4a6403b8a7e000c01d8067012624f201dc003144a00ec49f40a3804a01ce034806512c100960018858803f007407e835d003e01542338073199e0dd40348a650416) (q (ReplayFast.packedGroup 5 0x11c243819901660ce4129808500a900260058bd901c6215c02280c303ca006419c80fb00aa00240468be3004200bc34984870c49006600586cb0099000600580008013002c02a83cd018500060018001008a030c19c80550d96049c026802d0119000e000803d008a014406183c7001201541e98029011a000c02680eb0036010c00c804b03ba007a014c02d00060132004c001008a030c1e3803d00a2145c0218019095a012a000c05900020ab4012400198fe0004069800318fe000401480c508d600c407d8c2308f60f4c00480bf01d61fb2018cc7f000200a4062846b0192002405f8095072201b46888bb90d82031c58983b517ae043c5c74029805211ac63f80f10056000406481bb015a0e4426d81dd03f200c404a8b2902ca11ec0638179074e104c5d985530f6d00c605680bd005604242568ccf177e019c1ba883f0fca016c3208661021e08343238c9904de01ac08b402998fe00a2016c0eb0112304c662402980020312004c0090065009e63f80c88047123c01740118a5a151403c400d8912122c033400b8132002c00680ef001631fc06d8011014e01f406240118016004463f80db012e03140fd86950cae2dec244835b0722008c013805e8047008c231402798fe036c06281fb0d262cc435e835b078e038437781e50de22f640e3807f06ea0de41bd80e306be2f1c01880cb0dee02cc43580a30aa2173c1d98245037202a2008c00b18fe031406d835b009e0ad4008400b98fe018c005401383ba004a00fc0fb03da1fa2005c00b003e034c1ad80f8803f013c005c02701a2007c013800b01aa0d6c0508069078e0e3426e802901560ea4209848901c900a620d889700520abc04580648017007c01383d306b603541e3838d08d602c401c80b501d630ac09a8be3182a02dc06080ab0b721a54035800b0822094c33180fb1716037c3f080ed055e035c0ec8c6e804f007c013833906b60102013c01f004e0d6c00680a1024e020a013c339004e0d6c0508127010d009e1ad846b014207ec34986bd024e024c09a802702c216e403985a30aa201ea00fc0d3004a032419c800d015a02fc1e9802d038e01fc1a480270122007a016c3c900ce125c24581e70101009e1e480eb016a21ac5e08470801b009c01b8c7f0a1a0034029820f005a108401380990172029c07980db0792077401d83d303da202a01dc0a701b6017c58d80c4805b00b401380990a2e036c29980c5011e12b402f402d8076009e031802d004e003402980d103e202ba016c06300ae0f1c1c6846b001a00b400d8026807302c40c28068805b0eac03484df0071009e031800d01aa009c210805316f2) (ReplayFast.packedGroup 4 0x132002463f840d0002019c001800516f20f4a002c001095a019a000c007017e002c0698001004e13740028c6b03ea004a000c0fd0001001e0058003078a03145a485170192042406981db030200140128391002a1b2400b80c70022104c22d810d1a22003c04a8071000200340df800718820e8400e8b770339005e0648391000a2ca404a846b1a21005628b80c901a605ec00286630fca074c05681f518d5002e02c80058016030a001c0fd0016002402c8003002a002463f840d00ce032463581f509ba016406980bd076e30cc01a802b013a001400980be800b04240024015801200ac04e80590d4207c405e80c901a6006400d83b717da31ac619810f03ea2de40f684ad03ba00940248015017e03ec00b809502f22f5c5d48c308033121c00c801b8016002402c8b790005006600480590d42034c0f880c917da043c26e81dd16f231740f684ad004a0e1402480bf01f602545eb864916f6335200acd1f03820d840d040098016002407e80448013002c004803d18fe010c00a84ad00aa002c0ee84dd01ea030a00ac00b18fe010c004803d0096030c1c881d08013002c004804b03d6010c00c81e70672164c093805501860114011808c8013002c0e3885717b20794061804501c600241a48015163a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19108 : (runProg 6 (evenMask 217) (s19108,get4 s19108 0) p19108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h52 h68 h70 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s19108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5338,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,Z7337,Z1180,Z1180⟩,(R u44 Z2239 44),Z3281⟩,⟨⟨Z481,Z6222,Z481,Z481⟩,⟨(R u91 Z1390 91),(R Z7540 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2516 121),Z3613⟩,⟨⟨(R u94 Z709 94),(R Z6606 u104 104),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1626,Z7835,Z1626,Z1626⟩,Z2794,Z3881⟩,⟨⟨Z883,(R Z7149 u104 104),Z883,Z883⟩,(R u101 Z1899 101),(R u121 Z2973 121),Z4532⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1209 8),Z7389,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2329,Z3312⟩,⟨⟨(R u27 Z531 27),(R Z6310 u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R Z7652 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2600 52),Z3649⟩,⟨⟨Z754,(R Z7043 u98 98),Z754,Z754⟩,(R u37 (R u1 Z1666 1) 37),Z2845,Z4200⟩,⟨⟨(R Z935 u66 66),Z7190,(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1969 37),(R u121 (R u91 Z3041 91) 121),Z4600⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z5779,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1248 u72 72),(R Z7444 u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2406,Z3441⟩,⟨⟨Z603,Z6378,Z603,Z603⟩,⟨(R u94 Z1534 94),Z7686,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u52 Z2656 52),Z3742⟩,⟨⟨Z776,(R Z7072 u98 98),Z776,Z776⟩,Z1813,(R u52 Z2872 52),Z4332⟩,⟨⟨(R u68 Z1018 68),(R Z7230 u104 104),(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u121 Z2093 121),(R u94 Z3200 94),Z4676⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6112,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u94 Z1351 94),Z7480,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u44 Z2442 44),Z3522⟩,⟨⟨(R Z670 u69 69),Z6488,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1559 27),(R Z7766 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2753,Z3814⟩,⟨⟨Z807,Z7112,Z807,Z807⟩,(R u37 Z1873 37),(R u121 Z2933 121),Z4428⟩,⟨⟨Z1108,Z7290,Z1108,Z1108⟩,(R Z2217 u108 108),Z3265,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5397,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1194,Z7342,Z1194,Z1194⟩,(R u44 Z2243 44),Z3295⟩,⟨⟨Z488,Z6248,Z488,Z488⟩,⟨Z1394,(R Z7545 u104 104),Z1394,Z1394⟩,(R u52 Z2553 52),Z3619⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R Z6624 u104 104),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,(R Z1632 u30 30),Z2803,Z4072⟩,⟨⟨Z901,Z7160,Z901,Z901⟩,(R u37 Z1907 37),(R u121 Z2977 121),Z4548⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5734,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),(R Z7403 u104 104),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2350,Z3317⟩,⟨⟨(R u91 Z548 91),(R Z6318 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),(R Z7662 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2642 u116 116),Z3666⟩,⟨⟨Z761,Z7052,Z761,Z761⟩,(R u101 (R u65 Z1704 65) 101),Z2856,Z4236⟩,⟨⟨(R u27 Z954 27),Z7196,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1973 37),(R Z3100 u116 116),Z4616⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z5819,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7450 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2427,Z3447⟩,⟨⟨Z618,(R Z6456 u98 98),Z618,Z618⟩,⟨(R u94 Z1540 94),(R Z7738 u98 98),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u52 Z2660 52),Z3747⟩,⟨⟨Z780,Z7077,Z780,Z780⟩,Z1818,(R u52 Z2876 52),Z4360⟩,⟨⟨(R u68 Z1029 68),Z7237,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u44 Z2130 44),Z3219,Z4688⟩⟩,⟨⟨⟨(R u8 Z373 8),Z6134,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u27 Z1377 27),Z7506,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2447 44),Z3540⟩,⟨⟨Z678,(R (R Z6540 u98 98) u104 104),Z678,Z678⟩,⟨(R u27 Z1566 27),(R Z7773 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2764,Z3821⟩,⟨⟨Z815,Z7117,Z815,Z815⟩,(R u37 Z1878 37),(R u121 Z2939 121),Z4448⟩,⟨⟨(R u94 Z1136 94),Z7298,(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2222,Z3269,Z5093⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5490,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1198 u85 85),(R Z7359 u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2276,Z3299⟩,⟨⟨(R Z506 u66 66),Z6270,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1398 27),Z7564,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2574,Z3635⟩,⟨⟨Z726,Z6670,Z726,Z726⟩,(R u94 Z1645 94),Z2813,Z4104⟩,⟨⟨Z911,Z7172,Z911,Z911⟩,(R u37 Z1913 37),(R u121 Z2982 121),Z4564⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5743,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1231,(R Z7424 u98 98),Z1231,Z1231⟩,Z2368,Z3339⟩,⟨⟨(R u91 Z557 91),Z6340,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1461 21),Z7673,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u52 Z2648 52),Z3690⟩,⟨⟨Z766,(R Z7058 u98 98),Z766,Z766⟩,Z1735,Z2862,Z4272⟩,⟨⟨(R u91 Z971 91),Z7203,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1997 101),(R u57 Z3106 57),Z4648⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z5848,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7458,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2434,Z3463⟩,⟨⟨(R Z640 u5 5),(R Z6464 u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1546 94),(R (R Z7745 u98 98) u104 104),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u52 Z2665 52),Z3754⟩,⟨⟨(R u8 Z785 8),(R Z7087 u104 104),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u44 Z1823 44),Z2894,Z4384⟩,⟨⟨(R u21 Z1044 21),Z7259,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2164 u98 98) u108 108),Z3246,Z4704⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6158,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),(R Z7522 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2451,Z3566⟩,⟨⟨Z698,(R Z6558 u98 98),Z698,Z698⟩,⟨(R u91 Z1586 91),(R Z7805 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2774,Z3830⟩,⟨⟨(R Z824 u72 72),(R Z7132 u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z1885 37),(R u121 Z2943 121),Z4464⟩,⟨⟨(R u70 Z1140 70),(R Z7310 u98 98),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u44 Z2228 44),Z3273,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5529,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,(R Z7374 u104 104),Z1202,Z1202⟩,(R u101 Z2311 101),Z3305⟩,⟨⟨(R Z511 u66 66),Z6282,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1404 27),(R Z7647 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2591 u98 98) u116 116),Z3642⟩,⟨⟨Z747,Z7037,Z747,Z747⟩,Z1651,Z2830,Z4148⟩,⟨⟨(R Z930 u66 66),(R Z7180 u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u37 Z1959 37),(R u57 (R u27 Z3015 27) 57),Z4580⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5754,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1238,Z7429,Z1238,Z1238⟩,Z2389,Z3415⟩,⟨⟨Z592,Z6356,Z592,Z592⟩,⟨(R u94 Z1527 94),Z7679,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u52 Z2652 52),Z3725⟩,⟨⟨Z772,Z7066,Z772,Z772⟩,Z1786,(R u52 Z2866 52),Z4300⟩,⟨⟨(R u91 Z980 91),Z7210,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u8 Z2029 8),Z3158,Z4660⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5865,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u94 Z1344 94),(R Z7466 u104 104),(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2438,Z3496⟩,⟨⟨(R Z665 u69 69),Z6476,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1551 94),(R Z7756 u98 98),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u52 Z2673 52),Z3799⟩,⟨⟨(R u8 Z794 8),Z7094,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u52 Z1830 52),(R (R Z2911 u104 104) u116 116),Z4408⟩,⟨⟨Z1095,(R Z7269 u104 104),Z1095,Z1095⟩,(R (R Z2169 u98 98) u108 108),Z3260,Z4720⟩⟩,⟨⟨⟨Z471,Z6178,Z471,Z471⟩,⟨(R u91 Z1385 91),(R Z7528 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2482 u104 104) u108 108),Z3578⟩,⟨⟨(R u94 Z703 94),(R Z6566 u98 98),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1596 91),(R Z7811 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2778,Z3868⟩,⟨⟨Z830,Z7140,Z830,Z830⟩,(R u101 Z1891 101),(R u57 Z2947 57),Z4516⟩,⟨⟨(R u21 Z1152 21),Z7317,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u44 Z2233 44),Z3277,Z5321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z7338,Z1182,Z1182⟩,(R u44 Z2240 44),Z3282⟩,⟨⟨Z484,Z6224,Z484,Z484⟩,⟨(R u91 Z1391 91),(R Z7541 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2523 121),Z3615⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R Z6618 u104 104),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R Z1627 u30 30),Z7836,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2797,Z3882⟩,⟨⟨Z894,(R Z7150 u104 104),Z894,Z894⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2974 121),Z4536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1211 8),Z7395,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2332,Z3314⟩,⟨⟨(R u91 Z541 91),(R Z6312 u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z7657,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2632,Z3661⟩,⟨⟨Z755,(R Z7045 u104 104),Z755,Z755⟩,(R u37 (R u1 Z1672 1) 37),Z2850,Z4212⟩,⟨⟨Z936,(R Z7192 u98 98),Z936,Z936⟩,(R u37 Z1970 37),Z3052,Z4604⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z5798,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z7445 u98 98) u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2414,Z3443⟩,⟨⟨(R u68 Z605 68),(R Z6453 u98 98),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1535 94),Z7687,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u52 Z2657 52),Z3743⟩,⟨⟨Z777,Z7073,Z777,Z777⟩,Z1814,Z2873,Z4348⟩,⟨⟨(R u68 Z1021 68),Z7232,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u121 Z2106 121),(R u94 Z3202 94),Z4679⟩⟩,⟨⟨⟨(R u8 Z361 8),Z6114,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u94 Z1352 94),Z7486,(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2443,Z3524⟩,⟨⟨Z671,(R Z6534 u98 98),Z671,Z671⟩,⟨(R u27 Z1560 27),(R Z7767 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2758,Z3816⟩,⟨⟨Z809,Z7113,Z809,Z809⟩,(R u37 Z1874 37),(R u121 Z2934 121),Z4432⟩,⟨⟨(R u94 Z1132 94),Z7293,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R Z2219 u108 108),Z3266,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1195 u85 85),(R (R Z7354 u98 98) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u44 Z2245 44),Z3296⟩,⟨⟨Z497,(R Z6254 u98 98),Z497,Z497⟩,⟨(R u27 Z1395 27),Z7554,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2554 52),Z3620⟩,⟨⟨(R u70 Z715 70),(R Z6626 u104 104),(R u70 Z715 70),(R u70 Z715 70)⟩,Z1642,Z2804,Z4080⟩,⟨⟨Z906,Z7162,Z906,Z906⟩,(R u37 Z1908 37),(R u121 Z2978 121),Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u8 Z1221 8),Z7405,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2351,Z3326⟩,⟨⟨(R u91 Z550 91),(R Z6320 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R Z7664 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2644 u116 116),Z3668⟩,⟨⟨Z763,Z7053,Z763,Z763⟩,Z1726,Z2858,Z4240⟩,⟨⟨(R u91 Z964 91),Z7199,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1974 37),(R Z3101 u108 108),Z4632⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z5829,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7451 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2429,Z3449⟩,⟨⟨Z621,Z6458,Z621,Z621⟩,⟨(R u94 Z1541 94),(R Z7739 u98 98),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u52 Z2661 52),Z3749⟩,⟨⟨(R u8 Z782 8),Z7079,(R u8 Z782 8),(R u8 Z782 8)⟩,Z1819,(R u52 Z2877 52),Z4364⟩,⟨⟨(R u68 Z1032 68),(R (R Z7249 u98 98) u104 104),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u44 Z2132 44),Z3233,Z4692⟩⟩,⟨⟨⟨Z406,Z6136,Z406,Z406⟩,⟨(R u91 Z1378 91),Z7507,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2448 44),Z3545⟩,⟨⟨Z684,(R Z6546 u98 98),Z684,Z684⟩,⟨(R u27 Z1570 27),(R Z7774 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2766,Z3823⟩,⟨⟨Z816,(R Z7128 u98 98),Z816,Z816⟩,(R u37 Z1879 37),(R u121 Z2940 121),Z4452⟩,⟨⟨(R u70 Z1137 70),(R Z7299 u104 104),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u44 Z2225 44),Z3270,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,(R Z7360 u98 98),Z1199,Z1199⟩,(R u37 Z2278 37),Z3300⟩,⟨⟨(R Z507 u66 66),Z6272,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1399 27),(R Z7643 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2585,Z3637⟩,⟨⟨Z728,Z6680,Z728,Z728⟩,(R u94 Z1646 94),Z2815,Z4108⟩,⟨⟨Z920,Z7173,Z920,Z920⟩,(R u101 (R u70 Z1940 70) 101),(R u57 (R u27 Z3003 27) 57),Z4568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5747,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1232,Z7425,Z1232,Z1232⟩,Z2379,Z3341⟩,⟨⟨Z565,Z6344,Z565,Z565⟩,⟨(R Z1470 u30 30),Z7675,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u52 Z2649 52),Z3691⟩,⟨⟨Z768,(R Z7060 u104 104),Z768,Z768⟩,Z1737,Z2863,Z4276⟩,⟨⟨(R u91 Z973 91),(R Z7205 u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1998 101),(R u57 Z3112 57),Z4652⟩⟩,⟨⟨⟨Z300,Z5849,Z300,Z300⟩,⟨Z1307,(R Z7462 u104 104),Z1307,Z1307⟩,Z2435,Z3465⟩,⟨⟨(R Z644 u5 5),Z6470,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u94 Z1547 94),(R (R Z7746 u98 98) u104 104),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u52 Z2667 52),Z3756⟩,⟨⟨(R u8 Z788 8),Z7089,(R u8 Z788 8),(R u8 Z788 8)⟩,(R u52 Z1824 52),(R (R Z2908 u104 104) u116 116),Z4396⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7262,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2165 u98 98) u108 108),Z3247,Z4708⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6166,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),(R (R Z7523 u98 98) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u44 Z2452 44),Z3569⟩,⟨⟨(R u70 Z699 70),(R Z6560 u98 98),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1590 91),(R Z7806 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2775,Z3854⟩,⟨⟨(R Z827 u72 72),(R Z7134 u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4472⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R Z7312 u104 104),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,(R u44 Z2229 44),Z3274,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5552,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,(R Z7375 u104 104),Z1203,Z1203⟩,(R u101 Z2317 101),Z3308⟩,⟨⟨Z512,Z6294,Z512,Z512⟩,⟨(R u91 Z1421 91),(R Z7649 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2592 u98 98),Z3644⟩,⟨⟨Z749,Z7038,Z749,Z749⟩,Z1652,Z2837,Z4164⟩,⟨⟨(R Z932 u66 66),Z7182,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u37 Z1960 37),(R u121 (R u91 Z3029 91) 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5755,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,Z7431,Z1240,Z1240⟩,Z2398,Z3417⟩,⟨⟨(R u68 Z593 68),(R Z6362 u98 98),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u94 Z1528 94),Z7680,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u52 Z2653 52),Z3726⟩,⟨⟨Z773,Z7067,Z773,Z773⟩,Z1787,Z2868,Z4304⟩,⟨⟨Z985,Z7212,Z985,Z985⟩,(R u8 Z2030 8),Z3172,Z4664⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5870,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u94 Z1345 94),(R Z7467 u104 104),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2439,Z3517⟩,⟨⟨(R Z666 u69 69),Z6482,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1552 94),(R Z7757 u98 98),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u37 Z2703 37),Z3810⟩,⟨⟨(R u8 Z797 8),(R Z7108 u98 98),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u52 (R u44 Z1832 44) 52),(R u121 Z2930 121),Z4412⟩,⟨⟨(R u21 Z1096 21),(R Z7270 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2170,Z3262,Z4724⟩⟩,⟨⟨⟨Z472,Z6186,Z472,Z472⟩,⟨(R u91 Z1387 91),(R Z7529 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2483 u104 104) u108 108),Z3589⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R Z6570 u104 104),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u91 Z1597 91),(R Z7815 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2779,Z3875⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7144,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1892 101),(R u57 Z2951 57),Z4520⟩,⟨⟨Z1154,Z7318,Z1154,Z1154⟩,(R u44 Z2235 44),Z3278,Z5334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1184,Z7340,Z1184,Z1184⟩,(R u44 Z2241 44),Z3283⟩,⟨⟨Z485,Z6234,Z485,Z485⟩,⟨(R u91 Z1392 91),(R Z7543 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2529 121),Z3616⟩,⟨⟨(R u70 Z712 70),(R Z6620 u104 104),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1629 u30 30),Z7840,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2800,Z3886⟩,⟨⟨Z896,(R Z7151 u104 104),Z896,Z896⟩,Z1905,(R u121 Z2975 121),Z4540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5721,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z7399,Z1212,Z1212⟩,Z2345,Z3315⟩,⟨⟨(R u91 Z544 91),Z6314,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z7659,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2639,Z3663⟩,⟨⟨Z758,Z7047,Z758,Z758⟩,(R u101 (R u65 Z1698 65) 101),Z2853,Z4216⟩,⟨⟨(R u27 Z941 27),Z7193,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1971 37),(R u52 (R u44 Z3069 44) 52),Z4608⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z5803,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1253 u72 72),(R Z7447 u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2415,Z3445⟩,⟨⟨(R u68 Z608 68),(R Z6454 u98 98),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u94 Z1537 94),(R (R Z7733 u98 98) u104 104),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u52 Z2658 52),Z3745⟩,⟨⟨Z778,(R Z7074 u104 104),Z778,Z778⟩,Z1815,Z2874,Z4352⟩,⟨⟨Z1026,Z7233,Z1026,Z1026⟩,Z2117,Z3205,Z4680⟩⟩,⟨⟨⟨(R u8 Z362 8),Z6122,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1357,(R Z7502 u98 98),Z1357,Z1357⟩,Z2444,Z3525⟩,⟨⟨Z672,(R Z6536 u98 98),Z672,Z672⟩,⟨(R u27 Z1564 27),(R Z7770 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2760,Z3817⟩,⟨⟨Z810,Z7115,Z810,Z810⟩,(R u37 Z1875 37),(R u121 Z2937 121),Z4436⟩,⟨⟨(R u70 Z1133 70),Z7295,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R Z2220 u108 108),Z3267,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1196 u85 85),(R Z7356 u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u44 Z2248 44),Z3297⟩,⟨⟨Z498,(R Z6256 u98 98),Z498,Z498⟩,⟨(R u27 Z1396 27),Z7555,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2557 52),Z3632⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z6662,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,(R u94 Z1643 94),Z2806,Z4088⟩,⟨⟨Z908,Z7164,Z908,Z908⟩,(R u37 Z1910 37),(R u121 Z2980 121),Z4556⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1223,Z7406,Z1223,Z1223⟩,Z2354,Z3327⟩,⟨⟨(R u91 Z554 91),Z6326,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),(R Z7665 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2645 u116 116),Z3670⟩,⟨⟨Z764,Z7054,Z764,Z764⟩,Z1733,Z2859,Z4244⟩,⟨⟨(R u91 Z967 91),Z7200,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1995 101),(R (R Z3102 u108 108) u116 116),Z4640⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z5839,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7452 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2430,Z3456⟩,⟨⟨Z628,Z6460,Z628,Z628⟩,⟨(R u94 Z1543 94),(R (R Z7742 u98 98) u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u52 Z2662 52),Z3750⟩,⟨⟨Z783,Z7083,Z783,Z783⟩,(R u44 Z1820 44),(R u52 Z2878 52),Z4376⟩,⟨⟨(R Z1037 u116 116),(R Z7254 u98 98),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2135,Z3237,Z4696⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z6138 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z7509,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2449,Z3563⟩,⟨⟨(R Z694 u30 30),(R Z6550 u98 98),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1584 91),Z7789,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2768,Z3824⟩,⟨⟨Z819,(R (R Z7129 u98 98) u104 104),Z819,Z819⟩,(R u37 Z1880 37),(R u121 Z2941 121),Z4456⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z7301,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R u44 Z2226 44),Z3271,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1200 u85 85),(R Z7362 u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u37 Z2285 37),Z3303⟩,⟨⟨(R Z509 u66 66),Z6274,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1400 27),(R (R Z7644 u98 98) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2588 u98 98) u116 116),Z3639⟩,⟨⟨Z733,Z6702,Z733,Z733⟩,(R u94 Z1647 94),Z2824,Z4112⟩,⟨⟨Z922,Z7174,Z922,Z922⟩,(R u101 (R u70 Z1941 70) 101),(R u57 (R u27 Z3012 27) 57),Z4572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1234,(R Z7426 u104 104),Z1234,Z1234⟩,Z2380,Z3382⟩,⟨⟨(R u44 Z578 44),Z6346,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u94 Z1483 94),Z7676,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u52 Z2650 52),Z3692⟩,⟨⟨Z770,Z7062,Z770,Z770⟩,Z1765,(R u52 Z2864 52),Z4292⟩,⟨⟨(R u91 Z977 91),(R Z7207 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1999 101),(R u121 Z3132 121),Z4656⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5851,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1329 u30 30),(R Z7463 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u44 Z2436 44),Z3491⟩,⟨⟨Z645,Z6472,Z645,Z645⟩,⟨(R u94 Z1548 94),(R (R Z7747 u98 98) u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u52 Z2670 52),Z3763⟩,⟨⟨Z789,Z7090,Z789,Z789⟩,(R u52 (R u44 Z1826 44) 52),(R Z2909 u104 104),Z4400⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z7266 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R Z2167 u98 98) u108 108),Z3257,Z4712⟩⟩,⟨⟨⟨Z455,Z6168,Z455,Z455⟩,⟨(R u91 Z1383 91),(R Z7525 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2453 44),Z3572⟩,⟨⟨(R u94 Z700 94),(R Z6562 u98 98),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1591 91),(R Z7807 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2776,Z3861⟩,⟨⟨(R Z828 u72 72),(R Z7135 u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1889 101),(R u121 Z2945 121),Z4496⟩,⟨⟨Z1148,Z7314,Z1148,Z1148⟩,(R u44 Z2231 44),Z3275,Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5555,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1206,(R Z7376 u104 104),Z1206,Z1206⟩,(R u101 Z2320 101),Z3309⟩,⟨⟨(R u27 Z518 27),Z6302,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),(R Z7650 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2593 u98 98) u116 116),Z3645⟩,⟨⟨Z752,Z7039,Z752,Z752⟩,Z1657,Z2839,Z4176⟩,⟨⟨(R Z933 u66 66),Z7183,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3038 91) 121),Z4588⟩⟩,⟨⟨⟨(R u68 Z177 68),Z5757,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1242,Z7432,Z1242,Z1242⟩,Z2401,Z3420⟩,⟨⟨(R u68 Z596 68),(R Z6364 u98 98),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u94 Z1529 94),Z7681,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u52 Z2654 52),Z3727⟩,⟨⟨Z774,Z7068,Z774,Z774⟩,Z1788,Z2869,Z4308⟩,⟨⟨Z989,Z7213,Z989,Z989⟩,(R u8 Z2031 8),(R Z3180 u30 30),Z4668⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6102,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1347,Z7474,Z1347,Z1347⟩,(R u44 Z2440 44),Z3519⟩,⟨⟨(R Z668 u69 69),Z6484,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1554 27),(R Z7760 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3811⟩,⟨⟨Z804,Z7109,Z804,Z804⟩,(R u52 (R u44 Z1835 44) 52),(R u121 Z2931 121),Z4416⟩,⟨⟨(R u21 Z1099 21),(R Z7271 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u44 Z2175 44),Z3263,Z4728⟩⟩,⟨⟨⟨Z475,Z6188,Z475,Z475⟩,⟨(R u91 Z1388 91),(R Z7531 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2484 u108 108),Z3593⟩,⟨⟨(R u70 Z706 70),(R Z6572 u104 104),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1598 91),(R Z7816 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2790,Z3879⟩,⟨⟨(R u65 Z859 65),(R Z7146 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1894 101),(R u57 Z2952 57),Z4524⟩,⟨⟨(R u21 Z1164 21),(R Z7333 u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u44 Z2236 44),Z3279,Z5335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5386,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1193,Z7341,Z1193,Z1193⟩,(R u44 Z2242 44),Z3284⟩,⟨⟨Z486,Z6246,Z486,Z486⟩,⟨(R u91 Z1393 91),(R Z7544 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2541,Z3617⟩,⟨⟨(R u94 Z713 94),(R Z6622 u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1630 u30 30),Z7846,(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2802,Z4068⟩,⟨⟨Z898,Z7158,Z898,Z898⟩,(R u37 Z1906 37),(R u121 Z2976 121),Z4544⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5732,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1215 8),(R Z7401 u98 98),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2348,Z3316⟩,⟨⟨(R u91 Z546 91),Z6316,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R Z7661 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2641 u116 116),Z3665⟩,⟨⟨Z759,Z7050,Z759,Z759⟩,(R u101 (R u65 Z1703 65) 101),Z2855,Z4228⟩,⟨⟨(R u27 Z945 27),(R Z7194 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1972 37),(R (R Z3099 u108 108) u116 116),Z4612⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z5812,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7448 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2418,Z3446⟩,⟨⟨(R Z614 u108 108),(R Z6455 u98 98),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1539 94),(R Z7735 u98 98),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u52 Z2659 52),Z3746⟩,⟨⟨(R u8 Z779 8),Z7076,(R u8 Z779 8),(R u8 Z779 8)⟩,Z1817,Z2875,Z4356⟩,⟨⟨(R u68 Z1027 68),Z7235,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u44 Z2128 44),Z3211,Z4684⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z6130 u98 98),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1363 27),(R Z7504 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u44 Z2446 44),Z3539⟩,⟨⟨Z675,(R (R Z6538 u98 98) u104 104),Z675,Z675⟩,⟨(R u27 Z1565 27),(R Z7771 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2762,Z3820⟩,⟨⟨Z813,Z7116,Z813,Z813⟩,(R u37 Z1876 37),(R u121 Z2938 121),Z4444⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R Z7297 u98 98),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R Z2221 u108 108),Z3268,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5475,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1197 u85 85),(R Z7357 u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u44 Z2249 44),Z3298⟩,⟨⟨Z501,(R Z6262 u104 104),Z501,Z501⟩,⟨(R u27 Z1397 27),Z7558,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2560,Z3633⟩,⟨⟨Z724,Z6664,Z724,Z724⟩,(R u94 Z1644 94),Z2811,Z4100⟩,⟨⟨Z910,Z7171,Z910,Z910⟩,(R u37 Z1911 37),(R u121 Z2981 121),Z4560⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5739,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1228,Z7408,Z1228,Z1228⟩,Z2355,Z3337⟩,⟨⟨(R u91 Z555 91),Z6338,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z7666 u104 104),Z1447,Z1447⟩,Z2646,Z3689⟩,⟨⟨Z765,Z7056,Z765,Z765⟩,Z1734,(R u52 Z2860 52),Z4248⟩,⟨⟨(R u91 Z970 91),Z7201,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1996 101),(R (R Z3103 u108 108) u116 116),Z4644⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z5847,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7455,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2432,Z3460⟩,⟨⟨Z637,(R Z6462 u104 104),Z637,Z637⟩,⟨(R u94 Z1544 94),(R (R Z7743 u98 98) u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u52 Z2664 52),Z3752⟩,⟨⟨Z784,(R Z7085 u98 98),Z784,Z784⟩,(R u52 Z1821 52),Z2879,Z4380⟩,⟨⟨(R u21 Z1043 21),(R Z7255 u98 98),(R u21 Z1043 21),(R u21 Z1043 21)⟩,Z2162,Z3245,Z4700⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z7511,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2450,Z3564⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R Z6552 u98 98),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u91 Z1585 91),(R Z7803 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2771,Z3825⟩,⟨⟨Z822,(R Z7131 u98 98),Z822,Z822⟩,(R u37 Z1883 37),(R u121 Z2942 121),Z4460⟩,⟨⟨(R u94 Z1139 94),Z7304,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u44 Z2227 44),Z3272,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,(R Z7371 u104 104),Z1201,Z1201⟩,(R u37 Z2291 37),Z3304⟩,⟨⟨(R Z510 u66 66),Z6276,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1401 27),(R Z7646 u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2590 u98 98) u116 116),Z3641⟩,⟨⟨Z739,Z6704,Z739,Z739⟩,(R u94 Z1648 94),Z2829,Z4116⟩,⟨⟨Z924,Z7176,Z924,Z924⟩,Z1958,(R u57 (R u27 Z3014 27) 57),Z4576⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5751,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z7428,Z1236,Z1236⟩,Z2382,Z3412⟩,⟨⟨(R Z586 u4 4),Z6354,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1499 u85 85),Z7677,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2651 52),Z3694⟩,⟨⟨Z771,Z7065,Z771,Z771⟩,Z1773,(R u52 Z2865 52),Z4296⟩,⟨⟨(R u91 Z979 91),Z7209,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z2000 101),(R u121 Z3144 121),Z4659⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5857,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1330 u30 30),(R Z7465 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2437,Z3495⟩,⟨⟨Z647,Z6474,Z647,Z647⟩,⟨(R u94 Z1549 94),(R Z7754 u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u52 Z2672 52),Z3795⟩,⟨⟨(R u8 Z792 8),Z7092,(R u8 Z792 8),(R u8 Z792 8)⟩,(R u44 Z1829 44),(R (R Z2910 u104 104) u116 116),Z4404⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7267 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2168 u98 98),Z3259,Z4716⟩⟩,⟨⟨⟨Z459,Z6174,Z459,Z459⟩,⟨(R u91 Z1384 91),(R Z7526 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2471,Z3575⟩,⟨⟨(R u70 Z702 70),(R Z6564 u98 98),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1592 91),(R Z7809 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2777,Z3866⟩,⟨⟨(R Z829 u72 72),(R Z7136 u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1890 101),Z2946,Z4504⟩,⟨⟨(R u21 Z1151 21),Z7315,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u44 Z2232 44),Z3276,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1208,Z7385,Z1208,Z1208⟩,(R u101 Z2322 101),Z3310⟩,⟨⟨(R u27 Z522 27),Z6304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),(R Z7651 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2594,Z3647⟩,⟨⟨Z753,Z7041,Z753,Z753⟩,Z1659,Z2841,Z4180⟩,⟨⟨(R Z934 u66 66),Z7188,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3040 91) 121),Z4596⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5775,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1245,Z7433,Z1245,Z1245⟩,Z2404,Z3437⟩,⟨⟨(R u68 Z602 68),(R Z6370 u104 104),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u94 Z1531 94),Z7685,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u52 Z2655 52),Z3729⟩,⟨⟨Z775,Z7070,Z775,Z775⟩,Z1799,(R u52 Z2871 52),Z4312⟩,⟨⟨(R u52 Z1002 52),(R Z7228 u98 98),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2032,(R u94 Z3193 94),Z4672⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z6110,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u94 Z1350 94),Z7476,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u44 Z2441 44),Z3521⟩,⟨⟨(R Z669 u69 69),Z6486,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1558 27),(R Z7761 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3813⟩,⟨⟨Z806,(R Z7110 u104 104),Z806,Z806⟩,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R u121 Z2932 121),Z4420⟩,⟨⟨(R u21 Z1102 21),Z7280,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2214,Z3264,Z4732⟩⟩,⟨⟨⟨Z478,(R Z6196 u98 98),Z478,Z478⟩,⟨(R u91 Z1389 91),Z7536,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2486 u104 104) u108 108),Z3595⟩,⟨⟨(R u70 Z708 70),Z6578,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1606,Z7834,Z1606,Z1606⟩,Z2792,Z3880⟩,⟨⟨(R Z878 u85 85),(R Z7147 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1898 101),(R u57 Z2953 57),Z4528⟩,⟨⟨Z1173,(R Z7335 u104 104),Z1173,Z1173⟩,(R u44 Z2237 44),Z3280,Z5337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19108 ok19108)
