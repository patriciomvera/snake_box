import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s19191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1048627) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 13154385988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 663631) (lf 3473689)) (node (node (lf 756688309946753156) (lf 9127854088) (lf 756688309946753156) (lf 756688309946753156)) (lf 61026184060967) (lf 12913288354633530064926) (lf 3178861)) (node (node (lf 1253401) (lf 693632413309550606) (lf 1253401) (lf 1253401)) (lf 1564857) (lf 16040943843) (lf 1080958478769815576)) (node (node (lf 2214846491) (lf 96767761055776) (lf 2214846491) (lf 2214846491)) (lf 12819325103) (lf 17114833147) (lf 720660606197432346))) (node (node (node (lf 1335435) (lf 8590909520) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 8781641074365243818044) (lf 31339370061861) (lf 31339370061861)) (lf 14832804051) (lf 3506473)) (node (node (lf 7527046286980976582794) (lf 78074720927756) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1071961176731410574) (lf 1053968771944571042) (lf 3187075)) (node (node (lf 12416458905) (lf 107761669537806) (lf 12416458905) (lf 12416458905)) (lf 12953526453) (lf 9298240007367613317292) (lf 1080969475765305396)) (node (node (lf 855771900802187406) (lf 1071944679627030560) (lf 855771900802187406) (lf 855771900802187406)) (lf 106115691421873) (lf 139105067049149) (lf 846764698862321696))) (node (node (node (lf 13221601413) (lf 5682236760618164142088) (lf 13221601413) (lf 13221601413)) (lf 11342749833) (lf 14430150809) (lf 3350935)) (node (node (lf 88520417992841) (lf 720652914783420428) (lf 88520417992841) (lf 88520417992841)) (lf 97318390276241) (lf 16443547845) (lf 86871082860574)) (node (node (lf 18143888236557) (lf 78073916162062) (lf 18143888236557) (lf 18143888236557)) (lf 68723839311925) (lf 132507124990128) (lf 806234502379896840)) (node (node (lf 106113677893777) (lf 8117360116132747804708) (lf 106113677893777) (lf 106113677893777)) (lf 11953940559313576148996) (lf 3162371) (lf 846775147242684452))) (node (node (node (lf 11208351879) (lf 8117288043145546956808) (lf 11208351879) (lf 11208351879)) (lf 103915728511141) (lf 1810525) (lf 3244369)) (node (node (lf 1728659) (lf 882782498147827724) (lf 1728659) (lf 1728659)) (lf 1466515) (lf 16175128745) (lf 837768496401563700)) (node (node (lf 14832345243) (lf 130852219371546) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 16980549861) (lf 806241099718197260)) (node (node (lf 55528357437477) (lf 103365904662576) (lf 55528357437477) (lf 55528357437477)) (lf 12175328519692063621130) (lf 3195149) (lf 12617932860)))) (node (node (node (node (lf 548871) (lf 990895278289027123) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 1048656) (lf 3154452519) (lf 3154452519)) (lf 647183) (lf 3195163)) (node (node (lf 1155211) (lf 8707709954294892953608) (lf 1155211) (lf 1155211)) (lf 11142112670088899641358) (lf 1056849) (lf 3342701)) (node (node (lf 1261038684137005064) (lf 6936696425724523053070) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 1564851) (lf 68726792429613) (lf 1144046257217454108)) (node (node (lf 2080563215) (lf 120957017227296) (lf 2080563215) (lf 2080563215)) (lf 17114325167) (lf 17114816747) (lf 846761396367941658))) (node (node (node (lf 872488965) (lf 120958292590684) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145828) (lf 990899678751719492) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16443482325) (lf 3178801)) (node (node (lf 9961593097067773902854) (lf 639588121490604044) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 26941189365801) (lf 64328745918533) (lf 3539325)) (node (node (lf 50029859676187) (lf 130851414065166) (lf 50029859676187) (lf 50029859676187)) (lf 16711688377) (lf 13503584176538449985582) (lf 1144046259633373248)) (node (node (lf 18144022470681) (lf 990879887542419488) (lf 18144022470681) (lf 18144022470681)) (lf 106115557171361) (lf 1139548161054703804) (lf 990879885126164512))) (node (node (node (lf 1105927) (lf 8707502788712033533960) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 16644751512) (lf 3547567)) (node (node (lf 97316510998665) (lf 8117306059743079727116) (lf 97316510998665) (lf 97316510998665)) (lf 8855234388183685070992) (lf 130307497435301) (lf 774711504548495400)) (node (node (lf 51129237069837) (lf 8781713106670514438158) (lf 51129237069837) (lf 51129237069837)) (lf 95509714830349899919687708) (lf 811059) (lf 990890333439754248)) (node (node (lf 864779649745649816) (lf 882795692287361060) (lf 864779649745649816) (lf 864779649745649816)) (lf 125358017388676) (lf 3326211) (lf 90167940087844))) (node (node (node (lf 1122313) (lf 90169080578056) (lf 1122313) (lf 1122313)) (lf 130304812916909) (lf 8389369885) (lf 3391829)) (node (node (lf 954862087519273106) (lf 1062926485121794060) (lf 954862087519273106) (lf 954862087519273106)) (lf 12685090997) (lf 1117024664420122792) (lf 1135006071808557108)) (node (node (lf 12684894365) (lf 990876586591518746) (lf 12684894365) (lf 12684894365)) (lf 9298010295745849426076) (lf 16443547829) (lf 1071933684510515212)) (node (node (lf 88255274378863047984037892) (lf 129754184122416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1794255) (lf 3326221) (lf 655411)))) (node (node (node (node (lf 1106053) (lf 120952453726259) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 130857722298476) (lf 11745419427) (lf 11745419427)) (lf 16040714383) (lf 3277089)) (node (node (lf 1206980094170578948) (lf 1062924286098538504) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 105015240155279) (lf 6241787937) (lf 3309935)) (node (node (lf 10268893321) (lf 8781370833098833657870) (lf 10268893321) (lf 10268893321)) (lf 1564823) (lf 1639378441399468076) (lf 1080958479843557416)) (node (node (lf 105014166282395) (lf 792721500716531744) (lf 105014166282395) (lf 105014166282395)) (lf 35738356260913) (lf 2072701) (lf 84670985691162))) (node (node (node (lf 4630618117) (lf 130850474614894) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 1071977664975962192) (lf 97318121824393) (lf 97318121824393)) (lf 2007253) (lf 3359031)) (node (node (lf 6420178585566483398790) (lf 8117261023746805940236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1369129474381414440) (lf 13134604253569890156580) (lf 783720902490964012)) (node (node (lf 85232590957989897477251082) (lf 8117414147233648443406) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 855787295844221082) (lf 8855513644349823500462) (lf 2023475)) (node (node (lf 4362346527) (lf 103365099356196) (lf 4362346527) (lf 4362346527)) (lf 869299194305118384) (lf 140204578824383) (lf 87969521131552))) (node (node (node (lf 1543626759) (lf 6936669400828223897608) (lf 1543626759) (lf 1543626759)) (lf 26941055082509) (lf 6241869851) (lf 3293509)) (node (node (lf 792713258540826760) (lf 107761535320076) (lf 792713258540826760) (lf 792713258540826760)) (lf 1466419) (lf 1612353544697692198) (lf 783720902826508332)) (node (node (lf 51131384569869) (lf 90170288537626) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472891) (lf 2056371) (lf 806232303625043980)) (node (node (lf 1335331) (lf 1062939679261327396) (lf 1335331) (lf 1335331)) (lf 14362984582) (lf 3424519) (lf 1062947929356861476))) (node (node (node (lf 9740205152082650513412) (lf 738665114269679624) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 130303739076749) (lf 1135028616763703452) (lf 3162463)) (node (node (lf 1677910035) (lf 8781641047976964751372) (lf 1677910035) (lf 1677910035)) (lf 16443154597) (lf 136355549839528) (lf 1135009370343440442)) (node (node (lf 121508719763613) (lf 990876589007536154) (lf 121508719763613) (lf 121508719763613)) (lf 4228341807) (lf 2040055) (lf 738668407637180430)) (node (node (lf 99517413499043) (lf 12617121852) (lf 99517413499043) (lf 99517413499043)) (lf 1053962173398220938) (lf 3293455) (lf 14764703795)))) (node (node (node (node (lf 1138823) (lf 129750358917200) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 8117450194722365145136) (lf 1384489) (lf 1384489)) (lf 981902380739747986) (lf 3309861)) (node (node (lf 95118293082253) (lf 1062924287440945160) (lf 95118293082253) (lf 95118293082253)) (lf 131404458745999) (lf 6778806307) (lf 3473779)) (node (node (lf 12416393353) (lf 8117306060842591354894) (lf 12416393353) (lf 12416393353)) (lf 1515577) (lf 9298240007368016167084) (lf 1144046258291195948)) (node (node (lf 105014032031887) (lf 8707709967489032486944) (lf 105014032031887) (lf 105014032031887)) (lf 70922862567457) (lf 68726792364093) (lf 10738393120))) (node (node (node (lf 11074084997) (lf 630578719991365640) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 1062970466929311836) (lf 97318121808009) (lf 97318121808009)) (lf 1761367) (lf 3506487)) (node (node (lf 7600842271574514024582) (lf 6493974566855176880140) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030849709) (lf 130307497681093) (lf 131951865495580)) (node (node (lf 8043618172539944263818) (lf 882783600880680974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1548349) (lf 16175194349) (lf 639585921863368712)) (node (node (lf 88521357631633) (lf 129753378816036) (lf 88521357631633) (lf 88521357631633)) (lf 565315) (lf 140204243271870) (lf 11006828580))) (node (node (node (lf 10134560903) (lf 6051252706886319079432) (lf 10134560903) (lf 10134560903)) (lf 59926672416781) (lf 16846135515) (lf 3293515)) (node (node (lf 1204243) (lf 130851279847436) (lf 1204243) (lf 1204243)) (lf 417811) (lf 1892519) (lf 94567664255020)) (node (node (lf 103914654638235) (lf 103364428267546) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 7852564565) (lf 9395658764)) (node (node (lf 1017911383462019235) (lf 8781641061171104284708) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 44535120437257) (lf 3227913) (lf 90168544387108))) (node (node (node (lf 684626317392527492) (lf 9127460872) (lf 684626317392527492) (lf 684626317392527492)) (lf 1062946280693858444) (lf 1040475) (lf 3457381)) (node (node (lf 10671546515) (lf 6051225688587089690638) (lf 10671546515) (lf 10671546515)) (lf 417831) (lf 8255299691) (lf 16107307080)) (node (node (lf 121508719730829) (lf 738678305187987488) (lf 121508719730829) (lf 121508719730829)) (lf 12953575611) (lf 2040053) (lf 846754799298174990)) (node (node (lf 125906229502117) (lf 13153992772) (lf 125906229502117) (lf 125906229502117)) (lf 15906611405) (lf 3473683) (lf 15839158380))))) (node (node (node (node (node (lf 90119) (lf 1466496) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 14764703824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449747535) (lf 3490073)) (node (node (lf 106507) (lf 792708306576998408) (lf 106507) (lf 106507)) (lf 61026184060943) (lf 761937) (lf 3195245)) (node (node (lf 18143619768329) (lf 8707556835206096961550) (lf 18143619768329) (lf 18143619768329)) (lf 1515687) (lf 16846282987) (lf 6420178592157042720796)) (node (node (lf 34636831121423) (lf 103364830920736) (lf 34636831121423) (lf 34636831121423)) (lf 12819325087) (lf 16980599019) (lf 10335182874))) (node (node (node (lf 1335443) (lf 1062970466325332060) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 990899676335702084) (lf 26940786647049) (lf 26940786647049)) (lf 14295916741) (lf 3359023)) (node (node (lf 7527046286980775231620) (lf 639588118269378572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8781505959783715618958) (lf 1876069) (lf 3219847)) (node (node (lf 12416393353) (lf 9530114062) (lf 12416393353) (lf 12416393353)) (lf 12416622761) (lf 1957999) (lf 1080969476167958586)) (node (node (lf 855771900802154638) (lf 87969520812064) (lf 855771900802154638) (lf 855771900802154638)) (lf 106115691421857) (lf 139104664527069) (lf 87966299349024))) (node (node (node (lf 1351813) (lf 5903597689503081414664) (lf 1351813) (lf 1351813)) (lf 101716705222793) (lf 16711868569) (lf 3440961)) (node (node (lf 97316511015049) (lf 90169349013516) (lf 97316511015049) (lf 97316511015049)) (lf 106114751733905) (lf 16443547813) (lf 954849992085504030)) (node (node (lf 33537319477275) (lf 8707854072781503954958) (lf 33537319477275) (lf 33537319477275)) (lf 68723839311901) (lf 958515) (lf 9127223304)) (node (node (lf 106113677861009) (lf 792723702961012772) (lf 106113677861009) (lf 106113677861009)) (lf 11953940565910645915652) (lf 3195139) (lf 846766897885577252))) (node (node (node (lf 1171591) (lf 8707583853505326350344) (lf 1171591) (lf 1171591)) (lf 97318390243469) (lf 68725718605909) (lf 3293521)) (node (node (lf 10403111059) (lf 8117450174931155845132) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 16711999657) (lf 864790094165835828)) (node (node (lf 121506572230797) (lf 10335813658) (lf 121506572230797) (lf 121506572230797)) (lf 7084401006900703232156) (lf 16980549845) (lf 846775145632071692)) (node (node (lf 55528894308389) (lf 107763951239216) (lf 55528894308389) (lf 55528894308389)) (lf 1695949) (lf 3244301) (lf 12617441340)))) (node (node (node (node (lf 286739) (lf 1071960077420576828) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 129757136912476) (lf 6912548903) (lf 6912548903)) (lf 7449731087) (lf 3293467)) (node (node (lf 1171595) (lf 8781496930589865377800) (lf 1171595) (lf 1171595)) (lf 11142328850567662002214) (lf 663585) (lf 3162479)) (node (node (lf 10805780631) (lf 7231844330904412749838) (lf 10805780631) (lf 10805780631)) (lf 1466535) (lf 1639378441399517284) (lf 6420241643651337650206)) (node (node (lf 4228112399) (lf 129753110380576) (lf 4228112399) (lf 4228112399)) (lf 17114325151) (lf 17114816731) (lf 84667764465690))) (node (node (node (lf 2483101701) (lf 135804451029084) (lf 2483101701) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 1062957272789778500) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1810645) (lf 3211569)) (node (node (lf 9961593105863866925062) (lf 6051225687487578062860) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 35737416622121) (lf 64328745918501) (lf 3383707)) (node (node (lf 50029859659795) (lf 9530507278) (lf 50029859659795) (lf 50029859659795)) (lf 12416524441) (lf 13503584176538181550126) (lf 135799215906830)) (node (node (lf 35736342749213) (lf 1062937481580478496) (lf 35736342749213) (lf 35736342749213)) (lf 106115557105825) (lf 1139548160517701820) (lf 1062937480237834272))) (node (node (node (lf 1006706695) (lf 639585922467348488) (lf 1006706695) (lf 1006706695)) (lf 6789194545579406164104) (lf 16644735128) (lf 3178821)) (node (node (lf 97317584773261) (lf 8781388846397831544844) (lf 97317584773261) (lf 97317584773261)) (lf 8855301943827497320592) (lf 134705543946405) (lf 837761899331797032)) (node (node (lf 51131384569883) (lf 1071934785230585870) (lf 51131384569883) (lf 51131384569883)) (lf 95509714816837451367415836) (lf 111830139851395718072385586) (lf 1112510063367127048)) (node (node (lf 864779649745649808) (lf 8117450188125295378468) (lf 864779649745649808) (lf 864779649745649808)) (lf 125358554259588) (lf 3416479) (lf 135800692539428))) (node (node (node (lf 40134926082057) (lf 738665111048454152) (lf 40134926082057) (lf 40134926082057)) (lf 130304007577741) (lf 12839492372788973043740) (lf 3473749)) (node (node (lf 954862087250788484) (lf 1071933684510752780) (lf 954862087250788484) (lf 954862087250788484)) (lf 12416622757) (lf 131956832239784) (lf 864793392700719162)) (node (node (lf 14832378013) (lf 1062934181703188506) (lf 14832378013) (lf 14832378013)) (lf 9298023808193998979228) (lf 16443416757) (lf 1071933685114978316)) (node (node (lf 88255274414894044026257412) (lf 130853695766576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1925327) (lf 3162383) (lf 1466448)))) (node (node (node (node (lf 1138821) (lf 120958292295760) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 15838740588) (lf 15503515811) (lf 15503515811)) (lf 184723389923400) (lf 3359011)) (node (node (lf 1206988890263601156) (lf 1071931485487497224) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 131404458762415) (lf 8657805345) (lf 3342703)) (node (node (lf 10805780617) (lf 720654014295048206) (lf 10805780617) (lf 10805780617)) (lf 2023615) (lf 139104396091627) (lf 7084333445201925619756)) (node (node (lf 88521357582479) (lf 8117360113933724549152) (lf 88521357582479) (lf 88521357582479)) (lf 70922862583857) (lf 70926889492573) (lf 84670986248218))) (node (node (node (lf 4630814725) (lf 5239505895649074839560) (lf 4630814725) (lf 4630814725)) (node (lf 11879653543) (lf 120954869743696) (lf 11879653543) (lf 11879653543)) (lf 134705007206597) (lf 3408183)) (node (node (lf 7600770206283894702214) (lf 8781343810401557757964) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524526761) (lf 15906676963) (lf 16106717195)) (node (node (lf 85232590957988797898440714) (lf 8707709957593427836942) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1126004373065261234) (lf 9372026984762365821102) (lf 135804450734131)) (node (node (lf 2214830105) (lf 107763145932836) (lf 2214830105) (lf 2214830105)) (lf 869299194305118368) (lf 140204511772910) (lf 135800424497184))) (node (node (node (lf 2617368583) (lf 693629114774667272) (lf 2617368583) (lf 2617368583)) (lf 59926672416805) (lf 745555) (lf 3342661)) (node (node (lf 792721505079378060) (lf 9395896332) (lf 792721505079378060) (lf 792721505079378060)) (lf 434227) (lf 16040911075) (lf 810742500590780460)) (node (node (lf 10478164998020239958042) (lf 738675006653104154) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 103916399665325) (lf 1859763) (lf 738667308125552652)) (node (node (lf 10699552943005363372067) (lf 1071946878650286116) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 15436726406) (lf 3490055) (lf 1062939679999754276))) (node (node (node (lf 9740205152083657170950) (lf 96766150443016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 130304812884109) (lf 1135028616763637916) (lf 3318163)) (node (node (lf 2080579607) (lf 990868892426141708) (lf 2080579607) (lf 2080579607)) (lf 9002857885867424759972) (lf 1925227) (lf 105562780532800)) (node (node (lf 12684861581) (lf 1071941382300352538) (lf 12684861581) (lf 12684861581)) (lf 4228243487) (lf 2089207) (lf 9529876494)) (node (node (lf 99517413531813) (lf 129754989428796) (lf 99517413531813) (lf 99517413531813)) (lf 14832738501) (lf 3326223) (lf 14765416540)))) (node (node (node (node (lf 1204359) (lf 135805524607056) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 990888681219424304) (lf 26940786663461) (lf 26940786663461)) (lf 1744981) (lf 3375401)) (node (node (lf 6346382602072256233604) (lf 1071931486695702536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 855780697969049742) (lf 7181492323) (lf 3539315)) (node (node (lf 1253513) (lf 8781388847497343172622) (lf 1253513) (lf 1253513)) (lf 4362543145) (lf 8855504637150434525356) (lf 1080969475362652206)) (node (node (lf 7010483411371519295630) (lf 882793493264105504) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 70922862469153) (lf 114852675792889672658419804) (lf 16577200160))) (node (node (node (lf 13221568645) (lf 8117197971152999383048) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 1071977666184069212) (lf 11879653541) (lf 11879653541)) (lf 1761491) (lf 3522871)) (node (node (lf 79724190736521) (lf 720652911562194956) (lf 79724190736521) (lf 79724190736521)) (lf 106114751783081) (lf 125909316706469) (lf 774706006990356510)) (node (node (lf 8043618171440365453450) (lf 990869989521752078) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738222026805) (lf 132507192107185) (lf 693629112828510216)) (node (node (lf 106113677910173) (lf 130852890460196) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 8658083965) (lf 792723697793630244))) (node (node (node (lf 11208302727) (lf 87970057289736) (lf 11208302727) (lf 11208302727)) (lf 33538124849165) (lf 14832853147) (lf 3342667)) (node (node (lf 10109185075051814371347) (lf 9396289548) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1482931) (lf 16040911075) (lf 131952939237420)) (node (node (lf 121506840682651) (lf 10335420442) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472885) (lf 7852564533) (lf 12013633548)) (node (node (lf 1351717) (lf 990882086565675044) (lf 1351717) (lf 1351717)) (lf 745551) (lf 3260681) (lf 11811577904))) (node (node (node (lf 756683911430455428) (lf 120955406614536) (lf 756683911430455428) (lf 756683911430455428)) (lf 1062952877763625100) (lf 745503) (lf 3506533)) (node (node (lf 10671546503) (lf 84671925010446) (lf 10671546503) (lf 10671546503)) (lf 417815) (lf 16040960235) (lf 138548129792072)) (node (node (lf 8117414157133615939724) (lf 8117306070738196004896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953575599) (lf 2039993) (lf 846775145766289422)) (node (node (lf 6641602578041397330052) (lf 120959433146436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832738445) (lf 3490067) (lf 15838666860))))) (node (node (node (node (node (lf 155655) (lf 96762392371248) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 15838576720) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5436465167) (lf 3522841)) (node (node (lf 122891) (lf 8117360100739585015816) (lf 122891) (lf 122891)) (lf 61026049777679) (lf 1056861) (lf 3244397)) (node (node (lf 1261025489527685128) (lf 6051252710184853962766) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1515671) (lf 1941613) (lf 7084333436405832597532)) (node (node (lf 2214846479) (lf 107762877497376) (lf 2214846479) (lf 2214846479)) (lf 17114325179) (lf 16980599003) (lf 12013748250))) (node (node (node (lf 729663413244969092) (lf 1112518865097424988) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 31338833158153) (lf 107760730112068) (lf 31338833158153) (lf 31338833158153)) (lf 14832804051) (lf 3408175)) (node (node (lf 1171471) (lf 8117206980551277395980) (lf 1171471) (lf 1171471)) (lf 1071961176664227982) (lf 59930162520133) (lf 3416479)) (node (node (lf 1269787) (lf 120955809267726) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 13503584176538450182222) (lf 131954280824896)) (node (node (lf 855771350710796430) (lf 8707854082677108604960) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115691323553) (lf 139104664395965) (lf 87968916832288))) (node (node (node (lf 1613957) (lf 78074452492296) (lf 1613957) (lf 1613957)) (lf 12416589993) (lf 16644751572) (lf 3506497)) (node (node (lf 97317584773263) (lf 6936714439023520940044) (lf 97317584773263) (lf 97317584773263)) (lf 7084346957107568115856) (lf 15369543845) (lf 1026907586123563038)) (node (node (lf 51129505521691) (lf 8781641049076476379150) (lf 51129505521691) (lf 51129505521691)) (lf 95507501207548606221221916) (lf 974947) (lf 12013600776)) (node (node (lf 7084274890716363292816) (lf 8117414159328276348964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125358554316997) (lf 3227907) (lf 90165322604580))) (node (node (node (lf 1237127) (lf 8781370829800298774536) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 51133398294557) (lf 3342673)) (node (node (lf 810733705035399300) (lf 882782501369053196) (lf 810733705035399300) (lf 810733705035399300)) (lf 11363716799950966136882) (lf 16711983273) (lf 98965710766132)) (node (node (lf 121508719730843) (lf 792718202181648410) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808194401697948) (lf 16980549813) (lf 98415686582284)) (node (node (lf 55528894341157) (lf 11811815472) (lf 55528894341157) (lf 55528894341157)) (lf 1794253) (lf 3260685) (lf 16577429564)))) (node (node (node (node (lf 548883) (lf 1071960073394044988) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 130856648556636) (lf 11745435815) (lf 11745435815)) (lf 1958095) (lf 3375389)) (node (node (lf 1269899) (lf 882780299124572168) (lf 1269899) (lf 1269899)) (lf 97318524477583) (lf 1056801) (lf 3211631)) (node (node (lf 10268893321) (lf 8117288046444081840142) (lf 10268893321) (lf 10268893321)) (lf 1466519) (lf 1639370194860933164) (lf 1080958479172468766)) (node (node (lf 88521357615255) (lf 130852622024736) (lf 88521357615255) (lf 88521357615255)) (lf 9371810785588751483038) (lf 17114816699) (lf 98416626106394))) (node (node (node (lf 4630585349) (lf 129750962987116) (lf 4630585349) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 1071964472044535876) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16443416773) (lf 3309873)) (node (node (lf 9961593105864873598986) (lf 84671790792716) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1369121227842879528) (lf 59930162274341) (lf 16107307075)) (node (node (lf 85231410240267290920763402) (lf 792711605111881742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9150449853405299277976) (lf 9372026984762366017742) (lf 135800021213210)) (node (node (lf 2214846493) (lf 1071944680835235872) (lf 2214846493) (lf 2214846493)) (lf 106115288670369) (lf 1139544861982818492) (lf 1062937480976498720))) (node (node (node (lf 1543577607) (lf 6051225685288554807304) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 1794139) (lf 3195205)) (node (node (lf 97317584773257) (lf 738667313292935180) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497287824) (lf 9003074083391570215076) (lf 92368640999464)) (node (node (lf 33537319477261) (lf 87971265249306) (lf 33537319477261) (lf 33537319477261)) (lf 95509714830349899516968988) (lf 2056437) (lf 806229005090111500)) (node (node (lf 864779649745617040) (lf 882795695508586532) (lf 864779649745617040) (lf 864779649745617040)) (lf 1026937276964839556) (lf 3514795) (lf 990882085961695268))) (node (node (node (lf 9740061028098481635332) (lf 8117306057544056471560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103915460010125) (lf 1135028616763703500) (lf 3539285)) (node (node (lf 954862087519223940) (lf 76974404534284) (lf 954862087519223940) (lf 954862087519223940)) (lf 12685058213) (lf 136354878750888) (lf 1026922979286351930)) (node (node (lf 103914654638221) (lf 1071941381092147226) (lf 103914654638221) (lf 103914654638221)) (lf 4362592287) (lf 1040503) (lf 693632411363393550)) (node (node (lf 88255274414894044227608580) (lf 11812208688) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1925339) (lf 3211535) (lf 974928)))) (node (node (node (node (lf 1204357) (lf 129749620490291) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 15972958318) (lf 15503581351) (lf 15503581351)) (lf 6107603027) (lf 3195173)) (node (node (lf 1206988891270258698) (lf 74775381278728) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 131403519221903) (lf 8657707041) (lf 3482023)) (node (node (lf 12416458905) (lf 90169483231246) (lf 12416458905) (lf 12416458905)) (lf 1368215) (lf 139104396091565) (lf 864785691287486508)) (node (node (lf 105014166282383) (lf 8707655924293503942688) (lf 105014166282383) (lf 105014166282383)) (lf 35738221944865) (lf 70926889492541) (lf 10737836064))) (node (node (node (lf 9463472261) (lf 5682227753418909384712) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 1071986461069115472) (lf 11342766217) (lf 11342766217)) (lf 14832804037) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 6051252709085342334988) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783085) (lf 15369789637) (lf 711654512695427100)) (node (node (lf 6862900449933387776138) (lf 8781496933888400261134) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1126003273486450842) (lf 9372026984762097385646) (lf 806221308240166920)) (node (node (lf 4362346525) (lf 11006509092) (lf 4362346525) (lf 4362346525)) (lf 869299194305052832) (lf 1148555360443678910) (lf 11006271524))) (node (node (node (lf 9666265043505212620807) (lf 8117261021547782684680) (lf 9666265043505212620807) (lf 9666265043505212620807)) (lf 33538393350157) (lf 745499) (lf 3162443)) (node (node (lf 792721505079378056) (lf 120955675049996) (lf 792721505079378056) (lf 792721505079378056)) (lf 483379) (lf 1892579) (lf 837764098355052588)) (node (node (lf 10805813403) (lf 8707601877799440515098) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 9224480056518695862450) (lf 806234502648332300)) (node (node (lf 11208532131) (lf 90168544067620) (lf 11208532131) (lf 11208532131)) (lf 15436791942) (lf 3178761) (lf 1071946879254511652))) (node (node (node (lf 9740205152083657170948) (lf 103363220307976) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 846773498580074636) (lf 9298154428528259072156) (lf 3514795)) (node (node (lf 2080563219) (lf 1062926486464200716) (lf 2080563219) (lf 2080563219)) (lf 466995) (lf 7449976939) (lf 131954281414720)) (node (node (lf 14832345229) (lf 90170691190816) (lf 14832345229) (lf 14832345229)) (lf 8523341871) (lf 2023655) (lf 12013649934)) (node (node (lf 125905692598437) (lf 130854501072956) (lf 125905692598437) (lf 125905692598437)) (lf 15906480325) (lf 3358995) (lf 16577691740)))) (node (node (node (node (lf 1335431) (lf 8590590003) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1062946276331094064) (lf 22542605918217) (lf 22542605918217)) (lf 51132995625029) (lf 3408169)) (node (node (lf 7526974222789667537028) (lf 5682236762817187397644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1071961176731410598) (lf 15504023779) (lf 3252619)) (node (node (lf 1515673) (lf 738668412804562958) (lf 1515673) (lf 1515673)) (lf 4362543129) (lf 9298240007368015970476) (lf 1144046258425413678)) (node (node (lf 720663361889681550) (lf 990879885126402080) (lf 720663361889681550) (lf 720663361889681550)) (lf 96716463925156082222497824) (lf 114852675792889672658288700) (lf 792721498770374688))) (node (node (node (lf 1155205) (lf 8707493781512778776584) (lf 1155205) (lf 1155205)) (lf 101716168319113) (lf 1761431) (lf 3277117)) (node (node (lf 88520417992845) (lf 8117288045344570212364) (lf 88520417992845) (lf 88520417992845)) (lf 97318524493969) (lf 16443613413) (lf 783713206245113886)) (node (node (lf 8043618172539877081226) (lf 1062927584633421838) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311931) (lf 16175194289) (lf 720650710592782344)) (node (node (lf 88521357598865) (lf 11006902308) (lf 88521357598865) (lf 88521357598865)) (lf 55531042054213) (lf 70927023841345) (lf 806241101328810020))) (node (node (node (lf 1122439) (lf 6936696422425988169736) (lf 1122439) (lf 1122439)) (lf 59926403915789) (lf 14698569883) (lf 3178833)) (node (node (lf 1237139) (lf 792710505600253964) (lf 1237139) (lf 1237139)) (lf 1532083) (lf 16040911015) (lf 864786795630952494)) (node (node (lf 10537361549) (lf 120956614574106) (lf 10537361549) (lf 10537361549)) (lf 139101174472861) (lf 16980582645) (lf 9396215820)) (node (node (lf 55528088969251) (lf 1062939680603734052) (lf 55528088969251) (lf 55528088969251)) (lf 876623) (lf 3326217) (lf 12013928496))) (node (node (node (lf 756688309476966532) (lf 129751499767816) (lf 756688309476966532) (lf 756688309476966532)) (lf 8707709976289488437388) (lf 1040415) (lf 3408231)) (node (node (lf 14429708439) (lf 6936669404126758780942) (lf 14429708439) (lf 14429708439)) (lf 93696104730989123072213014) (lf 15906726115) (lf 138554572406908)) (node (node (lf 1302559) (lf 8707601881097975398432) (lf 1302559) (lf 1302559)) (lf 12953575583) (lf 8523849851) (lf 1112492471583473678)) (node (node (lf 8412526040113757855906) (lf 129755526299716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15906480269) (lf 3375385) (lf 15972810803))))) (node (node (node (node (node (lf 286727) (lf 990888681219186736) (lf 286727) (lf 286727)) (node (lf 2751782947) (lf 15972810832) (lf 2751782947) (lf 2751782947)) (lf 909391) (lf 3162395)) (node (node (lf 221195) (lf 8117414143935113560072) (lf 221195) (lf 221195)) (lf 61027123585039) (lf 761889) (lf 3309933)) (node (node (lf 1261038684137005078) (lf 87970459942926) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 2023609) (lf 59930565189677) (lf 1135039057962696732)) (node (node (lf 2080595983) (lf 10738073632) (lf 2080595983) (lf 2080595983)) (lf 12819226783) (lf 16980598971) (lf 806241100657721370))) (node (node (node (lf 1089541) (lf 120954869743667) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 8707854102468317904964) (lf 31339370061833) (lf 31339370061833)) (lf 14832804037) (lf 3440943)) (node (node (lf 9961448981879698046982) (lf 8781289767206029213708) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1450033) (lf 55531981545509) (lf 3441021)) (node (node (lf 17044376608787) (lf 129751902421006) (lf 17044376608787) (lf 17044376608787)) (lf 12953526441) (lf 13503516619794991923246) (lf 1135039060378615872)) (node (node (lf 1318945) (lf 8781641058972081029152) (lf 1318945) (lf 1318945)) (lf 106115557171377) (lf 139104127525053) (lf 135800424103968))) (node (node (node (lf 13221798021) (lf 8117206978352254140424) (lf 13221798021) (lf 13221798021)) (lf 11879653513) (lf 136353804877976) (lf 3522881)) (node (node (lf 88520417976457) (lf 738667310071709708) (lf 88520417976457) (lf 88520417976457)) (lf 8855301943827497320616) (lf 134706081079493) (lf 131951999713310)) (node (node (lf 33537051025421) (lf 990869991937769486) (lf 33537051025421) (lf 33537051025421)) (lf 95509714830349899919687724) (lf 1007667) (lf 98415418146824)) (node (node (lf 725166411895472272) (lf 8707709969688055742500) (lf 725166411895472272) (lf 725166411895472272)) (lf 116561924366468) (lf 3252619) (lf 98417297195044))) (node (node (node (lf 1368199) (lf 720650715760164872) (lf 1368199) (lf 1368199)) (lf 103915728511117) (lf 6241820701) (lf 3375445)) (node (node (lf 954848893111255172) (lf 990868890010124300) (lf 954848893111255172) (lf 954848893111255172)) (lf 103916265447589) (lf 136355549855972) (lf 131953476108340)) (node (node (lf 10805813389) (lf 882790194729222170) (lf 10805813389) (lf 10805813389)) (lf 9298023808194401632412) (lf 16443547861) (lf 990868890009886732)) (node (node (lf 88253503491431971867082756) (lf 120958090969136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1925325) (lf 3293453) (lf 13154803780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107764152664132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 14764998748) (lf 15503532199) (lf 15503532199)) (lf 1695887) (lf 3211553)) (node (node (lf 1155085) (lf 990866690986868744) (lf 1155085) (lf 1155085)) (lf 131403519221927) (lf 8657805393) (lf 3285391)) (node (node (lf 1253527) (lf 8707583856803861233678) (lf 1253527) (lf 1253527)) (lf 1564839) (lf 1639378441399517228) (lf 1080959578684112926)) (node (node (lf 88521357615247) (lf 10738466848) (lf 88521357615247) (lf 88521357615247)) (lf 1581121) (lf 16846250171) (lf 990876586591281178))) (node (node (node (lf 2483134469) (lf 130853897240686) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 1062970465587003472) (lf 11342766245) (lf 11342766245)) (lf 1745093) (lf 3391797)) (node (node (lf 96217938927759) (lf 693631313797922828) (lf 96217938927759) (lf 96217938927759)) (lf 1369129474381430828) (lf 13134604257418382426148) (lf 131951864864796)) (node (node (lf 85232590831888008332066826) (lf 8117360104038119899150) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 105016045559963) (lf 9372026984762366017710) (lf 135800423866400)) (node (node (lf 2214846489) (lf 96768029491236) (lf 2214846489) (lf 2214846489)) (lf 7121298999747529801888) (lf 8658083951) (lf 87969520574496))) (node (node (node (lf 2617319431) (lf 84671522357256) (lf 2617319431) (lf 2617319431)) (lf 33538393350181) (lf 761947) (lf 3227973)) (node (node (lf 720655664502898824) (lf 96766418878476) (lf 720655664502898824) (lf 720655664502898824)) (lf 8855301943827363070096) (lf 1892455) (lf 131952670801960)) (node (node (lf 51129505521677) (lf 6493974574551758274586) (lf 51129505521677) (lf 51129505521677)) (lf 106115557187757) (lf 2056439) (lf 1112473779751305228)) (node (node (lf 864779649611399312) (lf 990882084149657636) (lf 864779649611399312) (lf 864779649611399312)) (lf 15436792014) (lf 3383707) (lf 1062939679261089828))) (node (node (node (lf 9740205143286557491204) (lf 8707601867903835865096) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 130304812884133) (lf 995415378645057692) (lf 3277149)) (node (node (lf 954862087519273092) (lf 8707854071681992327180) (lf 954862087519273092) (lf 954862087519273092)) (lf 16443220149) (lf 136355549855912) (lf 131953878761530)) (node (node (lf 121506840682637) (lf 84670985928730) (lf 121506840682637) (lf 121506840682637)) (lf 8523358271) (lf 974951) (lf 720654009127665678)) (node (node (lf 99517145063587) (lf 107764756545596) (lf 99517145063587) (lf 99517145063587)) (lf 1925259) (lf 3244303) (lf 2023504)))) (node (node (node (node (lf 1335429) (lf 129754385449040) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 882802289357127728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5704933395) (lf 3227941)) (node (node (lf 9887652997285959254020) (lf 990866693402886152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 131403384938639) (lf 6913040483) (lf 3391859)) (node (node (lf 1319065) (lf 738668409583337486) (lf 1319065) (lf 1319065)) (lf 9076653869361316282518) (lf 9298240007368016167116) (lf 1080969475228434476)) (node (node (lf 87421577519247) (lf 8781442900588476366880) (lf 87421577519247) (lf 87421577519247)) (lf 70922862567473) (lf 70926889361469) (lf 12013797408))) (node (node (node (lf 1122437) (lf 76974940848136) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 130850474541136) (lf 101716705222821) (lf 101716705222821)) (lf 16443482325) (lf 3473719)) (node (node (lf 7600842271574581174410) (lf 87970325725196) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524526737) (lf 15369789605) (lf 85771571232796)) (node (node (lf 8043492070650799079562) (lf 8117450176030667472910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1126004372998078618) (lf 9372022478413690945710) (lf 639585917299965960)) (node (node (lf 10625612834976808796184) (lf 120957285662756) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 869298094524989600) (lf 140204511772862) (lf 12013830180))) (node (node (node (lf 9597689991) (lf 8781343808202534502408) (lf 9597689991) (lf 9597689991)) (lf 59927477755949) (lf 14832853203) (lf 3195211)) (node (node (lf 792721505079361672) (lf 129751768203276) (lf 792721505079361672) (lf 792721505079361672)) (lf 417827) (lf 1958119) (lf 864785696119324716)) (node (node (lf 88521223397517) (lf 738675009874329626) (lf 88521223397517) (lf 88521223397517)) (lf 106115557138605) (lf 8389566565) (lf 738667312688955404)) (node (node (lf 15235063971) (lf 8707854084876131860516) (lf 15235063971) (lf 15235063971)) (lf 126458200178822) (lf 3211529) (lf 90168543830052))) (node (node (node (lf 6198790635083801870468) (lf 107761266884616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062952877965025444) (lf 1135028616360984732) (lf 3391845)) (node (node (lf 10671562903) (lf 1071933685718958092) (lf 10671562903) (lf 10671562903)) (lf 466967) (lf 7449960547) (lf 1135012668878323776)) (node (node (lf 14832607389) (lf 6493992592248802672672) (lf 14832607389) (lf 14832607389)) (lf 8523341855) (lf 2023639) (lf 16577052686)) (node (node (lf 125906229469349) (lf 12617515068) (lf 125906229469349) (lf 125906229469349)) (lf 13758931085) (lf 3391763) (lf 15838576691)))) (node (node (node (node (lf 1204363) (lf 12013535312) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1071953475720052784) (lf 26940786663433) (lf 26940786663433)) (lf 1531287651155091538) (lf 3424553)) (node (node (lf 7527046280383705464964) (lf 6051171644292049518604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1071953480082833550) (lf 15504007331) (lf 3449251)) (node (node (lf 10805780617) (lf 103363622961166) (lf 10805780617) (lf 10805780617)) (lf 3825541145) (lf 9298226494919463764140) (lf 1080966177230372916)) (node (node (lf 855771900802187414) (lf 1062937480238071840) (lf 855771900802187414) (lf 855771900802187414)) (lf 96718788228421268288241696) (lf 139105067180253) (lf 846764694902824992))) (node (node (node (lf 11074117765) (lf 630578723212591112) (lf 11074117765) (lf 11074117765)) (lf 12416524453) (lf 16711868629) (lf 3309885)) (node (node (lf 97316511015053) (lf 8781370831999322030092) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607919) (lf 15906676901) (lf 864777999537930270)) (node (node (lf 1286173) (lf 1071934784022380558) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 16175177905) (lf 806232303356608520)) (node (node (lf 106113677910161) (lf 792723699739787300) (lf 106113677910161) (lf 106113677910161)) (lf 11953868501719538221060) (lf 8658067521) (lf 846766893926080548))) (node (node (node (lf 10134610055) (lf 720650712538939400) (lf 10134610055) (lf 10134610055)) (lf 59927477723149) (lf 16846119067) (lf 3211601)) (node (node (lf 1269907) (lf 8781496932788888633356) (lf 1269907) (lf 1269907)) (lf 1466531) (lf 15504023721) (lf 131953073455150)) (node (node (lf 12684861595) (lf 129752707727386) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 16712114357) (lf 16577036300)) (node (node (lf 55528357404707) (lf 1071946879858491428) (lf 55528357404707) (lf 55528357404707)) (lf 876635) (lf 3178765) (lf 12616958003))) (node (node (node (lf 756688309946753158) (lf 130851011411976) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433647) (lf 8523571231) (lf 3457383)) (node (node (lf 7895918115861830975622) (lf 7231817309306648477710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515699) (lf 16846266603) (lf 139654084034686)) (node (node (lf 18144022454287) (lf 738678308409212960) (lf 18144022454287) (lf 18144022454287)) (lf 17114341567) (lf 8389615707) (lf 1112518859862933518)) (node (node (lf 8412490009117514285188) (lf 130855037943876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1062970472097415308) (lf 3408153) (lf 15973376110))))))
set_option maxRecDepth 524288 in
private def p19191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a96207806301711a8e06f80e68d43024c00080aa8d3f090403e469d8b1a0e141994671830e19c400280a88d37008c072469989ea0a0c294424380c61902118c23104860c5a34bc40f00c602ca34ac02915dd1a2e16e8ad88cf300dc550454d811a1532195c057065519de0418a808b8f00c42e3467587722be2339c037153d19c60438a8889a315bc26843bf87720efa1e1c3b907850f061dc83c0825b021c0964133810e04ca098c087026104be043812e815b021405640a7810a029a054c085015102460418090812b020c04a40978106025a324c1551585161e16e85868c83103452746058c9218122fcc69f0bf1015634f80548b9319042e445f38c8217ca1f0c6a307c1003e351800e8c2b1a8c30a45d38cea174a2e1c6750b85196634a86788caf1a9434b45d18d4a174232ac6a50ced074e35581d281b71aac06d463f8ce618fa2e2c69d0b89184e35086128b831a842e046398d421a2a31bc6a10ce1152e34d854a8c6b1a642a543e18cae0f82319c65907c1184e32a83e085fb18e417e45fb8c6e0bf22fcc63505f917d631982fc83a7184c0e940db8bea036a2fbc5f901b5174e2fd80da8ba317dc06d40558ba201522e1c5d300a9003e2e1800e8b93172400745c58b8a003a2e0c5c1001d153e046854e8273023409c4135811a04d209dc08d027504f6046813c8163022c05840b9811602e22d9c5730b650cde16e8336866b0b7419a45b58ae616d209bc08d026d028604480a081470224051409b8112026a2dcc5730b71076616f81d8816f022c05b40b3811602ca04fc089013d0276044809c80c310440304a6181122982585c113006e01e2584c317022a0bac0724b078c9a175a582c40d07e12b9e22c8ae694d70fcc5354ac381162b0a581c3e307d211ba580c28d062d1a46339869095ff12d4260855495fb109c1e64afb84fe149a576c11315d92bce1d68af2810303340404af98062097425685c695ef02142eb85ed00de02a4080817d038d2bce02c8af295eb0e9414982cc8bbb031c2ee4af380b60c5a576caed01cd2b0604480cb07f62b02578c4f50a512bbe55b806f063e2942576c01b00ed26c6342850c8bbb02241fd816f006a02722d4c6410bb9158612e89b08103047c123807f80fe004404042978ac216a2102c3f3084e011c1e341fd847e0c5a05ac205002e07f2030c08b00c20a5c05a4aeb86460392574c197062d2b9e22b85548493092418b463b85fa192431d46098d461822572c02301d515762ae85a895c70fcc01d8a8495c3175c2f0c6a30bc12b7e02383c89587063c561458b8b16290256ec5990a1d2b6e02b803700ed2b662c384728d2f1a5c2a54ad7807a057406f80ec95ab00740ff4075883611d2039c075000201ca199c2dd06652b4e02b80bb14b92b4602b8035017601ea567c3f1159b140c28085548cd30bac18b46318c6219a2565c10101cd161e2c3833283db03ac17181ec8d1f10d4073463d8d1e18f22f4c6410bd1184634786109593022402b80bb01652b1e1fb8041098a0f22562c08d1587037c2a74ac182de027255fc02901252af6316866295770f74559423d847a01f255cc171039d2ade0148070956b01741e94ab39552024a558c117155f10bc0734aad84c20b12555c2e105be0092554ca430a1d2a9e11181e6954b08641584aa38b22143a316c6730c592a060188a8095432a7c11a8316953f092408c807c953b0114343c3f3150916de0c98195062d0d4e33986868663011c1e542f38ae60e142db41f185ba0d4c1798331008607c454dc0df00492a6601d83ca952f045c0e44a9580de17ae2f586a10ba92a4e215847495230c1418081a48cb7196c1f04a8f8c9a197a546c5e90c821992545c04b0126178c03885d98d3a1762341c6a30d05066e182830103352a2622a8187025d2a1e35480928c9b1a8c3264a85884e0f1a541c6070bbd2a0604883bf0d5317a432086528c8f191c32486a88c5f046c03c45cb803e004c08b80e685cb172c31782e494ff12cc2aa4a7d823e01e253dc11f039129e6210855494ef10ac2254a71871214c2528c22905fa294430d42e585a60b92188c57314e106863528668833b067418881a08cff1a5433f46318d4a17fa2dbc58d0b6d173e2e7863105f9187e34f861e94eb041c539c2fd14a217f2311c11f00f9180e114861b0b9e188c14545cd8b9a180a538c5810b6529be16d82f294db046c03e48cf935e27a412e88ce8b5b097c4f042a183c208a214fc29f061e0a822d5c11702d6073a10bc1d5042d153e22d81368a9b06440c6813b05ba0ccc2a78316876f16b42a685aa876b0edc18083b494d710d42374a6982ce299e044803d01392996044827107fa00fc04f46858d0a193e34e864e94c70c3c1d84a6187f600f40ba809c947f010451f4a5f811201041fb809e94bb022c05a4a5b805e0944049862b855a1784351862a8657022c05980b500f601e407e83870656083a2e3c0930bc6171c32783c08cdf1a3c3374a59877212b401983c094af044c0724a558ca21866339861894a70a0c0554617805e185c049c083012502ae04280aa94a31aac3184a4f89ae0f4a526c24100f5292e1c58a498b022902523c5df148b1a842f546078d42181a521c6870ce6179a30bc1e90bc61a7430b4a418ae616da107c575041e0c5a51fc3f7079128f61228233062d) (ReplayFast.packedGroup 6 0x4125bbc06516ed0f1e1fb83c6827b0e2c09e4bc582c62f12612c6710bbd2f6e025840500de17645ed4c0b87b2012c20285df0bc629142ec80ab015201c460580f306e60824611c31f14e930860a3867095cb010c57282028bd7012c2028a810bd6302a60fc1410a413076031840f07a12c6e2068b1a9837100c2094c19808603ac0118200982f061c5404c1584b6025a609c17701d112ee1fd817901450f3625d8047079930460258bb700e1303e456825f12bd303603183d298170f64016806e981300c40494c07880a02aa602c405152b012c54a80aa8ce3181c52284090ce11aa601886a8814f012c0534c03880a104a600ca8f0825231612c825304ae23125ffc031150e0efa5fec5750ae614b25fdc02b17f3012c0384bf7828e02525fac06507a52fce02180e48b8f0ee42e34bf189ea100c3094b1f80962c7c2ef4bef84b2143a03cc035018e01e25f6c43f07a111de2f1864f077e106c238c47107ca11da5f5c38705392eee0a08259012904460188bba80f701e403d820d02212fa60bc826701412aa6554809697cf056c2a74231832e08c2174c0290096191c0548ab700de0dcc07982a904121a5208cc11905d203922c6c0cd0b192f9654783be8b0b0524290c0310121110e03e844307a1146628c83e70a4108460128aab04220c5a2c1c5830b0a0fc214cc299032a02da5f1c3fb02de11ba5f0c3b907b2171a5efc063081e29721cfc5bd06df0dbc1cf4bdd87ba2f6e330841297b310142098bad01552bf6042818708aa2bf40544bd7819602825eacae70b3e11b25e9c02f04ba024a5e8c53b082214c25c8cb910d4d2f3e2c8846c979b11bc23b844d0b22184c340850e971f2e3c57942298452187630e84ae979712544fb46ab8a7a1aaa5e4c48f13ed2f1e1f6851a978b116c237461d8caa18725e1c3ed08dd2f0601e817501452efe0ae8af2977b00a45ddc14f01212ee622d813a976f2c7c2ea4b3b897e2cea5dac57109d12d66290851b0b062d625d9c23b04ca0b3a5d8c5c50bc52ebe58f865c975b17cc3324bab819629a25d4c5a90cc917462e885f4974f00a4546c50d0c53290c049449f951a024a11ec45107c1084e522862883b303f4012813b093e084c1c181d9062e046411e4ba5803601f257ec5f30cb507e62b481f88c672bf43194ba3800e01c25cfc0bf1645295612984f5173e09220f4ca5503d12e8610c82c8964b00f41fb8b24973f0d4c3194b9d806612b41e14b9b805a0efc037841b159507e60fc8a6e95932b241c38ad2973310345674b97850602b25b4c13b16d204da5cac24104010cae207805d07a60cac1e84b9380ba1902529c40b14a502761fd816301392e4630f822c8ac711cc23785630b0615525c7c38302752e3625c84c70aa92e2e10984c503b12e260bf8a80950b01041fb8a8495b7084c24f81d8849312b411a423180ae030c580823102322b6a11ac4f50a19048e11a82488223048c0888316970f101c3094b0181662c0452e4b8588be0e041994b5b884a2d6a580c38716012e0e0b08b8181be04ea0f6c5d70bc22b62035c10100d607b21e4c3c7079212d4216400b81b2002c07682e303d50cc6262833096ff060422a812e95d306645744b7d87ea2c9a2afc55f0af629ba5bdc04516f30fd45924a6d806e29b2351c1610d452dde033831696eb10240c280a896e7037c01b8b718856046c0734b6f8152291c0484b6d87f2168c21b847496d711d409d8b698706161a5b3c04b00dd1aa6354809096cb135c2754b6387fa09c401f80a2960b13ec5824b6187fa032c13580a096bf09440494b2180722c820f7c08d01be03940f780248ad703942b580e69543104455046a98d520f025aec5ed0bc2024a5adc4ff16b313f42aa4b5781ca039c2b58a6e96ab17a432d4b5381de079a5a8cae70aaa13fc1f84b3f8a7213ec25f8b3e969f128c1e04b4d8086039a5a5c4090c8d2abe0228aae89930fd42644a8989f6103429c8a8894fb102453e4b4989aa12825a3c02303fd13262648ade81df0b8c074c0ef002a03a259fc4d3167d2d161288223157e2b8455b4121875a04840e74b43831e02e25a0c45d0aa91aae06286ab052a01840ca81930b6e28f41d682cc967f0fe428b8b3d8b462b9c1f84b11831e2c4259dc26504762ce602181ff0046039a59bc3f9097a12cc573847308de167c53c4b358702161a558c045156129f60c380a88b6b030402b8a7c8b1b08c403b41b994ba06e405c4385870a16342da4a7f897a29fa31ac4af0cb218d233fc3e307d6146a2fdc67f0bf52cce059805f062d2cc627d853b0a352c4e2058b12965f13ec29c851a885b108c2168554965b11440994b2b83c20f02594c53f097e146a593c03b164b10bc1e34b23807e098c04d4b21848201da07cc0f901f6009258fca450151159e2b384cc963b006c03c4b1b89ae0f3a58cc05d00492c1e58383c0962f047c03f4b1587ee010404e4b138096294a269c1d709a52c460aa8af2961f07540124b0d88a204c2265c1550d4512ee25d84cb0aa92c260218b0895fb1a442934af9807208e403b4af381be04da577c3a515e52b66014809095870fcc0228afc9543031414a8a5c953f1034544c4d70a612a0602580a8822b096455f410b8216045418b4a4f881a0f42269c4b709a61282355c0c5052a104405b4647809602aa2cec6470b39)) (q (ReplayFast.packedGroup 6 0x1db43b785c100921632199c53f0fe208c406183f905aa091c1a882c909fe0a4419986ee8fe314fc11885a707f2083c041851d0a320fb4251807500921fc43b9477197d21dc23f8c5a707f2147427f83eb0e62030c52e80b3070e0b4416a8247059e0e9c5808197066e1bba118c53f191e1fc41188c9718be0fac1a8c51d01860b54169824716520b2416782910cf2161c3704231992e1fc429f8231041e0ee4041824717221dbc0a78bb1009229b2118c0c30b0a091c1a8851d07d608c264bc3e30fe2317c647c20f0ee531fe01880910bce18fc16a82d304b6320c1a584a30b22146262fc585046130ee17680b48463030c02b80b314ba0e1c16887830e6208c21a8c2d505a60b3c1a8835b0dc107a601981e897ef097c61d4afd88122bf21b3c31106cd1a8620286a0888701742214be984ca325a553c02b154d2f4612f8bf68b5b09642d64119806e04622b0c25f0ac12ece29f8bb297830a545e84b2984ca2ca206dc2d901b5174e16c85d28bef0b642fb41d385ae074a53dc3fb17d10a662088298936326c41e047bb87f62f022adc3fb0ab519e61ad8c5e878f01041e344d38a02134a339c3eb0a39083e01883b9010a0b6416b8a7b0cf2083c53d87bb010a14fc63f84a319160fe42d3851d07da19cc03a4c7f8a7e1eec63f8b2f8a322a0e2d387f094f71eec0188a8319162cbc12680930bce177c3168a4517261ff420587db050602b40be8801055e0e3c1cd879502e229ea597ca83041f323c3dd8c8b0b4e0fe401883b9165e147c3fe83eb09e60fb4205820f00920f4c26787db0506149c34685e10a4204fc239420f841e1f6a647c4a3097e1ed45af87da9507021464783e707da322c3dd85a70a7e09a428c84a300ea01241f5824717220b44398879515061e0c1e9816503b101d601883b905b20b5c2e08bb10c9604fc03a83c2991f14fc3dd826918ae322a5afc03116bd2a3e547841298af0fe462b4b91819a0eac1674a8385b20b540a08a828f771f7c01883b9010a0b6416b8b9104aa024c2ef85c10f7619ca5c8cc9b0fb51eee02e81ef00d2326c3ef8c8f0a0a31fc64e87bb0f06327c3ca47bb8062024c2f3863f0c320bd42a382f90a860b5416b82d3029a31dc1a583450f760e640f38b910b3532861cb8346993f0b4407f4c9d84b61ed2547ca8f078119e61268678993732643f485c90e8519e604986790bbd2a6e0468a9a9933091c64a4c9787f2091c29f8039165212fc0ff83eb003a110c2784c838062096c6418092992b01745364c9382c22dca648c0f70345323e64781470fbd323e6128520950705fc2908a83025932360a081470f3d322e63f87f09913116c0ad8472990f0dec1514c858b4e31d25afcb5f04a2320e2f3861903d519e62e0867380961d0a2e2c24100fd0f5627a8526841f021416c82d70b8907be1208a6c81ff0174536811b006e037c0aa856b03de03943398a6f02b2083c21e818d01fd083e02e86730cf2083c2bb83d48b8b17142f78a5298fb106c63e4c81948214ca63bc25518ed31fe24187e8965b01243204585829216145418b2c98fb00dc08984ca965b0b6416a8b2c97630b6416b803117621482538ca710a59316e01c8c5a98f706441d281ca83b30f4401b808d01be116c0ec854e8b1b037c09d8af3070600dc0898c410b1930f60218c3c8ccb042c5f941eb85ae0b4c01781ea8b9310141dc808505b20b5c02583d9005a104c2e48664958b05845624aa785ae0b4c5534c7785aa0b4c0a68c7698f311645c64c77872a0d12124c253049131d622d816508e905660ac832f032204d257cc11315f131ce1418a5a96e3046c5b84c71832a048a52fc27714bd18ce203863298df291c60b4af780962bda636c373041203cc34a4669961e19a2635c04b16e92efe2c3833309fe14725b5c3fb02ea037c22d8b6b177d2e6e0ae80df17352e8613f8ba094d7116c0ad8a6a978b0fec5e241e983d20f02634c40901512e1e01e80a28a6b113c5c3452f8a6a0fac2974c6787fa028a632c0df02692c3e0338b0e86cf16e4179837f06cd318e2af84f098c30e0414d4c5f864215962b28a6e98bb09744da4c5b847207fa1c4c3890b712c7e58f8ad88be3102c2f8468f88ea128c20d83c2803f004c00f868e83db00a402581ed00e118f61be83b28c4f025c1a585f98c7a1792145c5f90c4e0a2a62cc27f0599315e2d3851c8c5f00dc3174b71806e2e945b84c55855a0c6c157455b82f2156a629c02f16bd085e26c821698a316942aa4c4f844609441584c4d80c6009211fc2e7047e07ea533c15d14cd312e1278c3098932c4c1418212982f102460b421384260ab22adc03f04da028a172c55b05c917c62f880aa9847191c104804b015200a403780f306e6308a623c11b00fd2ede5db806e95ab004456a45f18be21a442944c45832a28f2621c17d020207325d4c4050096104c5d4807095730eac55c4c4181c6063409b4c3f82da026a61ec2ed03f52f1e1f28bc69877166427a8aa89873082c61bc49709a1060e0c18a808c6b13d427c8634986b13ec1fc858b07e130ce1fe8273014130c61ca82b095a700d41e34ac9805a0f641df407b95a62b2403d4c2f80620efa616c04b05d2078455b451387f20fb42898474985709640494c29897e1462613ca8301210bde51e8317074e0b1a084c3a7046e0b3a082c10905ee) (ReplayFast.packedGroup 6 0x3192353c47308e210a4573468b88b62e0a33dc015168d08de11b82eb016919ce0a68151133918f612d89b48c430eac1b545f987ca0fb428e45c3818a018c34b8193160116de2ba857700c60f5a02fc2650a7e12fc11d80af016a0b6c02f451387f21464289851e816f02dc4dd40b1818a0a440ca80b0851b0eac4fb40b784b627d202fc0c50cfe017c146829104620eb412282ce80bf031452e80b70592017c622459b8aa229022c2c2690a93169c28c45478062127e24f84128a87219c247886088bb0fe42d3863d068d0d2e24489ac869315d41eb434784d2315a17dc3f916a10be61f1867285eb12244c742d788aa184a16ac2ed15ca02d4080821900e50b4e29f8c28845b0b6c16e8368841f0b8416e813a83d7161c09d4133841e1dcc2a381eb0fd2015412680310126179c31f8c8b045a1f7c2c882d505a631dc0998347072e19243d7422d80aa0934018809305b2177c3038c8b07f20b541a4822d19121b2c3c1422d869200c41dc808305ae0b6402a824d0126177c2e0804919160fe409f87df028e117423b807507b21cea0f5c03100aa093404985e70c7e151c16a82d30fbe07ac2c8834b028e1fa4645822d08b61e0a0f5c5470fb61f7c3f4805504ca093401880930bce186464583f90f6a08b40f583ed094614fc28b422d80aa093401880930bce141416982d70a92150c17c82f505f6083c1dc808305b2177c2e0822d083618fc64583f905aa16142c8834b027e11ba2c2c055049a00c404983b901060b5c16c85df0b82083c17d82f505f2150c2a482d30a0a08b420d83f908d908b601880930bc6193c2f3861915920f0c2e186210cf608b40f384ae8a8f166c2a3805504de093401883b901060b5c16c80930bbe170402485e70c3201d42c2459b9916169c02a83f9049a00c404985df0c0e0b643ca858d0f0605045bf458d88b6059423945858f6a2a9c3a143498f2a0d243ef454780aa09a43ed445d88b611ca1a4c0310691015610780550ee50d1606f815f00860bb4076433388be2d02096c05700eb0304585405580aa128c09680750fb504b65af84bf0f6901563f480750666117402a87db07f20b54018812d0fbe095404985e70bc218fc32f81330a3e13ec27f87fd066a306c36a83d901821d0a099c25505aa0b4c2c8834b068e051c1cb8790825b1174324805588ba0ccc03a803100aa20144f883490f4501562308075041e0bec16c854705f2150c16a82d705a6141401883b9010616142c6812d04aa024c2f385df0bc218fc30385c10cbe31dc3c08c8d02660d141a583db072e166c20986a707b20152096c79f0f120604096458d88b60fe406f8161158a04ec0cc868a8b0b122c3ce445d866601d422e85b7100a27c4408858d0b0a16443c58569162116de22e833300ea16dc24182d905aa00c440482550126177c30385f90f1e051c365c455026517e60c780310772020c16b82d91012095404985df0b820124588815507d20f941f68c6501722cd428f445d866601d422e86cb100a27c43d181110bf231da365c0750666120c22e463d87da11ca313c0230c3b045c5f945b78906201a199c33319160fe42d3851f02ee10ac289456987ca0fb428f4333866615a22c6c2d505a600c412a81510c4d15a628c859100ea0b5416980310ad2024c2f3863f0fb61f7c65088008ad31f6c12a87de88bb00c440488070f520d2612a8c770bf2024a199c51906662f1c597858516221e0a199c5a706662074242881086672a0c248879485ef045c5a642d196b611d203ac075191d04b616c82d500620504613812c80eb14fc03a42338ad229ba118c5b7166504e62bb80fd062d02be2ba8bb480eb01d405782a705ea0be42a1854905aa141409c8075015e0b6416a82d700620ee404187df193a024c36a85df0b82012411882cb14ba0de419942318522161c3da85190946320a09cc1db097e08ec28c82c90522161c36a86cb0dda18741504075815e01d4118817d0ee204e2118c0af00ea0b4411882c9059602c411983a10756017c39782f6846302bc03a82d1051a0a443ca8731075605a408581c482730b4409c82c905960e841d5872f0f5228f42c281970f0104e616882910f2a0eac0c9818f059e28f439685850e6501d605782d101061c7c1fc85a718ae14641f583ed09fe13f425184bd00ea0124059817d0ede1cc453c8474815f03143ca8231018a117425f823b178e146405a871f07f22ca41f580af02722b5405c41398b220b5416980310522161c09c80910bce18fc3ef880107320d2209cc13f191a053409c8788815f031405782c706430c8431e445d84621f7c0a68c7f0f6908c606287950462020c3bc845d07f2169c62b851907d60fb425180b9009201d222ec3b9010611745d88049081e02e222ec2d10dde16340a7845f178e11743998a7e8ef305f438f877187f2169c62b83ed08e61dbe16c82d5006204fc0b280910bbe181c09687828edb13ec26b8bc08463031411882950f2a1ff4018871f0b4e146425187e908061d0c395c3d9151d1c7e38f87e88ddf1bbc2c6471f8922125441346ef827e2bca2c6c14f02821e3a1d3c5c10ba90d461d382ce86670b5416983e307d6147459485870cf21c7a118c53f041e0ccc1188771041e0ccc39587f10ef20b6416882d700620ee4041825b190631fc04984a3027e051c0a685df178e))) (q (q (ReplayFast.packedGroup 6 0x86420785b707a21a5c5ef843d032a09fc52d812304b218ae3158c2a82471f44091463b800a07641ec8031011e18ec61585e70d2225f406b8063081e0f4c5ef8243099e09fc1ea848b10c90f5620183d492fb103c02b83d3099e0014018863b1856179c34885df01060ee42458243080226344bbc4f512ab2fc423c85248f03046c53b42d58916218a0ecc2d50486076420189ea83b3001416a81d913d2090c40886750062104c32f86630c9a1a4461783c108361e0424489c28f03128c2db840f00c609344f585db099e13641e883d5087a09fc3528bdf032a06f4225857b09c60c5c16d80b485ab001416a80310f0122ce0b8847083b300140ec873b811e1cea16ac00505aa18cc40842d583b20014121887d102209541268a1113e60b5460d481180621de216ac0310cbe198432685d9185e0f0420d84a305a91de63bc809283b304b40ec478f84ba26ba0ecc00503b21e2c33a86ed091625da3c5c48b13290766002803103b21e0661587798bc2197c53f41d9800a103c02b83d30b6e00c453f865f0bc2314c048813f0dda25f43e881110282275c0ec89548e9f128c2e3474d80722932319c25113710a7604384550c65001612180050c220a72136c03f04d91cb627a86b3880e0b5a334c1170c7f059c07246358af613ba14ec8d3000a0a741218611817a0856031821517bd09b61368c3e8c1f095c2cc8510853b001414e83d9048620dc207806307a61364060872c8c1705ac073429d80c6100414e4449822e05a417680e8853b001414e88d70772104c331865d0d22090c46c84f505ae112429a85410d65112645885db031e133c3c7429d853a001446b8063089118265668a708893100420986630d22090c224827f11b213d429384cf0bb51126209865f0c9a2b2420d865d0772182430584f505ae1d343a7840f17be1a941e981bd032a064c224460b8cbe1934564841b0c1219741dc88b3010e19a2304c18f02b62c0c05c45db881e0f4a224c4d9089615ec18b434d89ee18d214ec29d106d0b8e2b88448853b04b400240bb8aca03a203dc0c100ae047c5904005853a01ec05d881113ca00144c341e9872e268a097c17d1589001643c8a0503d221e43c080050bae176c3088779005a19341df841b0c1227c41ca803d02ea1e2c4ad8181028629bc5bf400590f228143c0877913e2095c01e802d085605d43c5895b072a060422a8143000a040407480e705c60364097860b0c7e0d340dbc59108e100160c0806f036e0014307860916fd29be0db80d91595264e08080e883d326d40168a59095a094c111865303d216a45d1474385da05cc01f80e901da0404011807304321d0a4a7c37f0b7106662158198832f010c0cb481191a602ee03d829d017610044088a83129e2a8c209494f90222a0c12188730916265c27a894f0906264a4a7c03f08260ee432f865d0d06193416b8ac9129e106c1fd816308b6028c53784749547197c3268a59135d0cd62c78334950727a4408c8110c76122c3d489749023204453fc40108252046397848b0c76197c53f8243005a19341e084a31592106c3418811131a2624474898294ff122c31d82430cbe1a0c2ad898d130613d412b850f0b2a263a31dc48b1315152e31d84150a9529be1268aa294ab075c25049ad88363062228c08708a123a612b8599117313d42874827892221ea408c03f04da05cc17680ed0046080a404c15d170120162618acc8177090c46b829d017609fc46c8801880613d460d86630d22149c3f8c4cf0e3f103c6064215881e1cb410a83d2817701ec06b8bde80f716dc05d89e501760a7438f880500f6200450384f50fe226d2403c4f5140d01ee208807a900b02ec469469f80721a7a38fc0bb0e3e23a2228c45117e120061208ad08f3b12b43ce47f1806612b412989b08fbf0b6c16f82008fb7150437c47b588262af4156407b806a015c0458aab00f5043601b810d01ba039a328c15f02750cae2a084f08177015c0458651017600d4555832a8ca3194446b47a994b200cc25682530c9e2f744d8479d89ea26c2328cb930dda0a743288a5911851e4607e819e8f1f2bec352466991b222b422a8bf083330bb460941978116058456280df01da065c0cc8668853b0a742dbc40f0b6d1d4612b8adc8e7f092450346518ca2122c45c46518ca20d4c24588bf049222d214ec08b053a1cfc3b28063007a2aaa39fc3d90ea2122c39f475180ae022c555803509161d42005c6090c2a002c5bf478b8856156c5b5478981ee038c2a74783877229523b9cbf10cb91d0e1368c3c83fb08bc0fe473182c6116c23a471f81761b2e02b862e853b1c7c398873b140a27943b88243081e018c1e984d9053a261c3c1840709ea0ee44ad82d7090e1a04501850f0b221d0a14ec9870ee602e414e83810d951dce26781990ee51e0e12b825313e226d43c0c55b0ef11dce20384f50ee626d412486810c7214942d78a088ee71dcc3bcc48714051dce2ad8a090a8216e41da839b0b5e1ca23b8c243140d1dbe06f815f17e51d0e215817508e11cee207806307a6136412180d70e591cc638f873085af021c16b4731881e01ec469471f8e3e1cc2399c4ad04a61432398c3d90e5f122c42d45638ac60fc2396c69717d62f7a38fc40f00f61bbe24588b68ddb018c0f743af86fa0eba03dc057017600d403d46cb82ba) (ReplayFast.packedGroup 6 0xba2146c12900ea08ec24f8507049a00c4601865f0cc2178432685d901220f041df8b67027e128c20d828c8a0f08ec12f80cd0062300c32f864d0f920f0224fc23b0252097c126869b13e111961d589770a7a300c2e4865f0cc61974330864d0d2229142ec83c105d2141c2b687d4802f008c00b80ec87bb175c2f682e8858719d44da428d82022ce2094c0750cea00c42e384a302520a3448b891d0c76246c24f853d16ca2aec2df82c30e490a36094807517fe106c2e384a3019a00c411d828d07ba2bec29e8b2887bb18ec11d849f1576123c2df85910b2a0f741d5826111661c5c29e894487bb072c49a428d924604a603a80310126178c2ec85c7094619d406682a7025226b4435804b156e1f1410c81cb8a7a2d92094c5c7094608ec541803100ea033433a80930252178c2ec85df148a0a9c0e5804b10422adc1ee828d103a101431d864701521ff44188c6c87bb00c403a80cd0cea04a40e589ad13e21654403828d84762c842e341cb806226b443c4129854e14f44d6881d157a27c203ac07504ba0f74094808112a904a603a825f049a0f7411d8081025227dc14682c50cca2034440412987ba01d404081cb04760934018808307721e341d582c504fe1f5c202880d18061f6432f817d0bc2193404883c1077e04fc25185070cf60f84226812908ca04dc42a47d7849a19923c6c78d0a7a08ec12f89f1101a300c44588870cbe13d42c986830a161f262518adc83971e3429e823b049a00c43e483ab02e22ae416281cb04fe05f43ec87d695170b6c16e83628fb310146018bad01591f5e13f8101140e102c54a88788f93097c4f8880d10e91e3611d825f132e27c44068ad081bb2afc2f0878c80eb03741ee8075034e00c40408aab012619d443887d90fae302a03ac0dd07ba0a9c01889ad00ea1f1404087c880eb00c41ee89ad01ba14f40408117161627c41d58169038a05f45978219151601d2597c2cd04fe2cbc55f8a47014d2cbe01889ad00e92c2e19c8595161616ac1d680ba96170ce42828b09876e1bea05dc11702d610ac05d86ec95eb165437e489381be2c2206ec23b03b60f74153803101ba14f44d68081103a2bd444982610d352bd60408031135a14f457a89f1157204044108878957b165455e4893806226b44f88595100e223c4ca889281bb037404081db07ba0a9c0188b0b135a2072585c0dd010208ec4cb83dd006226b44f88af58b2a00c44d68abd900e21e206ec3dd00622af411d89970a0a03741db83dd006226b44f885950df52af64d68a0881bb08ec57a8117008605ac21581d9038e132c06e81a483d700540f549b182d62bb239dc25f123d0f7639d897d12461cec01886f90a7a0f744d884ad0c76246a39dcb0b157a14f4491825f047600c4565892909461cea585c6f90a7a248c0188afb07ba2cbc58582610db12cbe2ca8ab2965300c44258afb17c22c862518b64961718ec49a4afb8c76252a572c9011276037c0ec43dd87ba151a570c54d158925564da825d10d220360188955101919960b482ed187a1fac3f78363004607541c0866495bb2a0c43a4ad184be265c43a480d880a097c12e824d0062219413f82c9058a14f41d58c030b92197c331865d0cc219343488a450bb20f0417485070ada2032565ca83123d2af611d825f132e247a3e4c86b0f3a224a3e2c031157e19d43e287c90f1e274a555c67513a92a8e40386d90b2a09844f84821957e2b845b34807957e179c1a988070a1d207644a881d104228dc546c78f157d2a0e1308c3a94f316540a38aa8932f0eac4cb478f8816012c2ef85e3148a176405480ab0f1e01ba314c0310c5129de025807104320b1c13f8409015529be12e8868949b09fc16349eb8cea21a24f4cbe508251a6e0218c3d02d20bb408b869a938705f40e549af806226b6202849e932f0984167499582a22fda4bec25d122925de126803110ca09fc163895584322ea2432c04b17b1215e0be827f014d1f460be81c88f1f03cc1b98695850a1a523c6c04b0bae17b455b86470432316208ec11d0862112a214c42914f11e2e03183d08adb15b42b785248edf0bb43b7477189ea2a3239fc031078230bc25189ac8e770f04396c403180118ee201849e80f7001c5a940758cea21aa02bc99f095a25e2002c07513ca018c002803100f630ac2f386910e5a13d42ed84cf00ae09fc39f4057881e018c1e8843d0bb61364002803100f630ac2f383530e5a13d412c82350946092429185df00ae16dc03a83b90d4a06540c7863b0d661cea39fc4070a4d1cee291878d062e07f42bd832a8e5b01d43b84057800a015c39d46ed885611c2305c11702d611c40e4867901d10cb62bd832c83b3045c215860a80af001403a807b023600c461585e700ae090c34f81d88c77274c396895283b326d41a9873e80f7281403ac1d907b201ec03a8872824713d404180930bce177c348895480eb015c03a800500f6090c1dc878b0246179c34885df0802103c02b83d3099e020c2458977132d048e01880930dda1e3a03dc00503b20f6401880830c7601ec031840f07a6133c0918c2b0bce177c34882430802215c2448637081e018c1e984cf07a210e41dc87d090af09fc1ea887e8fa31a940be818f0fa211e45f8889a8fa312041ef84550a4a215a091c07b07b221f203dc03100ae01ec060811f00fe)) (q (ReplayFast.packedGroup 6 0xb0e43687cd07b90afe0258c1100e2049c1d3428f8a7e1522037c5a70a2501ae035806f00ba07ba0d5c383034506861e081ab077d01be03580c300de2e4c035406f8cea01bc0d0828f0062024c2f3835313a627c419689d4851f06840358031057e19d431d84951726277a0d7c28f035d0afe15f81a18ac201be03580c3058601ac11c81a100dd0b362ba857109dd0b0e33a89b50cea0b0c24a89bc8587068415fc061006219d448289ad12f10ad616d82df03f5068603581a10187030c365429d847e0f02144c641125108fe32781cb8cc2300a0d0c1a100d608e41268c3d003a07ba0d7c293062d06a601880910bc2197c60141a184ba01840d08975136a12444db41a180d609740bb81a1035205045b989508353097401880910bc2197c0d481af180631720d7cb93123506a601880910bc2197c60d8c5c8343018412e89748307012c20581830d2a02aa098c03115060bb461e84a300460f045f98653020216a45b34103971205fc1ed8131014e08241b8860281bb024c2ef8a45080a20840d78a8080d701ac06e848d1411037603580dc80df1d3c541406b891601ac030885a80d7122c035806f006218ec03081a080df122c035806f04be018408181a184862632081c23b00c200c460d865f0c9a0f042518a83130501be0358243054e01ac05281cb00de19d44dd406f8062020c1dc84651836124432f86630cba19842f0864d0d22176456c83c1077e0504254841500de013c0d481a1083d01be038806f0206107c33381a101b606a410385c0839719d403089748353100c27a867d0c4a30dc1ea852506ea0a22035c1a910f206a40478061019e01ac491823f039600c40258abf0bc6176403882190b8e128c33a829d05690ae63f68a8c856b0a9c551881c853b14f426b82c9059a14bc274826106fe0ca41d941cb8062012c55f85e30bb201c410c85c709460a9c0e587c4847f19d4126825f13e2317411d82c90a7a00c43f487ed140e102c1ee8a830c9a2d3a0d4c03103520a744d68675006221a411d8c030cbe19341e084a3047d0a7642281a9806208ac4d6822b080a19d403080311806172432e8661035229142ec879905d10a6660181a9880a197c32e86610bc229142ec8ad9150206a45b3422b891224aa06ec061130d01ae035887900d6023c03080cf054e00c44918675058608ec11585c70db2128c15c82b504c22d9406e86f313e220742058399134108ae126823b04fe00c42048647152a17b408085e10c9a02441e083bf027e06ae251841b167101ae13f808f00c2033c018806b0cea08ac14c823b0d9a26b413f82a704be06ac37c429990b206143ec422b8912212a0d5c2bf18062f643ec86f30cbe014c1b6831b0bc208ac048861f0356190c1ce406b811e0184067806b0db20ae437c406b8df201ac11d825f04fe219429e8299053a197c60d849512950a76018864d0782128c565429990ca0184483406b84fe01aa11fc25f15b901ae432897c80c30204030829d11020f64504406180d60d9c208853d00c2031414a8299053a08fc2818a410a5e15d43558811103d10860a8814712d10d9e1b3829d14290186062829900c20a54126825f05960eac1d687e50fc208c21c6c15511250cb62ca88b8853b01ac14e832d053a0e34040806b07b2090c43f429d80d60ee424484f5018a1a5c5ef80630bb6063c13f84cf05390bde0aa80df05ed0e36035836709120cb21b3c06b018a0ee427a840f0d2e2f7c03183d3031e09fc2678367053b0a744ad436787aa1a443318c1a865b0cb4503432f87562ab211fc0c5052a0a645fe823f0a650cb63f787eb0d5508fe2cd86aa842f13d45aa41598812184a035c06b0476056429e832f0fde1fac03ac4d70c82103458d8b6509de10ec261857b159a0e32035c3bb0062141403a821702b20cbc040823f065a0d9c2f386190bc617643278b9d0a7a190400d80110092108410c8879083601ac0364421963615dc206864109ae2d94277857b0af213342a98501071b29c45bb4367842e3022196c32f136908fe29e84a3095a1f2c3e384d7081a2c6c5b28bf509ce10ec51e85790c1105661978a0702b20cbc196415989ea085c5d384f5065e08fc10b83b909460d9c0258abf0bce0d4c50488b90b2a164c4f88a0304c205621b3c4f5065e08fc10b803112820d9c4f88a79132a010c5724367847e08ec541432f80ea0f6404082e78912220211fc23f05ce281a196c08110f10b9e10b823f09ea26d425686290a1908fe03a83d9047e020443f423f842e00c411f808100ea0f64434423f895a1dc210bc25f0c4e27c4313807507b2097c040887482b31fac50387ef141208ec1d5817106ce2bf42d7895b0be2116c620827f02b2085c19781910719085e11f821702160c5c173832c82b3116c0b88c410046075c0ea815908420c5c1738620847f004411f8b76884316842d28ae70aaa108421d8b030832006c1e8462782d20934392823b05da189c61e472580ea0204537825d07b226d234dc78f0121199611c8ad5019a2be22b9c3810549142e27a850a8a0f012c5b38ab7020208640e288570589127e0258bb6825315cc29740758cea01d4094891488cb020c146c773183504a6094824d04761a6c03a873b025101d609480750cea0334018828d13d60b0c2028465080a097c3e187bf180619743308a450bb2) (q (ReplayFast.packedGroup 6 0x91c08c89f1080a04bc29f8983006e00c40668113059201dc13f8049015617b42f0864d01220efc09f841b15d904be035808113310466123824d00d604bc08c853f1722261a08cc037133e205c40d8169019a044c1d582c500ee071400d805b00b20e1c08c8316825f091c126812f0a7e2e440d086a909460a3c0d441a1848e0934097853f172204fc0d081a99312123c4c741a18a7e1172097c1a9049a091c09f812f00d6262a097c0cd02260eac0e282c502fa09fc3ec40b7825e02dc48f4131897e2b540f7412f814e00dc126806b048e04bc484877d12661dec06681130a7e01dc57782ce825f01ac1268247124e14fc5c8890681eb0dec1d940a7814e03d4084cbcb13e103d6126806b01ea08ec54184a3097e0424354813f0262224424a8898821300c411d8a8309460f0432786610ca617a425f804305da07ec010801d0046023c0d380cf00d621243bf893d177a2b640978943027e050408482cf0592039448183a10f12084207ac08f034e033c03580b701ea281443c853f049a00c41dc81a10d52024433b81ed0946178c20d82190a3217641678b6706ba0d6c4c941a1827e053c501853f049a068207ac24d035a03d40d986a909460a3c41341b3849a04fc0a7887b0a7e06862d383f90bf22a4a07ac24d00aa14fc2028031092203d41e081a1094602440f6828f0bc2078416141ad80d621f40188298834306b40d9849e816f09340358927016e1aa419484a3051d02de29f824d0282053c49287750eee23ec14785a707f20d1c25e8b5b18e9029e05389f1049a01ac018808f016e076c11d81a11212033c4cc885d0f3e1e84202853f07ba0b2407a85e104fe0efc0488c05083604fc0808b3a834308ec4f881df03ca0684021824d097e19ec4f881d91792221a0d0c23b008609344f881e5097e07fc0ea853f015e101415a80310386068409f80910bbe178c52285d90c8e0d9c13f81c1058d0686126805503b627c4018829d0341070e08581c3074a0b3a14ec4050c9a1f8c1ee41c38202070c5268c0483cb01ac4f941df847601ac49981df090624c20efc043049a054e25f867b03b103d63258653148a16a41b340b7814e27c448f815310ea00c414e824d00aa101401880b7027e02440f685e103c21f0c1ee40b78a7e09342518bc700aa10140188083016e07940ef81e103da304407a814902fa2bcc4ac41e5880a00c43e189c507ba1784326809108ce0efa05bc4a3049a0154202803107f22cc405b8c1b1752197433081e1148a17643e182e882a701ac01889c711120a7420280310106077c0f081ed090603d2053c0a705da076c126806b006208ec05a84a3097e0f0432586530c9e29142d4866102a6079416587ad10c6267c3d5840505d10b2e1768043047607ec0ea8169132e0cbc1d583630a7a15ca0f2c23b00d6243c49e812f132d054e176823b008607ec011808f019e05a430e413b8b4e0fe428f40a7814e054c09d81e5059600c41e086530b52192c522824d0d5204fc4c3853f0062101422e854306cf2fe45d086468597054c126853f07560b2c13f803102d20f0432985a90c9629142838879080a270c05641e580620f04327866100d60794601899e83cb00c41e086530b52192c522824d00d605a41d58507047e224209dc3a7120e093409d832882a700c41e086530b52192c522824d011e033c0b483ab02a6079429f836706da29dc43c436d8ca616a4126803106da09fc163821917f20e721b6c4050c962914056817d152d0d9e29f82d182d211720f2c06b047e28120a9c24d074e248c04780cf063604ee3bb853f02d20eac545828f068e169c1fc84bd07da0b42097c53d18362522053c24d094604bc261813b02a614fc14780a703c207b40f2886710c2123c42f41e582d21ae2053c4cd02d20eac053415380d600c420a8405012217841b38464827704bc26184a3049a04fc0a9853f0a322f1c147837503ca077c0f0836d01be04ec1aa86e486eb0dd4266c97912fe123c4bd437f82fa2eba1bac3ab059e0b2c10c837f04fe00c402580710baa29145a5415382a607840ef806b0062020c1ba8a0510fa118420280f48987128c12683a7051e0ca2232c7d30f9e0f74437441593a222440f081ec81eb0ee402580f500e2175c326800f082e0efa1edc53f0cfd0e9e0358926825f023c06783ab02d20934035812f07b60ca420a853f014e07840f683a6814f0dfc01880910bc617642ef8a4516ce029c08087d0882b00c404883670fa61f3c4378c0b13a10f6e251824d00d60a3c49389b906cf07840f6887c825f023c06783ab02d2128c126806b006204bc19483750a7e14645e3836703be07841b680df15e604ec0be81bd06aa03a420d83bf0c96194c52285a9014e0e9e43c839d890621ea1b6c36d00620ee4041804b00e2175c326800f077e105c2338a03080a03d21b3c03100d60dd4251853f049a14645e383ab02d20d9c06f8af3027605f40de835501d2106c1df864b0ca629142d480a706ff21ac241886c814f012c053807104fe086416343759416120c50242bf948a191a097c4a3049a01ac01883b901060a3c493815303be0784502887d080a04ba0a9c06b13a212244ee40f5809601c42eb800f18220afc07a815301b618321b6c84f029221ea1b3c9b702922542194c92306372494247892a825f0afc608812f12bd) (ReplayFast.packedGroup 6 0x256a006c3b9001a2dfc4b3419789ea00a42158091032e13d42ef8407091a078a0cbc5b702c21a2c23882dd0b22065c62e8aa883c728944b783b905ad078608c846c83bf121c51940b995d20c5c14880b883bb114432e41d18086098411d82ed01da008c61e41cb95ce2f3a0e2c45718f1070e2c9850a836700ec2da41ad828e00bc60a41a193660974468418384d20d420bdc72d14b104c6019879c825f1d7c3ad8316825715dc22340dd80621784326809107820efc09f80dc824f05040a78968824b08cc2b28518823316846284103820627c2070c42501c2039a084c1690b4e1bb207ac3c1077e0376251841b0a25015e2f0865f183501560a486708043015c02a802101e9015e02a80dd0042023c02b80cf135e21e44d7853f02660a9c36c826504d200c455f85e30c9e0f0425185d917f208645b284f10abe1b940f182b913a5015e02a80dd0042042443c81330062208455f85df0bc629142ec8bf9034e1fb4204831f0096191c054820900ad042606e8021135d040e24489f681bb015401080dd01eb00c40498bff0bc6106c32783c1094603d4123853f006e046c53684f100360074075855f04ca316a07acbff083600c404985e30c9e0f0425182470a7e09a428c8037023629b400d80eb06c2039a06ec02100aa037407a893b090a250207ac0dd063503c6244891281bb023c06e80cf0a7e00c404985e30c9e0f042518585120e03c40a686b702c20674360848b03022402078c9f10916242206ec0310126178c32783c109462ffc20d853f0b0a05ac08b8b3b01d203662af844a816f0fb423a40559932015203bc037019a26c202ac05500420e9c03b806b10f901de11d806b00620a9c4108abf0202178c327873f05da010c018882102022ffc20d83b901062afc2ef804b03b6178c2ec8bf90c9e0f0418f8559016e170406c80e7027e03c420b8607148a023c06e841f08c201dc30085f7020e04940d3817a80ef0ee40418031157e177c02585e30bb22fe432783c110420c7c5ff8559016e170416c8659095e151403b8a0481bb03c416c831f0cce19ac33680db0cb2181425781070a8a060c08140b7840e12641144077957e00c406e8c0a80af03cc1b98a7480ab0e9c010806b00aa015c16a889080af01ac0188abf0096177c2f18a450c9e0f045ba87ab00ae1eb4605405580d601544d7889080ab069c03580310772020c4108abf0096177c2f18bff148a181c2ec864f17f20f0410c831f094601545d880f500ee02dc104810913a2206451781dd083a170407881070bfa173c06d837106e62c32084c1a71816208c247882c80ef178c32783c10ab20c7c20d85df0202069c1dc846102d603a403b89d103ba170420b80f1083e18c408340778bbe291403b40f597fe00c455f85e30c9e0f042ac88210bb22fe418f85df148a012c03583b9010614f44d68a3513a22064205821d03ba129c32380a90b820a1c079841705fa17d42e98657025613e4309405580622afc4108bff0836177c5228101009601ac09f80e900aa03d41d58a05080a1f4405440f58062178c32783c1094617645fc821918c502de323840508162d9451a4077880a11dc05486790fa101560188821157e178c2ec8bf9063e193c1e085df148a2ffc025806b0772020c29e89ad146a274440c8815081608740ee86470152170414380f3082e049c2e84021816e01dc1268021048e04c412d824d006201540a686a90122128c2f0865f090e03d41fc8b311376306c31e40f58916273a02ac25b010225d2010c1090476093405b84bf046e01dc29f8339011e00840d380f48043093403b80b70212068411d825b004214fc0358031011e0a9c04885df0bc629142ec8055019e261c08c885a80ab010c12684bf03fe074402a81ad10f204bc1ce41ad806202442f185d90bbe1aa41dc86770ab2020c02581ed16ce170418f80f1020e180432c84af0a8a1a6c6058b65140d068611d84bf046e14fc19c808f027e051c0a881a101eb033c5d980f50591068602184bf03fe075433d8bc7025e25740a9c54d15e504be0218152823310141b3410980ee096c12680b70042015401881090122178431e88690f7210141ee41098a7e096c19c824d028e05444a889b70d162b141fc8383177d008629f808f0212069c0678915008608ec25f82b517660b241ed80af03fe0dec01081d512460a9459f84911249042629f8915008608ec25f82b507b62f1c05781ff0cf608dc01081d51246241c422810915b2178432f831b167e306c4944109867204fc0a3815111f62b8449240b780ee01ac05b810909162812084c06b049a096c084806b13720464332898a823301ac01884a30782020432781cb133d0426040890e816f02dc1d3806b00621aa404885df0bc629142ec8a0510fa1fdc3fd8405185902de03b806b028e0544493806b10fa01ac047804b140a282c6078405158a0dfc60140a782aa039203bc0a7016e01dc0848247006e09341dc81190a7e04bc09f86770d52106c251851906c2046c0d680ea825f091c01b83b9091604bc0d086770836046c07381ad803629b20d0c14f140504be29f824d051e169c1fc8347096612f411685f905f20fbc23a84250fde0bea08cc06b0062046409f815f02ee02442ef812f0ce225aa08cc06b140a01ac08c812f8922282a08cc24716e101de05b80a7049a))))) (q (q (q (ReplayFast.packedGroup 6 0x11a42ce839e86430d6419044b387960c4428e44b182f230ca253c4050806229a235ca45040d0ad615a846a893f13d4205865a856b1fac3ee81fb00c20ad43ad449d948e081a24cc1c10e4d125e0a0817f0d6911fe34380110c81084e141840b042511de1ec8ba8815b100c3408639148a0a0c1cd8a53015a11fc05c42e1892e19f432a84b082a30b6c170815088e313d43ff446b80661faa0b6c16d1629119601f87de88c31fac244880287870f64408435b8dd20cec37841b78bce0f0c1a9841b036e1442150c64100220d6a104c3d9005a012c202841317b22f6c5d4865d04120c7c52282a10152186c22fc37301e6173a22ec3d917b50f0e0188a8707851146245895a889709644f3444791de238c25688c8883f233c12988c2882f00d404d441593ce094c4db43ff81ae030c06942dd85ba23bc12988c885d30ba446743f1806a319a1f7c3d90a8d02de1f380b686c7122c4c742f9897e13c20f6c25f13f9075e0eb84b716910246016840903da02442f185d90bbe2914611407f80fe0be4575836287d7047c02e807887bf00c45ae8b7487bb29c452443db830a0bf21e5c5890b650ece1f38bc2861f00ac036417382e60eca0d5c30f0602092a071cac50d16058407181aa8793050433885df183d0efe1be83b0823b12b408e435b87ce0d6a1d9c3fd04e62e1a14cc2990757052461242a184120aa415043a785b60c8c18b43a594ca2d8c0b780d4874300ec162c05d00f9083e12882c483d7083c0f5429d8856182a07fc5b70539029e05380fe8737102c34c438381be2e3a1bfc16b0dd90b4e13282d286f700cc40b43758bda17846294371831e031434b436d808a045c21784ca86cf128c10c8b6486c701fc17c8b5703e603921b0c0c7023e1712038c02b044601c2093c4b3024d0d761118bfa86b7140c1e4435182ce2c8a1a3c02d0bb2193c5958bf8868b19040088b78865f29c414d432d89ae2c14194c52d14e2162a192c39b13ed0c3627a8bee86170fac28b4309871e2a920d7c64109ae2a7c03282bd0c6a06ba17ec40b172d038e03280e307a203f42a742f9802a2c72174c2590c650b7e2278409010a1e0a16ec25104b2275a0e6c37b070e0732109c21301550b661d481ce85ab116c0b0846e859f16ac0b581ef0cf21bb2165c00501a10b2613984ba858f00a404b42c584b62782101c04305da080a161c4fd09410ae652e838701650a960b380d4853b103c2e1429982920242134c14704aa025a107c0cb14f507ae0b1845b07f62b04065847318f607aa103c04b18d107be0b5811700ad029e01b82db05c2044c0534033853a00cc3f341e3880a191a0a8c03714ad015e21580e880671fe401981e304d2083c16d853f040e00840f782990062054402b87fe82a307ec0a8809085331544184829883df00c42a883090f8207bc04985e10cbe306c405829989f6104414a8c8084d307ec0b4826883c70f64152874482a3051c0a8878503c61fca134c2dd05b60eac1348362841f1d6c0fd816716c1081e132823b097e02d2100c5a71165079616d82e1007a18fa097c4d709dd00ce0f287f903f60b6c10084a3040e04bc3a08033056a1cd415c81170bc6193c1e1841b01d205ac2418748825f081c1ec802d056a04ba103c4bf0403081c021820104321d141ec802d1752083c3ba4207840e1d041ec82b50eaa0a64408420780660ad4103812f825e0a643bc42b98532024a15ac1fb05b60b8401e866884030b7c16d804304010a8e1fe80bd14d10a460b68c32846f0f6460d8bad1625083e045823683cb00dc0f241e382b6078a0f2c1fb03ca16d43ba41e58ff20ad416181fb02260b8416d80e502d2055409f81e50f7a1d843c38033041d079614881e50ea90a46052829103cb0a645c980a506160c24151827505721ac40f2429186160c243b1824f03ca2e4c14882a304ea1ac215cc0a505710b0e16f82db097e2e5215ccb9305210ad60fd80c707fa29a2152c08103f5030e0618004853b01145bc87f885331f7412887b685231ffc1418774851f0f643d4423785be0b84626422d8e06026435e42298dc61bac19f86f684230f7c235420f984a0242097c30905fe0c34185812e826b0c2418682dd05c2068c09a420787b21d120ffc3d9004107ee245879683df096c3f041e585be0b8458c41e388b6083a0e1c0e7064a03b20cbc3f916b2168c28c4127897a0bea08ec25d17a604465218234801b122c00640b9800600245f8406b87b201aa006c0c3001a20e405c80c3023902e606184f5111a044405c888e82230ee404185350bbe044205cc063081e030c1e984d50f1602e40bb87470b6e10ec215811908e102e64f880c3017204762438a9d111d02e6061825f029a223401880970bce0d4c0f18894801b234c014800d153a02e409380910bce0d4c21780450796128c54e84f5098a077c0e1850d04ba273a05cc40f00c60f4c21780450796127404580df17160092006c029010613d4282819707fe02e40938091001a177a05cc19701722ef450140b9832e13d404185df03ca179c1a980630bb613642db840f0f1610f405c857b0876135406f808b023a155422f83f10b1e19444f881e303bd0036303800d03de14d44b441ef8c0e003435941e5901e204c1dc853483c7097c1964197885600a427a8197027e05340a0847113e216445598c5d068a) (ReplayFast.packedGroup 6 0xbcc2dd872884530e5c1144019803214e420684fb09ae0f7200cc53909f6006425f82d3081a135c12182c9045e2d92152c05d0c450a6e0ef848905350606137890b030223fa0efc12503be268a14dc48d090a267213ac4850912286a07ac6f501ea1bf2114c7230e420cfc393420d838e0efc0e740e9886203a2046c043011a037c587838c83ff15dc1a441af891227b20c1c22906b60cf41a086e0829727c4210814b11cd04de1998136824b122c2a840ab982e254204fc03d07fa319c152809e803314e400c840d09f602241fe832c803300644da82430a72103427d84d714e22a240c180ab00321d941b340ab848602ac0928539081a13ec26b8a711512060e033829a824b118429c840d09f6135c5388bfd0c822fd45bb8a3d035e060a055c01913e214e420684fb09ae29c45fe8a8904fe2e4c12180ab01a200bc2ef8a45041a07fc10c82230e8e04920ffc25b03fd08364418b4b125907fe13a82c9041a1b22055c01913e2096c29c840d09f6135c538843717fa2a245c984610d3a02ac092c64109de15ec5bb40ab848a0af415982bb024a1b4c36a833b0dad00ae0318bdf1686035a00cc02b081a13ec29c84d70c8210dc5388019186900ae5c9802b10d200ac241824312322a241a2827f1396078c1ec8a450cba300a015cb930056120c0ff874b081a141401984fb151214e426b827f14e21004033824307a62fd418b8847009215ec055812f0bda09142f08c53110907fe01584830a0a00cc0ff834706ce2a241a2827f14320dd40f14367881a0f1429d8366868f2a2413f834683ff120c285802b09060f640ff8243125e2cb45a2450b84860d1449b41ff8eda07fa1a3c1e3068e142a1b3c537151100ae5c98483107600ac12188a500962a2429c834504fe238c60383d90bda17bc32685d907820d9c5fc458b8a6e2a7a298c64100ca14c229bc4d70c820a4c5fa853196ee28f42bd812e833f012c1d840b3833e02ca274c05d0c5d136e56d83d6841f083c4e08255138911661288c530c2e177c0038a4512c629f449544358b4e136a1e6c27f0a6d080e08b82028297052c457426f830a13a2101c26f04c2008c101432f96c60a9453242c9865e14c20f4c9f1059207a44c8401f82d6045c02383f3086a038400f812b160611641e64379822e1dba130c2ed02d22fca00bc261002d01de215807686d709544fa436987f2321200bcc3d02ee0bb400b43378b4e05dc13782ed06d20dac1bc83368b1316c429b42d587f210ac16a85648b0b031416745759926042409685648ae7123c49c457182fa0a722b5c48f142515862b0894281f7122450040bd817a03ec52f42338912283a0decac501be116c0ba8a6107f600f40de80e508e608cc5b4435f8f7607bc1bf835f0ac915a60f7835f06fd159614e80bb952202ea2b1c15d16c515860028a26810f021c47d455f849a1eea1ccc51f14c10c961118c4a85930c944f6839913c103d62de86fe804f169c13982c902f2009c07a455d8236037c0af8aae848f0324123455382f628321a6c01517490c961ca8324847b0d34043823c8aa3120c4d4454d84de30a20eec1dd1835152612984448a8f0fdc59343dd87ba10da094c5750251150e2568a8e8977099c25d451d84d61eea289c39705610876025840500560872191c187081205245b741f1827630220b6c1750f76022422d80f681f702f40b640f781be00f440481370706068c18280f701f615ac0f880e484672ee41aa858c82c3058422d80df16d20fec23941f7864607dc119445d8a3a321a222c4f5015a14321d8c14f0a250d0e2bb8444836b0d0c0da4313805a1172183c30706260ec2296cb9d0d0a1cca095c57102550c864f28283124501be139806e85b3103416c42cd898a2b7a0ddc1bb0641019e2068066835f14f40d74075859a01d228fc00501a913a60c3894c852f0a5c27441a1834227f20f6c8d103da27ba28ec30314c5144e0c28b6e80f3047c03c450b948e2afa283c05d07a110660088015087610641f483d0888b15c4222421393ee09544f6400184b2084c14180010c550c9e2c0855c85770aec193407f806e01fa1d7c485090625ba0cdc19b075d00be017825b012510de27d85390a59107e2128437159d0ba620f82e911ad107e174841e85c715dc17144f9806230aa22cc4590b0611d226ec45908e9136e21388b285b3136c55a4193962e064c6384009948a13d4309800914a508c6118810b05b110ce5738562878b15dc2ba83ce838b07142b4401d87e6115c22c8aff078a10cc1f483ed15ce135400e84a085870fe42d38b370d4e11cc26a83e90586007600e83d2899b136c52a4305860a0c040d14291817a0a42037c17900dd028e1fd80a289970df40d14247848e311a1a8c0cb06a1130e12c82350d021a2452285e914a6000461544bd82c2116c5628383034512de1118c48861f310c187446985422a7a0c7c18f02aa2c445c28c64873f10141ec8c00864f0c9c106824a827709644c5813b04a212fc4ba413b84aa093409d89890906261a09dc98302ee04ec3cd879700de0fb45b68b5a868f0f6402583470bde301a15cc409050616bc295419f8572067a145c02d160e2fe2033c06709ba0f4a112c2710f7507d60fa84e6843b2ea45ec841317b60874112865d148a02a41b980f305150d6612e8abe82b302140ac41b5836a)) (q (ReplayFast.packedGroup 6 0x10040c3847b12ae1e0c5c989728347094c12c88cc802b001428f8014813b068c5624015813a00fc00a41a3870632443b7401587f602740b1801501422ee42a7830503460c541258277069e318415541a38346132c0d58387055504365798383021a068a09cc4f315f900260048139140a0026004804780262802004ca09008e00240c1c48b131100260238183000a28240048361128e21ec01683d9046e2ea450682190fe601d20c1ca09008e060c4db828f112d060e0238005141200241f581830367122c4bd4183895a2e4c0f04039877208a41ed4009830600240098039000a06cc10b8235088e229416e8445172623c211ac4830011085e0c18217007106ce01c8005030600242418217172628ec08e81b2842f017416283ff0e99034e06984e88307002401c818303f7120c46a4183880209641f7839c807300240098483145100260c1805d002600e44fc80051726002446388a311ce0b7c4754009800a0c1c60485e70bbe178c1a9864f03f600241ff862e83f7273c1248a3080130ee422782170812002402a89d312da31f45ce403983060174009803904821d344fc82a507fd060e00981fb01a2234c4fc8083030630ac2ef8a03061621e42278a4507722504204864702b209fc2798a9f146d07ee0098005144900ee204819e80272c940fd8ae300762824009848b1355007626b8272802700ec47a81fb00760dec10283f30d0e109c5618a6b002610641a184a315fe0074236889913ba160c111840f08b108be322836e833f00a40cf41fb941200ec09cc483147100ee09c854700750786241848b12f6269c2a4890c83bf088c6184139807601043438138836b09bc0ce86c6827306d409c803b14120f1c51f84c109460fdc04482fb0906249420a8445141906d601d8139017a077a09ccac70075011e2418a088077011c01d86871412049450480470272236a0d9c91905a2276209cc1b315c6120c5c98a3b05a2251a023ca09008e04e40cac48b118104e6504804701ae096436d81fb09160a6c3d983f30d0e08142138ac3003a12d420c81e104f9011e46d80471412220412c81150bce0d4c09c83f30d0e109c56180110686128c32082350a2220bc2c8801d08d904e60148483022a177c31b85e70c5a0d4c4ed882b1052088c52d8c4f04fe04e44a382d108d228ea09cc401090620a412c871f0486103c0318c1d00561a9426784d9147606e421c897102fa065409c830d046a048c22a8481063212ac0da86ae808f28240238687045d0c460b48ab08017050c005430b89ea1ab429a407b820201ea10bc083122e24fc6298407042d0c1e1298259118d0a2e26b812f09ce0864251828a8593103426b80671636139c1648301887e0eca17fc25907dd0bee21182cd09ae103458d8067078a10fc097824b05fe2e64150832883eb135c0fa812e85a3000410c828304b2130c25184eb099e0f5434686930bc217cc35042bb84a612b422242b981ae0852105c25909ea0a0c20584c30002294c1cd82fd18aa149c1058c3900a20ddc2fd427380ce0b22130c2790db5095617e82298be60aea110c11304c1086e016872a83f3123402f8489130d07ce1fc803118121484126813f0a3217e43474179896205e413983f101a9070600c88d8815f13ac27884d50af20bec2aa859f0615017e02f81f30c9202ba02fc489015e088418383b903e60cd402f8489080e16bc01882b900320fe44f8825504360e5c041895b08aa051c04b85df0c2613cc0e085b9070a253c1888301045207e428b41c193e2256c0a381c0857304240f941c18e121ca40e086fe829305244b3405f867602bc0f9805f0b09088615188d2843712cc38c419383261a5a057c48905a202bc19a833d0b5e0c8400c817313e20e5c10d838908ba1ca210dc71d129e1c6a057c4891246122419a833d060e02bc46981898506101c2d7813304a2314c63985e70bbe088410d862d0d22291415782b90a520bf41c9856f093613440c485fa815f26d43f580ae867b0b4419dc48913c90cd62448019140d0b0e0b882c28667127455f42d183e60b4423080af05a90c1e24489f885f3120c47840af815e059c5b142eb8906251a057c0af058b044c106c03901eb090416240af815e034407a82f90b4e05ac0f7811705d6083217cc0af00320a7c06881f30675099621d83ce815f099425f823b015e0b4c0cb8265097e0fe45e3816b084a11ba169c1f3141208be2418a0e83e712242428a02830700a4018888c81eb0b4c07a89ed0a9a27dc25f822f07f2145c27e84ff07da30a400c829f04e20c2c17c80d1060e0aac0f9818319120cd207ac019097e08bc1fc8517079613f427f83ed18520b4c138830b0a9a0be407a8307860e10a423640f581a203d2117c22f18520064169829f04e212fc18582f901a20ccc19dc9ed14120cec36f828312550cce068894f0dfa16ec37f422f803212fc1698c2904e20a7c185854d05f20344199854d05a630a4117827503e60aaa199c9f713da0aac0f983328677120c51d42ab8d9e1bd415586de85f300e4120844305f10cce19986fc86170f8c185422f845e09d2199c6f506821b9a194c3e9065106d62df81b4865b122c1a5428b87b20a2a091c40102450af61fc8b3c8013021400441b58afa06d215dc085093d069607c81a485670bcc1c0852e845f040c1cb82290e4e) (q (ReplayFast.packedGroup 6 0x2140258013062608245408c07051a0c7c287837301e60a142bf854a816f011c05b806b07b20be41dc817b001a232445a81dd06e222aa05bc04700d6129c1ec80b70ed21dac453821d119502de01683d9077205ec27a8c1b1192227c3a98757151e27a432f808504121a0c1f084630a1d011e02389e3153a02da061c40d0c822c6c15084d7098a134c1988065087e110421684ed03fa07342c440b78906279c023c0b7008e21da05bc04709062a7443d407d89ae14f41fd840d0112298401e81750f7612ec16082b7153e04a429783ed0a06107c05b8327052d011e03e8483008d030629f81f8808f2c944fd804701270fec5d5407d8182090c06180c10906118403e80e5019e14f4033809281cb00640728a2701d3190400d801103b1039620680190a7a135c13283c50a6229c42798acd0af204bc273823b094606845d3407d80fa0302061c0c100fa122447240c18906118406180f513fe103c03189fb0b6e022c07280af8a7e307421d843d024e0304057824501d1039646889fb01ca27f4006898481cb27fc08280c517be09fc07f830300c602c420785b701ca05c411840e583da2afc07289fc81eb030c0238483018627fc07a81058a7e07e450040f5924227ec46880f5091228aa07ac40301ea045c1bf8591005213d455981ed033226ca07ac04b03b60a740be80a90bda17840d08abe81d30b0458040e58bce1a443f883d48187120c06140c782222afa061ca9d046502ee21386871586106405d40c18cfe0f140cb40bb8972131c21383f506862f545c640a78912049204cc489118101fe0aa8117038d01f6230840d078a14f426b82a114e214c203cc90f0032244203ac40f00c610f40594067881a0f1429e84d7081a1904298801b05260acc538852f07da04f202fc01913f9017611d853d00e90166389870501321b72029c5990bce17941a9866f04221d42000c00116fa0162000c12d000100de0d78a1680030004029805908c2047c01b82e30585014e0008059006e047c10682d4806f09d44f64001858a000407d89f9000300dc02980010bba234c2ee80518912236a000c00100a212244de4051800208ac0008059172600dc128805d18a6179c3168283055e0e3c2ef8a4505fa05f409983f900a205c42d3820108e607241f484410a0d01461288c530bce18b414182af080a1a442ef83b902060e5c08f805080bb122450a40018002014e060800500320852000cb93000228244da8a070312248a01bc3eb025a01744fd805d11a2014c02e8573172601740298037022603d42478a2d00fa273202ec05d00a6017c24488f280bf014c02f81bf00b2006424481b480031504000405f80ba235402e8059022600dc07a8053003200dc1078c090206179c31682a50432144c0da405d8906014a02dc48911ed01660008b930a81014e5018485141100d62f380bb0bbd000601a8b7d000100d6000805f00a50006000811f00ba0e84593842f07c62a6426f83d28003014c24489e5000200d403f80c710360dec03c805b00b204140d14035823e0004063803502ce026c0338079003603941ab81a280cf000406380530bba27c41db8af4800300044fc80c312450006502811f014e32540a5816901d2054408c88d30432029412c800100cd04660b48151023e325401b81d906fe10ac3c080e105c6008c08c83b309ca138c250406780ce025460481491445019e10c805d0bce177c31681ab05620ab42068a4f05b2019c1c7827f03fe10ec21e8555159a14cc17985b10b020e9c1b2414b814e00dc02980a5023e27c42ca814b01ea15920a5c05313e20e5c1db814b03261ae437e8169076d06fe08f869f003608820c9c4990e0d062e1418a0c80fb0a0c6298a5b0bbe0864522807d0092294a082c3a907460c5a074c2ef01d1014e1f5811f0012017434f85750325014652280830506294c17e8c2118aa014c028817d031611ec23e81050c2614ac3c984f70bf613420c9c9ed0012236c02e811f0d3e00642828a09006606d42db8192836b32540538219036a06dc24189da836f31cc17541b5929628ec4ef89730756314a0c9c0c1032506ae49f896d00aa28c203fc0c702ce044c03f8416801300244f641a3822e05a40e7419587b22bda0c0c1b718110596208806309ae1a941eb852f07161e4208ecc6f022902ee3168691148a082a04ec16508b60272023c48b130900260048046812706740c086c6803b11540c38254802b30842ef8bd0801300245094013805a11da004c009000a24aa004c0bb0012024c5048005002a05bc009803f0146007444082371429007620681f5003a0c0458d40138012024c50480bb002a05bc0028013023a103400e82c90a02159c1d9411d823a21c411b89de823b0a3c15d889a802b001428f8015036902ee0048a09012617741b14093941202ec0498195080209641f7872e8127282400280bb11b6096401880930bce177c24580f10c5a1a4452287af0f62082c5c9832c817702ec5048401000a047442582ff1151047605d8005058a2474454811d1726252a05dca09080202ec46d825907de220205dc2c5017504160ad8be703920c241a640bb9412001400480bb0596068c13040bb9926068c05d833900d2047c2b882790db61c0438681bf0e2e0c740d3837f020a292c2e6822f0e3102ee13e88c5035602ec38641ab810a) (ReplayFast.packedGroup 6 0x1c15380050772212442084f518561acc2ef402b800e015c15382cb073a009e1ec82a70a461f6a003c2e707b2001c015804d004e193c3308a7e809b00ac028804d001a0a9c1ec80190802013c06a8a650826198c330862d0bb226ec02e835d00f1013e200802b000e05bc5b18051009a0034153802d07b2006404f824d0826013c4f440518056013400c82a30659013e20d865f0cc218542ec805113750136003806b001a00b41ec8403046e086c4f484a3083601c4026806f114101360388007001a0a9c02783a5009e01c40068237000e013448a824f123d01361ec8c1b0cc21764331862d0cbe1854016840313d2106c11b8915009a05bc028404f80e2003411b804e80e30034003802b044a157c1ec8c1b080600b44f4865f0cc2176430a841b054605d4028848b12e90146111807100f601ca027c06b1141001e027800700a20034126806b054e027c0e0405d8446093c009893480a301ac0068237049a0a9c04f88a0809f013c24182a30305013e241806b11a900ae0358050800f00ac04c804f00ba01ac00c800702e6026a003c06b001a05cc00c84a7000d0266015804f0132017203cc0190a0a24d403c81df1235026e24888be8133100404c83d9082619842ec800d054e0064197809b06ba26ea04dc01912510266035800d054e0f6400c83bb11be034436c88f703f2165c28a86fa809f00ac006823706350136483891f064a2452015c02b009a013a003c019005a069c19c83d90826086c32f86630cc2128c30a862d0bb2001c10188ca805700ac035800d0032013424188f11442269c200839507b20064209821b0cc6128c31682b1055e0864111827f13b21a945b18271016a06ec38a404d805601ac15181c080570034035840307b2306c32f86150cc618b433085d900560134027c173001a0a9c00c82b8809b0ce410d84a307b200b40d38291000e080c4614007844601c403982b1000e013418e810703ce0b942ff402b809e00ac2458982809f0f640068c1b0cc618b4035802b0132026c027848b0ac625d2027c3d9183619842ec86630c5a197c30a822318962a9c03880730562013c0268799063a041c1c88a7281370034015809b03060f64201802d13d2107460d821b0ab2197c1dc848b129a1e643ca823c81370f6460d86630c5a088c62581a881330a9c06b8bdf04fe0abc1ca88b680570f640068c1b0cc2176432f8615080600b44f4840f00d60a9c04c80af0136063c01540af854e0064308409b87b2306c32f8403043600b44f485590772235420e87590eba08f445640998836018c207822300e201cc3da8007020209fc0f381b901dd024e202809307dd01ae035800d01320f0c200809b091604ea04dc02d07b200644f4841b04020daa04cc06b001a0a9c01683d9183618ec32f824d01ba169c244821281270f642028c030026197415482be80fb120c4a2406b80d61414241807480d708cc1ec8c1b0cbe178456c8403005a119c4f4405b891220fa02bc00d0e5e015c035809300ae0034023883700c2016c43e406b801a0e7202dc3bb0182220202bc873001b00340d74021807a02240ae8a6701360f9407b400d801a008402b80bf14c1015e010800d08c2015c20780630b6e022c057405788c2011c00680210916015c02d84891355016e06280ff02d6048202bc06b07b2015c1b8809880af018c02b83b90806306c27a865d00b60b5c4a6405b818a2f7c13f880080af236414a8aa10a7a0592010c00d0042147402b8021001a011c1ec846100b602cc1268263034e05b403e8929016e249a02dc05b049a098c483892707b22b0400881eb051202de1dc84f5183604c432e86b311f1016e02d890680af008400680470166099c131809302ea05b4215826f0bd6040406c8056816700343dd802080b70fec0b78bd68043011c1ec802100b502c624580f080b7228402380b7008e02c402384610196016a058c0b1091223d2058c4f508060f6460d86630d2215b432e8a4502f6012c00983130b922f6454080f3063e0a1c1428a5080eb282c02ec01914190036006805d0162103c05f80b300ea2e7a058c461001a017407f83ad0606018c05880bf0b6e042c0b381ce80eb0574031807507a102ce05f80b300c600f454d8adb0e3d02ce044803d00c6103c34b80b301fa136c07c405d89060172065c4d7081a14f414583c504ca15e4304853080bb03d40068047124a118406581050366118402e4105880a00b41ec80190a860412065c01907b2032c5d5835102ce0f8c1f381130232209429e858a823329644db4113880a00b4326819480070f641dc81dd02f613d447c85350006044207ac48301e9044601e8b9a81eb2494023800d01ea060a082c48b134903d607a804b005a0f641dc8a0b07fa09ac5b0853f047e055c1e084a30a3613cc57e895c81eb032c01683d90a0a03d44db826304da08fc36c83c10a122c2207ac3d90aa5003602383d9001a07ec1218020801b0034023848314160eec072c53f03f2283a05bc53f077607e446d400d808e02dc006806b11b1003603583d9077213d40068c1b0cba120c45e83710d6622c205bc04700d62364023806b094e00b405b83d9077213d460d89e90cba106c07281dd05360ee4227815905ee2272072c4f507b2306c33186910ada1974522865f0d0600b454784a5095227a41dc8767114a)))) (q (q (ReplayFast.packedGroup 6 0xc501406b800627e2032c0031411018e001898680bb000c491405b8006281a02bc003111d013e0018894809b000c42f40478006220a020c003139100fe00189be8067000c4bc402b800626d2013c003139d009600188e08043000c46e401d847201da009c00311a5003e116870a8007122c001400d8b4e14fc0f9400380060bd2003c0011301000e00180810001000e0038a9d073a001c54e800d000607ea006cb25000d000e047800d0006011c08a85e70c5a096400382a70026034400e800f040a1314166833107c60f9c1e281d70042190426b8b1b00ca10fc2768461043207f421682ad0b620f32010c1150bbe291403e81e30906062a007c1150bc617642ef8a450bce18b4010864100221a1c18d80a7001e120c24489da804304542f185d90bbe29142f3862d06a60964013802107e62b0c21384a3096a13041a1850d0a2211c40e54021989e100403e8a81001e06c424189a6803b000c02382a70026001c00681150bce1a441a982590a0a148c20184f5018e0c342ab802b03b600941408021003900ae0018047001a096406384a3022a179c1a9830d0bbe2914589862d158600ac24189188057088c62785bf036d003e1118c4f071e003a009c00d0006011c1218505054e150400940278912277a012c259018e04542f38353061a155c348862d07aa0ab410f802185c230da00ec5250b760022007c40500960c3c54040098a820022006c00d006621f400780bb0739003e0018876801b001c592800d001e001c0018047054e034400e8205054e0ba413c847f0042249a00ec003008e0a9c00780d1001a001c012892700660b341f183c5003a030c14d401d854e0a7c00e806a804b00340018047054e003c06882e904f2249c01085230ad601d2010c2a7053e1b4400ec2831421003e003800f00821a1c003800f158e00340018047000e003c15380bd0535003e03186410e3e00340018047054e00740018047054e001c0078331081e018c5f684c5001a0caa007c71f001a000c02382a7001e0076270801389120022007c003008e003415382e904f226e411185410e2100365bd800781f6000e02b82a7000e004c006839900061904008801b03b2004a006c01d00060084012800f080a003432080490152061442d4025801e0294009800700ae0a9c16580228043015c00685ed0bc213e402d401d801a013a009c00d0739003e0038057054e0014006884480070034001887e801b001c00682a70042003c28f801314c2024c37740138536003e0068021000e000c007802502de10141ec84130cba291418981010026088c10c802d073e0f042518ac908360a9c002812b178a2f8c1d98457004e02ac232801c804f10141ec84130cba291460b8960804b003c0068007054e0b2c15380050045003e0068021000610141ec84130cba2914540817d0026089c10f82230432069c049802d073e0f0425181fb004a009c252800f0fe61fd44db8c1709ae1904269895d09da006c0ab8579026d003e189840507b2104c32e8a45150203cc025865f0026089c10f8223073e2b24042802d0772107408385fd03a6003c60b80da804f0c4c20283d9082619745228a8101e6012c60385c9159200b41e08559020e17f4300845f0cb21514257402589062832010c007001a0a9c0108005016100860108003001a001c153800501d224a2011c16b0b5610ac08b82cf0086172c07381c70d46008c1be81a48043003400382a7000a0c6a00ec16f07f60224206835f03de0bc426684328007001c0138057054e000c28f8a610055000e0108057004e009401583fb02de00746448591000600fc051824d015a22e2001c057004213d4015801d004e2f1420d852d00061224438401d8056015c01280210006009c1dc805d009a156c00e8850809b013402b802100060ee400e884c80bb0094015802702de0fec02b8085004213d420183b904ae10ac5e6404d80ae0aec010402b80060e72012c057054e001c0028003108900860278003804e100c00383d9005a003460d82a70cbe00144f486830836000c28f802500420fec01581630e6202842c8824d117100ae013800d054e001c001851f000a009427a83d91836197411b83b90d6623ea010c0210099009600182a7046e0eec0128a610ac100960028491121d000e1ec802d080627a420d82a7000a08dc015800317c6113422d83b9010e0a32001c04d046e24941ec802d080627a420d8c1b0cc2176432f864d0cba08dc0ab83d9011200f408880df15ae012405c80250386000c176844d03aa054a026c28f07b200b420189e90836306c33085d90cbe1a0c11b83b9124a077447488f90e8623f2015c2a7000a249a013c02b106e001c02b82a7000a00ac01384030062013412c84f51856179c2ef862d0d2229142b6805d050600d417e82af03621cf202ec843092a212a026c00710fa00ae0138523000e0f6400682a701ae1f6a013c523000e015c1538005059600ac013804d00ba20cc141829f00d7150436f405d80620174018808302b6001c153800508060ee442487370e72096427a8c2b1566179c2ef869117e206042bf84a9094a114c09184790cae2bc433e828109a101360038057054e0b2c01380050772013441e8835003a20ca026c031009a01760278c2b0bce177c3488051948a0e6c23e82fc809f001c43e404d8062) (ReplayFast.packedGroup 6 0x115401c4023891a27b2007c013004602dc089806f001e05cc081400f8006016c28e8071001e177412784b700e5003e03180f3014a14740d3817902060294001829f00b603a40388083049e003a011c02b016e004c089822500dd0076141870e80372bf44a6401980a21a02009c00d0025005602582830be100360068c990029005e066801d059d0056000808f014a034a006c08f014a005c013800d01a20b3c039802f182e17b42f080230036040c04780a5001a03440138019033a05dc54e8497002a0262011c08f014a00340688073005e305c2f685e1004e005c00c8029007e008c134819d0066040c0bb8496801b005c0158073005e305c2f6864d0bc2061c0138017001a004200dc25b028e0b1a006c46108162c7c0d68abf027e0504081824d001a109c1f9801b0b4e10d423a80bb0389003600d800d02120282017c0190105009e00c808300e6005c0148c17053217b401385e106b202ac5bd807300520a6400b8027182e17b42f083590156314c07280ae802f006403980170052020c14c806e802f0064041842b003201cc014804b0022023c0528c170bda17bc2f085d9005e00c40818199089205dc08080cf033a01b424b8219153a005c01a403197a202da017c42b099200bc08181470a4201aa017c3f902ee0cdc2d384dc803301cc008840b014a0b4c00c842b01de043c10380430bda17840178369003500be0818b1f005e0534019401b81fa02da00cc15b08b61a2c0f7837f07060d542c3401583e20282008c05b0007006405b80030112040c00d8031002a0ebc03c400380060044092831080632a74001401b80060db4008c0630022023c00c8003014a061400d80cf0082067401d803102822a7403c403188121ad40228030807700ec0394045803205dc08180b70812005458f8076808310bc02280a501be043c020813f01ba053c076810300ae02ac1768c6b01ee009a020c1850812121c018cb1f00ad006e008808f00062b8c00d8041006203e4082404180062b8c00c8487015500c60018ae3090e01e433885df17762f4c64a80af0472009a00dc003164e0f942178a99023600440228019014a037c2ae810d01d6040c09f81f714da01245ba85ed0bc2025412f80b680230a6c0018a850025000e0188003022e022404780a50032017c0238069009600a400d8085002200dc0688115023e01fa00dc015064629f408180a30bda06642f08bd300810046044808f000600c400c80470052012c04f864100ce006c008808503b20c8c0514047809a03d2018c0890062000c04780a50032011c034804b009e0b2c011805301b20dec05980ab064601f403f817d03220634199808d0c65014e0448047009e000c05280690032023c165802300a6015402580310646020a02ac0af023a01e2029c069011e0b2c03f817d0666096412e85ad06f200fa027c089008e012c00c83b900061034030846101b214f426b811901e201f409c8a70808f00640018089011e0294026804700020b2c20480b9004613e402b85df148a015403b807f02fa2cb4054404d8102025a001c0890006013405280a100be06142048c6b163e067c2f6814d0282028c2f08103010a2afc04e80e6809b2e4c053800381122e4c00180190172012c00c80b50062029420483c9076201f407180aa80070a6c0278b93011209bc0298003009a048c04c400384de02940ce8b930112023c067805902ee0ed40014059892e1142029c063054e0ad40448b93014a013c0ce808f019e09bc360842b0d860ef4362801900a6040c12f86bb081a0f1429e84d701e20994538880504f5014e0bb8497020e0ccc12e81d100f5013e05280891726038c01880e10206037402c85e706a6048402780c70196024c02680990122014c307404f8062037402c85df148a31ac02740e180c602940708067014a02245c980e30c82013c0248409033e112c1ef40e3881a038a029c3bd00a5043e351810f0979048e12c833281c3057c09a404f809a015c249804e811300b400980a502460b4c08b81e502ce00f404481ef08560fec1af80e105e22c0c09584d30865049600d8640824700f406f81d905a500b6031848d00c9002e63585ed007a00b421581750f760934131802b095a002c0414121854e0ad4033411f8bbe05f4235411986f6019a089c48500c9000e00186be82230a9c0008072808f0004023410b87722bf2083c497109d04160a0807881fb039c55f40358132031c06580b5014200d40f8400f872a003a028c63900a103ee06a8a6100ad03e60a2814f017d03de5238bd281eb00040534097812e030a079c17302c103c629e853081df05f4562826e812f02e403080a680b3097c04b400f8672069c0bf8143001e066c02c4003800607a2074c0030641039e0018c5c81bb000c33940db80061d1a06cc0031035035e00188ea8197000c3d140c780061e92061c0031071030600188ba817f000c45740bd800623b205dc0030f4d02e60018890816f000c50240b58006267a059c003143902c60018a1e815f000c50d40ad8006239a055c003145d029e001888c8147000c51140a18006266a04fc003101d026e0018a308133000c4c8409380062672043c0030fdd021600189668107000c4ad407d800625aa03dc00312a501e6001896880ef000c429407580062592039c00310f101c600189e480df)) (q (ReplayFast.packedGroup 3 0x40c00784f5000e2c940354007807a2b042158bc50002012c00783b90016006a000c001001a044c0038057048e02ba003c00d0002298403980c90046001a006c0010226003405680c30042005c060848d01790006089800d054e000400880ad15c6030a008c42f02260294569805701f6036c00f81bd06bd000600882a7001e000c089800d01ae02b406180251926000405f8027018100461538113014a004408880fa80230a9c08980010022061407780928023004464982d280230a9c00080a5033a0a9c00780030a0a02942a0829f003a0042015ca85006d0066007800304ae016c0078019117100a627a810a804f) (q (ReplayFast.packedGroup 2 0x262078000800f000401680c508c203fc1d685ab05a5000e045800180ba004c00382a7000201a40018113014a002404d8a610f7603542b4837f0206164400c4009801e14140018007054e000427a80150b5e0022003c01305a60004025800f000610ac5e28007005602c40148074800f000c02d803d0976) (ReplayFast.packedGroup 1 0x2d00ca12140378a9d000205ac0048087001607bc1bf842b09aa0ecc16d800280030004035400380060af2000c001000e0012005c71f0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19191 : (runProg 6 (evenMask 217) (s19191,get4 s19191 0) p19191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h48 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s19191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,(R (R (R Z7596 u21 21) u85 85) u128 128),Z933,Z933⟩,(R u47 (R u37 Z1960 37) 47),Z3436⟩,⟨⟨(R Z193 u100 100),(R (R (R Z6817 u21 21) u85 85) u128 128),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1155,(R u47 Z2408 47),Z3810⟩,⟨⟨Z565,(R Z7060 u104 104),Z565,Z565⟩,(R u91 Z1379 91),(R u101 Z2738 101),(R Z4962 u56 56)⟩,⟨⟨(R u47 Z728 47),(R (R Z7411 u21 21) u85 85),(R u47 Z728 47),(R u47 Z728 47)⟩,(R u91 Z1590 91),(R u121 Z3132 121),Z6233⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6627 u104 104) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1000,Z7721,Z1000,Z1000⟩,(R u108 Z2144 108),Z3514⟩,⟨⟨Z297,(R (R Z6888 u21 21) u85 85),Z297,Z297⟩,(R Z1198 u85 85),(R Z2537 u97 97),Z3866⟩,⟨⟨(R u108 Z610 108),(R (R Z7097 u21 21) u85 85),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u91 Z1421 91),Z2805,(R Z5604 u56 56)⟩,⟨⟨(R Z774 u111 111),(R Z7466 u104 104),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1634,Z3194,Z6307⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6732,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 Z1031 116),(R u108 Z2253 108),Z3613⟩,⟨⟨Z384,(R Z6945 u128 128),Z384,Z384⟩,Z1239,(R u116 Z2581 116),(R (R Z4774 u8 8) u100 100)⟩,⟨⟨Z673,(R (R Z7151 u104 104) u128 128),Z673,Z673⟩,Z1513,(R (R Z2909 u104 104) u128 128),Z5974⟩,⟨⟨Z817,Z7506,Z817,Z817⟩,(R Z1735 u38 38),Z3317,Z6358⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6787,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1132,Z2329,Z3691⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6993 u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u121 (R u91 Z1296 91) 121),(R u116 Z2680 116),(R Z4826 u8 8)⟩,⟨⟨(R u74 Z704 74),(R (R Z7330 u21 21) u85 85),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1545,(R u121 Z2977 121),Z6054⟩,⟨⟨Z896,(R (R Z7567 u21 21) u85 85),Z896,Z896⟩,(R (R u37 Z1888 37) u38 38),Z3373,(R (R Z6406 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6509,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u47 (R u37 Z1973 37) 47),Z3443⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6836,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1169 u21 21),(R u48 (R u47 Z2443 47) 48),Z3817⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z7071,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R u91 Z1383 91),Z2771,(R Z5189 u56 56)⟩,⟨⟨(R u47 Z742 47),(R (R Z7417 u21 21) u85 85),(R u47 Z742 47),(R u47 Z742 47)⟩,(R u91 Z1597 91),(R u121 Z3142 121),Z6249⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6670 u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1011 u52 52),(R Z7758 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2155 108),Z3545⟩,⟨⟨(R Z322 u8 8),(R Z6900 u128 128),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1202,Z2558,Z3879⟩,⟨⟨Z622,(R (R Z7105 u21 21) u85 85),Z622,Z622⟩,(R u91 Z1427 91),(R Z2830 u56 56),(R Z5749 u56 56)⟩,⟨⟨Z778,(R Z7478 u128 128),Z778,Z778⟩,Z1644,(R Z3206 u128 128),Z6325⟩⟩,⟨⟨⟨Z88,Z6745,Z88,Z88⟩,(R u116 Z1035 116),(R (R u108 (R Z2274 u100 100) 108) u112 112),Z3620⟩,⟨⟨Z391,Z6953,Z391,Z391⟩,Z1250,Z2586,(R Z4784 u8 8)⟩,⟨⟨Z680,Z7170,Z680,Z680⟩,Z1523,(R u57 Z2927 57),Z6006⟩,⟨⟨(R Z826 u112 112),(R Z7523 u104 104),(R Z826 u112 112),(R Z826 u112 112)⟩,(R (R Z1761 u97 97) u100 100),Z3327,(R Z6371 u104 104)⟩⟩,⟨⟨⟨Z141,(R (R Z6793 u21 21) u85 85),Z141,Z141⟩,Z1136,(R u48 Z2345 48),Z3708⟩,⟨⟨(R u74 Z508 74),(R Z7013 u104 104),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u74 Z1345 74),(R u116 Z2695 116),(R Z4836 u8 8)⟩,⟨⟨(R u74 Z709 74),(R Z7371 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1551,(R u121 Z2981 121),Z6093⟩,⟨⟨Z906,(R (R Z7575 u21 21) u85 85),Z906,Z906⟩,(R u101 Z1895 101),Z3380,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6605 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z7630 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z2000 101),Z3472⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z6860 u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1182,(R u48 Z2450 48),Z3824⟩,⟨⟨(R u108 Z600 108),Z7080,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1388 91),(R (R Z2779 u38 38) u56 56),(R Z5323 u56 56)⟩,⟨⟨Z753,(R Z7426 u104 104),Z753,Z753⟩,Z1608,Z3158,(R Z6289 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6711 u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,(R Z7806 u104 104),Z1021,Z1021⟩,(R u108 (R u74 Z2159 74) 108),Z3572⟩,⟨⟨Z347,Z6926,Z347,Z347⟩,(R (R Z1227 u8 8) u56 56),(R Z2565 u52 52),Z4314⟩,⟨⟨Z642,Z7122,Z642,Z642⟩,(R Z1494 u85 85),Z2855,(R (R Z5902 u21 21) u85 85)⟩,⟨⟨(R u48 Z787 48),(R (R Z7490 u21 21) u85 85),(R u48 Z787 48),(R u48 Z787 48)⟩,(R Z1654 u128 128),Z3252,(R Z6347 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6768,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1107,(R u37 Z2285 37),Z3639⟩,⟨⟨(R Z402 u104 104),(R (R Z6961 u21 21) u85 85),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1254,(R (R Z2618 u35 35) u52 52),(R Z4799 u8 8)⟩,⟨⟨Z691,(R (R Z7307 u21 21) u85 85),Z691,Z691⟩,Z1530,(R u121 Z2941 121),Z6042⟩,⟨⟨Z830,(R Z7543 u104 104),Z830,Z830⟩,(R (R u99 (R Z1813 u97 97) 99) u100 100),Z3343,Z6390⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6805 u128 128),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1140,(R Z2378 u112 112),Z3750⟩,⟨⟨(R u27 Z515 27),Z7025,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u74 Z1353 74),(R u116 (R Z2699 u100 100) 116),(R Z4847 u8 8)⟩,⟨⟨Z713,(R Z7387 u128 128),Z713,Z713⟩,(R u27 Z1564 27),(R u121 (R u91 Z3029 91) 121),Z6113⟩,⟨⟨Z914,(R (R (R Z7580 u21 21) u85 85) u104 104),Z914,Z914⟩,(R u101 (R Z1904 u97 97) 101),Z3388,(R (R Z6425 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6619 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z7646,Z989,Z989⟩,(R Z2112 u97 97),Z3495⟩,⟨⟨Z287,(R Z6882 u128 128),Z287,Z287⟩,Z1194,(R u57 Z2497 57),Z3839⟩,⟨⟨(R u74 Z605 74),Z7089,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1394,Z2801,(R Z5505 u56 56)⟩,⟨⟨Z764,Z7441,Z764,Z764⟩,Z1622,Z3178,(R (R Z6299 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6723 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R Z7841 u128 128),Z1027,Z1027⟩,Z2170,Z3578⟩,⟨⟨Z352,Z6934,Z352,Z352⟩,Z1231,Z2573,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z668,(R Z7136 u128 128),Z668,Z668⟩,Z1500,(R u116 Z2886 116),Z5959⟩,⟨⟨Z805,(R (R Z7498 u21 21) u85 85),Z805,Z805⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z3262 u111 111) u128 128),(R (R Z6351 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6779,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1111,(R u101 Z2310 101),Z3668⟩,⟨⟨Z406,(R (R Z6969 u21 21) u85 85),Z406,Z406⟩,(R u57 (R u27 Z1270 27) 57),(R u116 (R u99 Z2630 99) 116),(R (R Z4803 u8 8) u100 100)⟩,⟨⟨Z700,(R (R Z7321 u21 21) u85 85),Z700,Z700⟩,Z1538,(R u57 Z2954 57),(R (R Z6049 u21 21) u85 85)⟩,⟨⟨(R Z878 u85 85),Z7555,(R Z878 u85 85),(R Z878 u85 85)⟩,Z1831,Z3353,(R Z6399 u128 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z6810 u21 21) u85 85) u104 104),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1144 u85 85),(R u48 (R u47 Z2385 47) 48),Z3780⟩,⟨⟨(R u91 Z550 91),Z7054,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1368 27),(R u37 Z2714 37),(R (R (R Z4864 u8 8) u56 56) u100 100)⟩,⟨⟨Z717,(R Z7403 u104 104),Z717,Z717⟩,(R u91 Z1580 91),(R u116 (R u108 Z3092 108) 116),Z6125⟩,⟨⟨Z927,(R (R (R Z7589 u21 21) u85 85) u104 104),Z927,Z927⟩,(R u101 Z1939 101),Z3407,(R (R Z6438 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R (R Z7606 u21 21) u85 85) u104 104),Z934,Z934⟩,(R u37 Z1961 37),Z3437⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1158,(R u48 (R u47 Z2437 47) 48),Z3811⟩,⟨⟨Z570,Z7065,Z570,Z570⟩,(R u91 Z1380 91),(R u101 Z2740 101),Z5059⟩,⟨⟨Z732,(R (R Z7412 u21 21) u85 85),Z732,Z732⟩,(R u91 Z1591 91),(R u121 Z3136 121),(R (R Z6241 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z7742 u104 104),Z1001,Z1001⟩,(R u108 Z2145 108),Z3536⟩,⟨⟨Z298,(R Z6893 u104 104),Z298,Z298⟩,Z1199,Z2541,Z3868⟩,⟨⟨(R u108 Z611 108),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1422 91),Z2806,(R Z5659 u56 56)⟩,⟨⟨(R Z775 u111 111),(R (R Z7467 u104 104) u128 128),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1635,Z3201,(R Z6317 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6733,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1032,(R u108 Z2259 108),Z3616⟩,⟨⟨Z385,(R (R Z6946 u21 21) u85 85),Z385,Z385⟩,Z1244,(R u116 Z2582 116),(R Z4775 u8 8)⟩,⟨⟨Z674,Z7160,Z674,Z674⟩,Z1516,(R u57 Z2918 57),(R (R Z5977 u21 21) u85 85)⟩,⟨⟨Z820,(R Z7511 u128 128),Z820,Z820⟩,(R Z1737 u38 38),Z3319,Z6359⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z6790,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,Z1133,Z2335,Z3694⟩,⟨⟨(R u65 Z443 65),Z6995,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1307,(R u116 Z2682 116),(R Z4827 u8 8)⟩,⟨⟨Z706,(R (R (R Z7331 u21 21) u85 85) u128 128),Z706,Z706⟩,Z1547,(R u121 Z2978 121),Z6058⟩,⟨⟨Z898,(R (R Z7568 u21 21) u85 85),Z898,Z898⟩,(R u101 Z1889 101),Z3375,(R (R Z6407 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6526,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),(R (R Z7620 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1974 37),Z3447⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z6837,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1170 u21 21),(R u48 (R u47 Z2444 47) 48),Z3818⟩,⟨⟨(R u74 Z592 74),Z7072,(R u74 Z592 74),(R u74 Z592 74)⟩,(R u91 Z1384 91),(R (R Z2774 u38 38) u56 56),Z5208⟩,⟨⟨(R u47 Z744 47),(R (R Z7420 u21 21) u85 85),(R u47 Z744 47),(R u47 Z744 47)⟩,(R u91 Z1598 91),(R u121 Z3143 121),(R Z6261 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6672 u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1012 u52 52),(R Z7767 u128 128),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u108 (R u74 Z2156 74) 108),Z3546⟩,⟨⟨(R Z323 u8 8),Z6918,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1206,Z2559,Z3881⟩,⟨⟨Z631,(R (R (R Z7106 u21 21) u85 85) u128 128),Z631,Z631⟩,(R u91 Z1428 91),(R Z2831 u56 56),Z5882⟩,⟨⟨Z780,(R Z7487 u128 128),Z780,Z780⟩,Z1646,(R Z3208 u128 128),Z6337⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6747 u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1036,(R (R u108 (R Z2275 u100 100) 108) u112 112),Z3632⟩,⟨⟨Z393,Z6957,Z393,Z393⟩,Z1251,Z2587,(R Z4787 u8 8)⟩,⟨⟨Z681,(R Z7172 u128 128),Z681,Z681⟩,Z1525,(R u57 Z2929 57),Z6008⟩,⟨⟨(R Z827 u112 112),Z7525,(R Z827 u112 112),(R Z827 u112 112)⟩,(R (R Z1762 u97 97) u100 100),Z3331,(R Z6372 u104 104)⟩⟩,⟨⟨⟨Z161,(R Z6798 u104 104),Z161,Z161⟩,Z1137,(R Z2354 u38 38),Z3712⟩,⟨⟨(R u74 Z509 74),(R Z7014 u104 104),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u74 Z1347 74),(R u116 (R Z2696 u100 100) 116),(R Z4838 u8 8)⟩,⟨⟨(R u74 Z710 74),(R Z7374 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1552,(R u121 Z2982 121),Z6095⟩,⟨⟨Z908,(R (R Z7576 u21 21) u85 85),Z908,Z908⟩,(R u101 Z1896 101),Z3382,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6606 u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3477⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6861 u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1183,(R u48 Z2451 48),Z3825⟩,⟨⟨(R u74 Z602 74),(R Z7081 u128 128),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u91 Z1389 91),Z2781,Z5420⟩,⟨⟨Z755,Z7428,Z755,Z755⟩,Z1615,Z3172,(R Z6291 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1022 116),(R (R Z7807 u104 104) u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2160,Z3574⟩,⟨⟨Z348,Z6930,Z348,Z348⟩,Z1228,(R u116 Z2568 116),(R (R Z4573 u56 56) u100 100)⟩,⟨⟨Z643,Z7125,Z643,Z643⟩,(R Z1495 u85 85),Z2856,Z5930⟩,⟨⟨(R u48 Z790 48),(R (R Z7491 u21 21) u85 85),(R u48 Z790 48),(R u48 Z790 48)⟩,(R Z1655 u128 128),(R (R Z3258 u111 111) u128 128),(R Z6348 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6771 u104 104),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1108,(R u47 (R u37 Z2287 37) 47),Z3641⟩,⟨⟨(R Z403 u104 104),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u57 (R u27 Z1258 27) 57),(R u116 Z2621 116),(R Z4800 u8 8)⟩,⟨⟨(R Z694 u10 10),(R Z7312 u104 104),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1531,(R u121 Z2943 121),Z6045⟩,⟨⟨(R Z852 u21 21),(R Z7544 u104 104),(R Z852 u21 21),(R Z852 u21 21)⟩,(R (R u99 (R Z1814 u97 97) 99) u100 100),Z3347,Z6391⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6806 u21 21) u85 85),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1141,(R Z2379 u112 112),Z3756⟩,⟨⟨(R u27 Z518 27),(R Z7026 u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1355,Z2700,(R (R Z4849 u8 8) u100 100)⟩,⟨⟨(R u74 Z714 74),(R Z7397 u128 128),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u27 Z1570 27),(R u121 (R u91 Z3038 91) 121),(R (R Z6117 u21 21) u85 85)⟩,⟨⟨Z920,(R (R Z7585 u21 21) u85 85),Z920,Z920⟩,(R u101 Z1936 101),Z3390,(R (R Z6426 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6620 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R Z7661 u104 104),Z990,Z990⟩,Z2117,Z3508⟩,⟨⟨Z294,(R Z6883 u128 128),Z294,Z294⟩,(R Z1195 u85 85),(R u57 Z2499 57),Z3841⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z7093,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R u27 Z1399 27),Z2802,(R Z5538 u56 56)⟩,⟨⟨Z771,(R Z7445 u104 104),Z771,Z771⟩,Z1626,Z3179,(R (R Z6300 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1028 116),(R Z7842 u128 128),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u108 (R u99 Z2198 99) 108),Z3579⟩,⟨⟨Z380,(R Z6938 u104 104),Z380,Z380⟩,Z1232,Z2577,(R Z4769 u8 8)⟩,⟨⟨Z669,(R Z7146 u104 104),Z669,Z669⟩,Z1501,Z2889,Z5965⟩,⟨⟨Z806,(R (R Z7499 u21 21) u85 85),Z806,Z806⟩,Z1712,(R u48 Z3267 48),Z6353⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6780 u21 21) u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1112,(R u101 Z2311 101),Z3670⟩,⟨⟨(R Z429 u10 10),(R (R (R Z6970 u21 21) u85 85) u128 128),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u121 (R u91 Z1284 91) 121),(R u99 Z2632 99),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z701,(R (R (R Z7324 u21 21) u85 85) u104 104),Z701,Z701⟩,Z1539,(R u57 Z2955 57),(R (R Z6050 u21 21) u85 85)⟩,⟨⟨Z883,(R Z7556 u128 128),Z883,Z883⟩,(R u37 Z1879 37),Z3355,(R (R Z6401 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6812 u21 21) u85 85),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1146 u85 85),(R u48 (R u47 Z2386 47) 48),Z3782⟩,⟨⟨(R u91 Z555 91),(R (R Z7055 u21 21) u85 85),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1369 27),(R u101 Z2729 101),(R (R Z4866 u8 8) u100 100)⟩,⟨⟨Z721,Z7405,Z721,Z721⟩,(R u91 Z1584 91),(R u116 (R u108 Z3098 108) 116),Z6126⟩,⟨⟨Z930,(R (R Z7591 u21 21) u85 85),Z930,Z930⟩,(R u101 Z1940 101),Z3408,(R (R Z6439 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6461 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R (R Z7609 u21 21) u85 85) u104 104),Z935,Z935⟩,(R u37 Z1962 37),Z3439⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z6823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1167,(R u48 (R u47 Z2438 47) 48),Z3813⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z7068,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u91 Z1381 91),Z2753,Z5104⟩,⟨⟨(R u47 Z733 47),(R (R Z7413 u21 21) u85 85),(R u47 Z733 47),(R u47 Z733 47)⟩,(R u91 Z1592 91),(R u121 Z3137 121),(R (R Z6242 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6664,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1003,(R (R Z7747 u104 104) u128 128),Z1003,Z1003⟩,(R u74 Z2150 74),Z3538⟩,⟨⟨Z300,Z6895,Z300,Z300⟩,(R Z1200 u85 85),Z2547,Z3875⟩,⟨⟨Z618,(R (R Z7101 u21 21) u85 85),Z618,Z618⟩,(R u91 Z1423 91),(R Z2827 u56 56),(R (R Z5713 u56 56) u100 100)⟩,⟨⟨(R Z776 u111 111),Z7476,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1640,Z3203,(R Z6319 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6735 u21 21) u85 85),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u116 Z1033 116),(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3618⟩,⟨⟨Z387,Z6948,Z387,Z387⟩,Z1248,(R u116 Z2583 116),(R Z4778 u8 8)⟩,⟨⟨Z675,Z7161,Z675,Z675⟩,Z1521,(R u57 Z2920 57),(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z824,Z7516,Z824,Z824⟩,(R (R Z1759 u97 97) u100 100),Z3321,(R Z6369 u104 104)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z6791,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1134,Z2336,Z3696⟩,⟨⟨(R u74 Z506 74),(R Z7000 u128 128),(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1330 u10 10),(R u116 Z2688 116),(R (R Z4828 u8 8) u100 100)⟩,⟨⟨Z707,(R Z7335 u104 104),Z707,Z707⟩,Z1549,(R u121 Z2979 121),(R Z6070 u104 104)⟩,⟨⟨Z901,(R (R (R Z7570 u21 21) u85 85) u104 104),Z901,Z901⟩,(R u101 Z1891 101),Z3376,(R (R Z6408 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),(R (R Z7621 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 (R u99 Z1996 99) 101),Z3451⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6840 u104 104),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1180,(R u48 (R u47 Z2445 47) 48),Z3820⟩,⟨⟨(R u74 Z593 74),Z7076,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u91 Z1385 91),(R (R Z2776 u38 38) u56 56),(R Z5218 u56 56)⟩,⟨⟨Z751,(R (R Z7421 u21 21) u85 85),Z751,Z751⟩,Z1603,(R u121 Z3144 121),(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6707 u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u52 52),(R Z7768 u128 128),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2157 108),Z3550⟩,⟨⟨(R Z324 u8 8),(R (R Z6919 u21 21) u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,(R (R Z1224 u8 8) u56 56),Z2560,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z639,(R Z7110 u104 104),Z639,Z639⟩,Z1446,Z2853,Z5890⟩,⟨⟨(R u48 Z781 48),(R Z7488 u128 128),(R u48 Z781 48),(R u48 Z781 48)⟩,Z1649,(R Z3210 u128 128),Z6339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6765,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1095,Z2276,Z3633⟩,⟨⟨Z396,(R Z6958 u128 128),Z396,Z396⟩,Z1252,Z2592,(R (R Z4789 u8 8) u100 100)⟩,⟨⟨Z685,(R (R Z7294 u21 21) u85 85),Z685,Z685⟩,Z1526,(R u121 Z2931 121),Z6038⟩,⟨⟨(R Z828 u112 112),(R Z7530 u128 128),(R Z828 u112 112),(R Z828 u112 112)⟩,(R Z1763 u97 97),Z3337,Z6379⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6800,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1138,(R Z2376 u112 112),Z3715⟩,⟨⟨(R u74 Z510 74),(R (R Z7015 u104 104) u128 128),(R u74 Z510 74),(R u74 Z510 74)⟩,(R u74 Z1350 74),(R u116 (R Z2697 u100 100) 116),(R Z4843 u8 8)⟩,⟨⟨Z711,(R Z7375 u104 104),Z711,Z711⟩,(R u27 Z1559 27),(R u57 (R u27 Z3012 27) 57),Z6105⟩,⟨⟨Z909,(R (R (R Z7577 u21 21) u85 85) u128 128),Z909,Z909⟩,(R u101 Z1901 101),Z3384,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6617 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u57 Z2070 57),Z3489⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6862 u104 104) u128 128),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1184,(R u48 Z2455 48),Z3830⟩,⟨⟨(R u74 Z603 74),(R (R Z7082 u21 21) u85 85),(R u74 Z603 74),(R u74 Z603 74)⟩,(R u91 Z1390 91),Z2794,(R Z5454 u100 100)⟩,⟨⟨Z758,Z7431,Z758,Z758⟩,Z1620,Z3173,(R (R Z6297 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1025 116),(R Z7815 u104 104),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u74 Z2161 74),Z3575⟩,⟨⟨Z349,Z6932,Z349,Z349⟩,Z1229,(R u116 Z2570 116),(R Z4751 u8 8)⟩,⟨⟨Z665,Z7126,Z665,Z665⟩,(R Z1498 u85 85),Z2857,Z5954⟩,⟨⟨(R u48 Z793 48),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u48 Z793 48),(R u48 Z793 48)⟩,(R Z1656 u128 128),(R Z3259 u128 128),(R (R Z6349 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z113 u35 35),Z6773,(R Z113 u35 35),(R Z113 u35 35)⟩,Z1109,(R u47 (R u37 Z2291 37) 47),Z3661⟩,⟨⟨(R Z404 u104 104),(R (R Z6965 u21 21) u85 85),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u57 (R u27 Z1267 27) 57),(R u116 (R u99 Z2623 99) 116),(R Z4801 u8 8)⟩,⟨⟨(R u74 Z698 74),Z7317,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1533,(R u121 Z2945 121),Z6046⟩,⟨⟨(R u65 Z859 65),(R (R Z7545 u104 104) u128 128),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R u99 (R Z1815 u97 97) 99) u100 100),Z3351,Z6395⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6807 u21 21) u85 85),(R Z167 u8 8),(R Z167 u8 8)⟩,(R Z1142 u85 85),Z2380,Z3763⟩,⟨⟨(R u27 Z524 27),(R Z7035 u128 128),(R u27 Z524 27),(R u27 Z524 27)⟩,(R u27 Z1362 27),(R u37 Z2703 37),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u74 Z715 74),(R (R Z7398 u21 21) u85 85),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u27 Z1571 27),(R u121 (R u91 Z3040 91) 121),(R (R Z6118 u21 21) u85 85)⟩,⟨⟨Z922,(R (R Z7586 u21 21) u85 85),Z922,Z922⟩,(R u101 Z1937 101),Z3401,(R (R Z6428 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6625 u104 104) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z7664 u104 104),Z992,Z992⟩,Z2122,Z3509⟩,⟨⟨Z295,Z6885,Z295,Z295⟩,(R Z1196 u85 85),(R u121 Z2516 121),Z3854⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z7094 u128 128),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,(R u27 Z1400 27),Z2803,(R Z5583 u56 56)⟩,⟨⟨(R Z772 u111 111),(R Z7462 u104 104),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1627,Z3181,Z6301⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6728,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1029,(R u108 (R u99 Z2205 99) 108),Z3602⟩,⟨⟨Z381,Z6940,Z381,Z381⟩,Z1233,(R u116 Z2578 116),(R Z4770 u8 8)⟩,⟨⟨Z670,(R Z7149 u104 104),Z670,Z670⟩,Z1504,(R u116 Z2892 116),Z5969⟩,⟨⟨Z808,(R (R (R Z7500 u21 21) u85 85) u128 128),Z808,Z808⟩,Z1726,Z3268,Z6354⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6782,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1114,(R u101 Z2320 101),Z3689⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6974 u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u121 (R u91 Z1293 91) 121),(R u99 Z2639 99),(R Z4815 u8 8)⟩,⟨⟨(R u74 Z702 74),(R (R Z7326 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1542,(R u121 Z2973 121),(R (R Z6051 u21 21) u85 85)⟩,⟨⟨Z887,(R Z7565 u128 128),Z887,Z887⟩,(R u37 Z1880 37),Z3359,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z6815 u21 21) u85 85),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1147,(R u48 (R u47 Z2392 47) 48),Z3786⟩,⟨⟨(R u91 Z557 91),Z7057,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1377 27),(R u101 Z2732 101),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨Z724,Z7408,Z724,Z724⟩,(R u91 Z1585 91),(R u57 Z3106 57),Z6128⟩,⟨⟨Z931,(R (R Z7594 u21 21) u85 85),Z931,Z931⟩,(R u101 Z1941 101),Z3432,(R (R Z6441 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z938 27),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u47 (R u37 Z1972 37) 47),Z3441⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z6833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1168,(R u48 (R u47 Z2439 47) 48),Z3816⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7069 u21 21) u85 85),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u91 Z1382 91),Z2760,(R Z5188 u56 56)⟩,⟨⟨(R u47 Z739 47),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u47 Z739 47),(R u47 Z739 47)⟩,(R u91 Z1596 91),(R u121 Z3138 121),Z6246⟩⟩,⟨⟨⟨Z35,(R Z6669 u128 128),Z35,Z35⟩,⟨Z1006,Z7756,Z1006,Z1006⟩,(R u108 Z2154 108),Z3539⟩,⟨⟨(R Z321 u8 8),Z6899,(R Z321 u8 8),(R Z321 u8 8)⟩,Z1201,Z2551,Z3876⟩,⟨⟨Z619,(R (R Z7104 u21 21) u85 85),Z619,Z619⟩,(R u91 Z1425 91),(R Z2829 u56 56),(R Z5748 u56 56)⟩,⟨⟨Z777,Z7477,Z777,Z777⟩,Z1643,Z3204,(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1034 116),(R (R u108 Z2272 108) u112 112),Z3619⟩,⟨⟨Z390,(R Z6951 u104 104),Z390,Z390⟩,Z1249,Z2584,(R (R Z4780 u8 8) u56 56)⟩,⟨⟨Z679,(R Z7162 u128 128),Z679,Z679⟩,Z1522,(R u57 Z2925 57),(R Z5998 u104 104)⟩,⟨⟨(R Z825 u112 112),Z7519,(R Z825 u112 112),(R Z825 u112 112)⟩,(R (R Z1760 u97 97) u100 100),Z3322,(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6792 u128 128),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1135,(R u48 Z2342 48),Z3707⟩,⟨⟨(R u74 Z507 74),(R Z7010 u104 104),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1344,(R u116 (R Z2694 u100 100) 116),(R (R Z4834 u8 8) u56 56)⟩,⟨⟨(R u74 Z708 74),(R Z7354 u104 104),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1550,(R u121 Z2980 121),Z6077⟩,⟨⟨Z904,(R (R Z7572 u21 21) u85 85),Z904,Z904⟩,(R u101 Z1892 101),Z3378,(R (R Z6410 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6538 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 (R u99 Z1997 99) 101),Z3470⟩,⟨⟨Z247,(R Z6857 u104 104),Z247,Z247⟩,Z1181,(R u48 Z2449 48),Z3823⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z7079,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R u91 Z1387 91),(R (R Z2777 u38 38) u56 56),(R Z5231 u56 56)⟩,⟨⟨Z752,(R (R (R Z7422 u21 21) u85 85) u128 128),Z752,Z752⟩,Z1606,(R u121 Z3149 121),Z6269⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6710 u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1019 116),(R Z7805 u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u108 (R u74 Z2158 74) 108),Z3564⟩,⟨⟨Z334,(R Z6924 u104 104),Z334,Z334⟩,(R (R Z1225 u8 8) u56 56),(R Z2563 u52 52),(R Z4175 u56 56)⟩,⟨⟨Z640,Z7112,Z640,Z640⟩,Z1476,Z2854,Z5894⟩,⟨⟨(R u48 Z784 48),(R (R Z7489 u21 21) u85 85),(R u48 Z784 48),(R u48 Z784 48)⟩,Z1653,(R u47 Z3219 47),(R Z6345 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6766 u21 21) u85 85),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1106,(R u47 (R u37 Z2278 37) 47),Z3635⟩,⟨⟨(R Z401 u104 104),(R (R Z6959 u21 21) u85 85),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1253,Z2594,(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z686,Z7295,Z686,Z686⟩,Z1528,(R u121 Z2935 121),Z6040⟩,⟨⟨(R Z829 u112 112),(R Z7540 u104 104),(R Z829 u112 112),(R Z829 u112 112)⟩,(R (R u99 (R Z1812 u97 97) 99) u100 100),Z3341,Z6389⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6803,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1139,(R Z2377 u112 112),Z3746⟩,⟨⟨(R u74 Z511 74),Z7024,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u74 Z1352 74),(R u116 (R Z2698 u100 100) 116),(R (R Z4845 u8 8) u56 56)⟩,⟨⟨Z712,(R (R Z7376 u104 104) u128 128),Z712,Z712⟩,(R u27 Z1560 27),(R u57 (R u27 Z3014 27) 57),Z6109⟩,⟨⟨Z911,(R (R Z7578 u21 21) u85 85),Z911,Z911⟩,(R u101 Z1903 101),Z3385,(R (R (R Z6420 u21 21) u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6618 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z7644 u104 104),Z985,Z985⟩,(R u57 Z2074 57),Z3491⟩,⟨⟨(R Z272 u38 38),(R Z6873 u128 128),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1193,(R u57 Z2490 57),Z3835⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z7087 u104 104),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,(R u91 Z1393 91),Z2800,(R Z5460 u56 56)⟩,⟨⟨Z761,Z7432,Z761,Z761⟩,Z1621,Z3174,(R (R Z6298 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6718 u21 21) u85 85),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1026,(R (R Z7817 u104 104) u128 128),Z1026,Z1026⟩,(R u74 Z2162 74),Z3577⟩,⟨⟨Z350,(R (R Z6933 u21 21) u85 85),Z350,Z350⟩,Z1230,(R u116 Z2571 116),(R (R Z4758 u8 8) u100 100)⟩,⟨⟨Z666,Z7131,Z666,Z666⟩,(R Z1499 u85 85),Z2858,Z5957⟩,⟨⟨(R Z798 u8 8),(R (R Z7495 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z1658 u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z6350 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6777,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1110,(R u101 Z2307 101),Z3663⟩,⟨⟨(R Z405 u104 104),(R (R Z6968 u21 21) u85 85),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u57 (R u27 Z1269 27) 57),(R u116 (R u99 Z2626 99) 116),(R Z4802 u8 8)⟩,⟨⟨Z699,(R Z7319 u128 128),Z699,Z699⟩,Z1537,(R u57 Z2951 57),Z6047⟩,⟨⟨(R u65 Z866 65),Z7554,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u99 (R Z1817 u97 97) 99),Z3352,(R Z6397 u128 128)⟩⟩,⟨⟨⟨Z188,(R (R Z6808 u21 21) u85 85),Z188,Z188⟩,(R Z1143 u85 85),(R Z2381 u112 112),Z3776⟩,⟨⟨(R u91 Z544 91),(R Z7036 u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1365 27),(R u37 Z2712 37),(R Z4857 u8 8)⟩,⟨⟨(R u74 Z716 74),Z7399,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u27 Z1572 27),(R u121 (R u91 Z3041 91) 121),(R (R Z6120 u21 21) u85 85)⟩,⟨⟨Z924,(R (R (R Z7587 u21 21) u85 85) u128 128),Z924,Z924⟩,(R u101 Z1938 101),Z3403,(R (R Z6437 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6626 u104 104) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R Z7665 u104 104),Z995,Z995⟩,(R (R Z2140 u10 10) u44 44),Z3510⟩,⟨⟨Z296,Z6887,Z296,Z296⟩,(R Z1197 u85 85),(R u121 Z2529 121),Z3861⟩,⟨⟨(R u108 Z609 108),(R (R Z7096 u21 21) u85 85),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u27 Z1402 27),Z2804,(R Z5594 u56 56)⟩,⟨⟨(R Z773 u111 111),(R Z7465 u104 104),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1629,Z3192,Z6305⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6730 u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1030 116),(R u108 Z2252 108),Z3603⟩,⟨⟨Z382,Z6944,Z382,Z382⟩,Z1236,(R u116 Z2580 116),(R Z4773 u8 8)⟩,⟨⟨Z671,(R Z7150 u104 104),Z671,Z671⟩,Z1507,(R u116 Z2898 116),Z5970⟩,⟨⟨Z811,(R Z7504 u104 104),Z811,Z811⟩,(R Z1734 u38 38),(R u48 Z3280 48),Z6357⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6785 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1115,(R u101 Z2322 101),Z3690⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6990,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 Z2677 116),(R (R Z4822 u8 8) u56 56)⟩,⟨⟨(R u74 Z703 74),(R (R Z7329 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1544,(R u121 Z2976 121),(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z890,(R Z7566 u128 128),Z890,Z890⟩,(R u37 Z1885 37),Z3372,(R (R Z6405 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z6816 u21 21) u85 85),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1148,(R u47 Z2398 47),Z3789⟩,⟨⟨Z560,Z7058,Z560,Z560⟩,(R u91 Z1378 91),(R u101 Z2734 101),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨Z726,(R Z7410 u128 128),Z726,Z726⟩,(R u91 Z1586 91),(R u57 Z3111 57),Z6160⟩,⟨⟨Z932,(R (R Z7595 u21 21) u85 85),Z932,Z932⟩,(R Z1957 u104 104),Z3433,(R (R Z6442 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19191 ok19191)
