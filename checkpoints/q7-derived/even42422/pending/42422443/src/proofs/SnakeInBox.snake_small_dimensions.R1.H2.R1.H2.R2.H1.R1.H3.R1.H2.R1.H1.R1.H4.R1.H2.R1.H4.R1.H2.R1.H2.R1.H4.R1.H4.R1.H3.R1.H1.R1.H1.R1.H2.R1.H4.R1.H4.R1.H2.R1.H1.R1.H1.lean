import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s30432 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 12953428137) (lf 1135014321366990912) (lf 12953428137) (lf 12953428137)) (node (lf 14698569875) (lf 8855446063959214129210) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363565) (lf 693635708220506126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626131) (lf 756688309610414104) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639513) (lf 1080989264223535204) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 999907975236288582) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 1134993976845107230) (lf 12684861589) (lf 12684861589)) (node (lf 9298010295745849426076) (lf 900822190524940316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 882803944261713956) (lf 15101321437) (lf 15101321437)) (lf 70927023808609)) (node (node (lf 8412526040113556504708) (lf 1080971124630487086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 7084360466799689891884) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255299691) (lf 103364025614356) (lf 8255299691) (lf 8255299691)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 1532083) (lf 131954818023491) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 9150611986836148224064) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 1080971123154092056) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1117024662070427760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 12013748250) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658288700)) (node (node (lf 999903581552459926) (lf 963862688562855976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 8855401011470265925660) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 135805658841168) (lf 1876069) (lf 1876069)) (lf 116061638510497148122693696)) (node (node (lf 2751782949) (lf 1026927929504596020) (lf 2751782949) (lf 2751782949)) (node (lf 1486246157188972610) (lf 1035937877001551916) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788191944845590572) (lf 129752707727386) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3162479) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 1080980471888609364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1135030264822464608) (lf 14967038151) (lf 14967038151)) (node (lf 16712114357) (lf 999880487445594132) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253527) (lf 109961632309276) (lf 1253527) (lf 1253527)) (node (lf 68723570860085) (lf 900818891721572376) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265136760400524181660) (lf 2023504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664527037)) (node (node (lf 1581209) (lf 810742500255236140) (lf 1581209) (lf 1581209)) (node (lf 1581245) (lf 6641584558137745408030) (lf 1581245) (lf 1581245)) (node (lf 1099008066820260036) (lf 120952453185544) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956250849)) (node (node (lf 1342130966160048162) (lf 954865384912748602) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14832738501) (lf 9372062976718496792620) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 122058407919676) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408183))) (node (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 1135024766928781398) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 8855446079352376918102) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 891820483728162884) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 756691608145297438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 900814493943431196) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 16577839214) (lf 123710025195735) (lf 123710025195735)) (lf 141304358887615)) (node (node (lf 10773348927599102173218) (lf 1080958476085649452) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1459221260487139394) (lf 900825489865179176) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870067985174806694) (lf 1153043558988234760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 3154436111) (lf 954868683447631936) (lf 3154436111) (lf 3154436111)) (node (lf 16040845519) (lf 1144024268595511348) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 140750776959046) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 16174817453) (lf 116561655455828) (lf 16174817453) (lf 16174817453)) (node (lf 46734814781461) (lf 954873085050912832) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 990899676335603726) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136316053) (lf 864774700667502616) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1135032459752079460) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 2023432) (lf 8255168603) (lf 8255168603)) (node (lf 16846250171) (lf 1071977664975962192) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873428) (lf 878296496611885096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 9150422815860589019164) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1112497972765573188) (lf 1843423) (lf 1843423)) (lf 70927023611969)) (node (node (lf 6912548903) (lf 1144009971319988270) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 7084387488397454164012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726115) (lf 120956211920916) (lf 15906726115) (lf 15906726115)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 138551888011388) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443416725) (lf 9298276011418640646208) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 6936714443421567451156) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1144046256076603504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057693) (lf 11006828580) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 15100797085) (lf 1026913083346157608) (lf 15100797085) (lf 15100797085)) (node (lf 17114325151) (lf 9298167905236374257692) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 10334978056) (lf 7315693637) (lf 7315693637)) (lf 141304359002337)) (node (node (lf 3825541129) (lf 1080971125033140276) (lf 3825541129) (lf 3825541129)) (node (lf 1925325) (lf 9371900847131911159852) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621)) (lf 3195179))) (node (node (node (lf 145138219294726) (lf 3309935) (lf 145138219294726) (lf 145138219294726)) (node (lf 516153) (lf 1135023667417153620) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 1117018065336205412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 999883785980477466) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 9150593950447406153752) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976408625308) (lf 16577691740) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513900345131196)) (node (node (lf 1008911880251736216) (lf 864785695783780396) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559289) (lf 9371720695450234617886) (lf 17248559289) (lf 17248559289)) (node (lf 9003074083391570215076) (lf 999880487445102600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9482770506747171700928)) (node (node (lf 1417261) (lf 1008913531397734458) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 900822192135553076) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 108864805060676) (lf 69826438291503) (lf 69826438291503)) (lf 3359035))) (node (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 1035951068926492768) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 9150666047623862812768) (lf 14295834777) (lf 14295834777)) (node (lf 16712114361) (lf 999906875724660804) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 864777999202385950) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 9150359765465805717532) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 16576544782) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 1135001673426501676) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1035937876733116456) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121098343) (lf 11006148622) (lf 8121098343) (lf 8121098343)) (lf 3383707)) (node (node (lf 16040452263) (lf 1008911878976176192) (lf 16040452263) (lf 16040452263)) (node (lf 184725470322766) (lf 9298167918430513791028) (lf 184725470322766) (lf 184725470322766)) (node (lf 9372022478413690945710) (lf 15972810832) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 1974441) (lf 123158725222496) (lf 1974441) (lf 1974441)) (node (lf 12544308438262509879316) (lf 8855392024062220468288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056437) (lf 1153030364848504846) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309074) (lf 954846693215076376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1080990363735162982) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 135804450734088) (lf 14967087323) (lf 14967087323)) (node (lf 70926889607261) (lf 8781650099156684619868) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 52228882882575) (lf 837761898996252712) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 8855301932278463594524) (lf 8523341883) (lf 8523341883)) (node (lf 17248821469) (lf 108863664291910) (lf 17248821469) (lf 17248821469)) (lf 70926889525345)) (node (node (lf 11745419427) (lf 878307492533633076) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 8855274919476792344620) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 140747421515796) (lf 1941613) (lf 1941613)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 139651399532611) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1035944475950366804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 7231970434992514236436) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 774704907143184412) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1135043458626453624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 13154803780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067049149)) (node (node (lf 1581215) (lf 1080956278874701864) (lf 1581215) (lf 1581215)) (node (lf 11806492703664705601592) (lf 8855473069064303984668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930162274341) (lf 13288128520) (lf 59930162274341) (lf 59930162274341)) (lf 141304358969537)) (node (node (lf 3154485283) (lf 1135014320561684532) (lf 3154485283) (lf 3154485283)) (node (lf 1925327) (lf 8412724198492798189612) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 122056797306916) (lf 139104396091565) (lf 139104396091565)) (lf 3326251))) (node (node (node (lf 1215997190170861574) (lf 3391859) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93696104730989123072213014) (lf 1008923977362178134) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 1117024662405972080) (lf 14430150857) (lf 14430150857)) (node (lf 991351) (lf 8191237164420267802660) (lf 991351) (lf 991351))) (node (node (lf 10404368998033204142098) (lf 1080971123422527516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311917) (lf 900812294920142876) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690034719) (lf 16577708126) (lf 53332690034719) (lf 53332690034719)) (lf 9445872510601273245884)) (node (node (lf 1351717) (lf 954857688331354156) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 900825489194090526) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1153030364848504840) (lf 7449927751) (lf 7449927751)) (lf 9482761497348356702400)) (node (node (lf 59927477723173) (lf 1116999922454822970) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 8265006135112823734324) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 129755526299716) (lf 140203907735783) (lf 140203907735783)) (lf 3375425))) (node (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639465) (lf 1080987068958376032) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 9372063005305799114848) (lf 16711950489) (lf 16711950489)) (node (lf 8523849851) (lf 8191345268403510935620) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569877) (lf 954870333990141982) (lf 51131384569877) (lf 51131384569877)) (node (lf 103915996946589) (lf 6862999529118679597084) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 882803943187972116) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881518900173848766)) (node (node (lf 125906229469349) (lf 878307492130979886) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 8855446054063609479208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584129065) (lf 655374) (lf 7584129065) (lf 7584129065)) (lf 3326217)) (node (node (lf 12953444525) (lf 1035933476740448320) (lf 12953444525) (lf 12953444525)) (node (lf 5839167571) (lf 9298239976024551850036) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 130856648556636) (lf 62129856946257) (lf 62129856946257)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 483379) (lf 125357748936804) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 8855446067257749012544) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 1062970465587003406) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135033559263707238) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 1466382) (lf 14967070931) (lf 14967070931)) (lf 70926889361469)) (node (node (lf 12819095707) (lf 109962437615656) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1117002669220626460) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 120958292295760) (lf 15772459235) (lf 15772459235)) (lf 70926621089857)) (node (node (lf 15503515783) (lf 963869285632622644) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 8855301941074556616748) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 108861986488346) (lf 68726792429613) (lf 68726792429613)) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 1008922877850550356) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 1026943873765376096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 8707745989688981749780) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218452) (lf 878304192388087836) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026781) (lf 1144052856904466556) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 16577511494) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 15100780697) (lf 1134999474403246120) (lf 15100780697) (lf 15100780697)) (node (lf 1441222253865304120) (lf 9372026939125384740892) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 134706081079493) (lf 15838576648) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751841)) (node (node (lf 3959808035) (lf 864793392365174842) (lf 3959808035) (lf 3959808035)) (node (lf 1925339) (lf 9371954890327439704108) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167116) (lf 107764756545596) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391797))) (node (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515671) (lf 1080981571400237142) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 9298167936022699835476) (lf 16711950551) (lf 16711950551)) (node (lf 2040055) (lf 7305793462074738245692) (lf 2040055) (lf 2040055))) (node (node (lf 102815008792731) (lf 1134992876326379548) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 9150341751067296202780) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938719) (lf 16577822828) (lf 52232909938719) (lf 52232909938719)) (lf 115457138711704186634616894)) (node (node (lf 55528894308389) (lf 1026915282369413164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 999920069864292360) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227907)) (node (node (lf 15906349229) (lf 1144021520219095098) (lf 15906349229) (lf 15906349229)) (node (lf 6375989263) (lf 1008916279774150708) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452495) (lf 120959567364166) (lf 140203773452495) (lf 140203773452495)) (lf 3522881))) (node (node (node (lf 46732801155093) (lf 131950724382787) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 1135030264486920288) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 9150666049822886068324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8255266875) (lf 8707863109667572662340) (lf 8255266875) (lf 8255266875))) (node (node (lf 14832345243) (lf 1080950781316562974) (lf 14832345243) (lf 14832345243)) (node (lf 7084401006900703232156) (lf 8855247889082935050268) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 81371847065620) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841393)) (node (node (lf 6641602578041397330052) (lf 963865987097739310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 8855473075661373751336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068057128) (lf 15972810766) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3260687)) (node (node (lf 16174669993) (lf 1080971125838446656) (lf 16174669993) (lf 16174669993)) (node (lf 14698586323) (lf 9298023806540972556346) (lf 14698586323) (lf 14698586323)) (node (lf 8657969261) (lf 140752387571806) (lf 8657969261) (lf 8657969261)) (lf 3260747))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 1417385) (lf 1144019867797536832) (lf 1417385) (lf 1417385)) (node (lf 8043744303020015894674) (lf 9298167921729048674362) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 81369229328398) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 774702708119928856) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 1080989267981631588) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 9372081028500401651824) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 8191345269503022563398) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345237) (lf 1144001176099864606) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808193998979228) (lf 7822257242551085383708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 1112496871106445348) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)) (node (node (lf 8412526040113757855876) (lf 1116999921649516590) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520135) (lf 900818893063749676) (lf 127007083520135) (lf 127007083520135)) (node (lf 909419) (lf 107762072190996) (lf 909419) (lf 909419)) (lf 3375385))) (node (node (node (lf 1335435) (lf 3293533) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 131954818703472) (lf 1466531) (lf 1466531)) (node (lf 14832803989) (lf 9150666030031676768320) (lf 14832803989) (lf 14832803989)) (node (lf 1859763) (lf 693635711844433940) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 1116976279800709144) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 1135039056821846128) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 16577151002) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 10671595673) (lf 963877533915988008) (lf 10671595673) (lf 10671595673)) (node (lf 17114325179) (lf 8412724189696705167388) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 1153057310265835630) (lf 6778806341) (lf 6778806341)) (lf 116061638510494949099438144)) (node (node (lf 2751782921) (lf 1035926879670681652) (lf 2751782921) (lf 2751782921)) (node (lf 1695949) (lf 1080973873275338796) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314358828) (lf 130852219371546) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1117009265149542484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 1144037464077221984) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 1071938082557263892) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 109964250284060) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 900825488791437336) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 14764703795) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104664395965)) (node (node (lf 1843353) (lf 878300894926897196) (lf 1843353) (lf 1843353)) (node (lf 17248559293) (lf 7895981169550786134046) (lf 17248559293) (lf 17248559293)) (node (lf 1099008066820260004) (lf 693635708220506120) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141303956250817)) (node (node (lf 1342130966965370924) (lf 954870335869190202) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15906480325) (lf 8855446057362144362542) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 129754989428796) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3424567))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 1144031962425442390) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 9298167937122211463254) (lf 16711950549) (lf 16711950549)) (node (lf 8658034745) (lf 8117459212916736180292) (lf 8658034745) (lf 8658034745))) (node (node (lf 8043618172539944263818) (lf 774706006654812190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399599773) (lf 7822194192156302082076) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025097375) (lf 17181335680) (lf 123710025097375) (lf 123710025097375)) (lf 141304358756543)) (node (node (lf 10773348927599370608674) (lf 1080971124496269356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 178126521409602) (lf 954873083440300072) (lf 178126521409602) (lf 178126521409602)) (node (lf 7584145509) (lf 1153052355081388040) (lf 7584145509) (lf 7584145509)) (lf 3449251)) (node (node (lf 4228243471) (lf 954870336271843392) (lf 4228243471) (lf 4228243471)) (node (lf 130856783569094) (lf 8855392017465150701620) (lf 130856783569094) (lf 130856783569094)) (node (lf 8855513644349823500462) (lf 14764703824) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 1974445) (lf 116561655914580) (lf 1974445) (lf 1974445)) (node (lf 51132995510293) (lf 1008916280579457088) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007733) (lf 108857020432398) (lf 1007733) (lf 1007733))) (node (node (lf 117110136348821) (lf 878307490654584856) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 1135032463510175844) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 81371846574088) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 1071978764487606352) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 783718703467708456) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9297996768450533867548) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 107764152664132) (lf 17248821471) (lf 17248821471)) (lf 70926889590897)) (node (node (lf 6912598055) (lf 837768496066019380) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 900822191598682156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 122055723565076) (lf 16846266603) (lf 16846266603)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 33538661720085) (lf 138551887888451) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 9372062987713613070400) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 7231862348601457147924) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1143997877564981272) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 1144046255204073539) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718556701) (lf 16577232932) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768189)) (node (node (lf 1302681) (lf 1026927928699289640) (lf 1302681) (lf 1302681)) (node (lf 9371810785588751483038) (lf 9371954881531346681884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315693605) (lf 11006148616) (lf 7315693605) (lf 7315693605)) (lf 141304359002305)) (node (node (lf 11342766245) (lf 1116991672963498036) (lf 11342766245) (lf 11342766245)) (node (lf 1679499) (lf 8265105209906579554348) (lf 1679499) (lf 1679499)) (node (lf 132507057823949) (lf 108862657576996) (lf 132507057823949) (lf 132507057823949)) (lf 3244331))) (node (node (node (lf 1188972293469052934) (lf 3342703) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 466967) (lf 1144030862913814612) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 1080990367828803686) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 1153006175592775706) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673631771) (lf 1035913685531148316) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 9298167903037351002136) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 14898937907) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 303139) (lf 878307491996762156) (lf 303139) (lf 303139)) (node (lf 2105537) (lf 900818892124225566) (lf 2105537) (lf 2105537)) (node (lf 1099008066820014244) (lf 107757508788232) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9482770506747171569856)) (node (node (lf 4094009381) (lf 1080966174479351866) (lf 4094009381) (lf 4094009381)) (node (lf 6376005711) (lf 8264979113515059462196) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834702) (lf 13153992772) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3440955))) (node (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 1035951072684589152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852185) (lf 9298240000213807661152) (lf 16711852185) (lf 16711852185)) (node (lf 17249018041) (lf 1062957271447371844) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537051025429) (lf 878307491057238046) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472885) (lf 9297933718055750565916) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 140754065293326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106334)) (node (node (lf 99517413531813) (lf 1135014320024813612) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 1080973873006903336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584145449) (lf 12616957966) (lf 7584145449) (lf 7584145449)) (lf 3178761)) (node (node (lf 16040583343) (lf 1008913531800387648) (lf 16040583343) (lf 16040583343)) (node (lf 1513271053890756686) (lf 9371954894725486215220) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 17180917840) (lf 1974385) (lf 1974385)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1974465) (lf 123158724870211) (lf 1974465) (lf 1974465)) (node (lf 12544308434414017740820) (lf 9298113881832055013440) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 120952453726222) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 1080990367493259366) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 135804584968200) (lf 14832853203) (lf 14832853203)) (node (lf 70926889558125) (lf 8781713149551467921500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 52231030431759) (lf 864783496760524840) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228243487) (lf 9150449837458353291292) (lf 4228243487) (lf 4228243487)) (node (lf 2105569) (lf 135802974240838) (lf 2105569) (lf 2105569)) (lf 70926889525313)) (node (node (lf 15503515811) (lf 109963243511860) (lf 15503515811) (lf 15503515811)) (node (lf 13490503876) (lf 9297996777246626889772) (lf 13490503876) (lf 13490503876)) (node (lf 59930565189677) (lf 90170288537626) (lf 59930565189677) (lf 59930565189677)) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 93091568007182266614972436) (lf 139651400097918) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1080980472224153684) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8117414150532183326740) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 878296495806578716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1144050654123114616) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 13154312260) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719085)) (node (node (lf 1843359) (lf 1080971124227833896) (lf 1843359) (lf 1843359)) (node (lf 11806492703664705601592) (lf 9150620974244193681436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681093) (lf 655368) (lf 130307497681093) (lf 130307497681093)) (lf 141304358904033)) (node (node (lf 3959808045) (lf 1144013270727770164) (lf 3959808045) (lf 3959808045)) (node (lf 1695883) (lf 8855446056262632734764) (lf 1695883) (lf 1695883)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605)) (lf 3457325))) (node (node (node (lf 1216014782356905990) (lf 3506547) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515699) (lf 1026938372113596502) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 1135039060915486832) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 8707745998485074772004) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501156891) (lf 1116978478823964700) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311901) (lf 8412471988117571960860) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 15838576691) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 55528088969251) (lf 954870334929666092) (lf 55528088969251) (lf 55528088969251)) (node (lf 680003) (lf 1080973872335814686) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 120952453726216) (lf 6912794663) (lf 6912794663)) (lf 3162371)) (node (node (lf 1351139265865949220) (lf 1135009370007896122) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 7449731143) (lf 8855301945472603127860) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 130855037943876) (lf 132507192058031) (lf 132507192058031)) (lf 3408193))) (node (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639449) (lf 1117015862219309152) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 9372081019704308629600) (lf 16711753881) (lf 16711753881)) (node (lf 8389615723) (lf 8707854102468317904964) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072875734867994) (lf 963857191004717086) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139100905971885) (lf 7084360458003596869660) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 1112496870032703508) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9408965512754617893054)) (node (node (lf 125905424130181) (lf 109962840268846) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 8486529186987256873000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8120999977) (lf 14764703758) (lf 8120999977) (lf 8120999977)) (lf 3162383)) (node (node (lf 1433773) (lf 1035935129564659776) (lf 1433773) (lf 1433773)) (node (lf 6107603027) (lf 9372026952319524274228) (lf 6107603027) (lf 6107603027)) (node (lf 8657969263) (lf 140752253354076) (lf 8657969263) (lf 8657969263)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 126457260105830) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 9150593972437638709312) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 1153043558988234766) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 1135033563021803622) (lf 4094124059) (lf 4094124059)) (node (lf 16846151899) (lf 974862) (lf 16846151899) (lf 16846151899)) (lf 68727329366109)) (node (node (lf 14966579355) (lf 109964250382376) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 1135017067730141212) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 135804584968272) (lf 15772475619) (lf 15772475619)) (lf 70926620958785)) (node (node (lf 8486285992611741450374) (lf 1008905281906409524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745539) (lf 9298023798844391161900) (lf 745539) (lf 745539)) (node (lf 13429788193594314408036) (lf 10335420442) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460773) (lf 1026937272601968724) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 1035951073020133472) (lf 14967038163) (lf 14967038163)) (node (lf 16980582645) (lf 891794095449096212) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428896601853558792) (lf 864776899690758172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 6346382606463792283672) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 655411) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653501)) (node (node (lf 1581213) (lf 1135014319756378152) (lf 1581213) (lf 1581213)) (node (lf 1581247) (lf 9298275991627431346204) (lf 1581247) (lf 1581247)) (node (lf 134706081079461) (lf 15972810760) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751809)) (node (node (lf 7181033507) (lf 878307492936286266) (lf 7181033507) (lf 7181033507)) (node (lf 1794187) (lf 9150666019036560490540) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167084) (lf 108864268189756) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506485))) (node (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 1117010364661170262) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 9298239993616737894484) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 8117450201319434911804) (lf 2089207) (lf 2089207))) (node (node (lf 102814874558611) (lf 1135014318951071772) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570745373) (lf 6641602571436743295004) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985967)) (node (node (lf 55528894341157) (lf 1026927928967725100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 900814494748737576) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 1071977664975962120) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293443)) (node (node (lf 130304812884133) (lf 109964048818240) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 1035937877538422836) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 122059079008326) (lf 140203773452463) (lf 140203773452463)) (lf 3547567))) (node (node (node (lf 46732801187861) (lf 702645114081869848) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 1144037459983581280) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 9372026978707803340900) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114833147) (lf 8781650085962545086532) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186389) (lf 1080971123556745246) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 9150395794262824747036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 990873288056397844) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377)) (node (node (lf 8412526040113757855906) (lf 1008901983371526190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118211393167559) (lf 9150620980841263448104) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 17180917774) (lf 1925227) (lf 1925227)) (lf 3293455)) (node (node (lf 1581231) (lf 1116998270033264704) (lf 1581231) (lf 1581231)) (node (lf 14295916691) (lf 1035937877941076026) (lf 14295916691) (lf 14295916691)) (node (lf 7584194641) (lf 130857722298476) (lf 7584194641) (lf 7584194641)) (lf 3293515))))) (node (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 16174653609) (lf 1144019866924638272) (lf 16174653609) (lf 16174653609)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 17248952559) (lf 90165322481678) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 1117018061242564708) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 9372081032898448162936) (lf 6241869907) (lf 6241869907)) (node (lf 17114816731) (lf 8781641079862801956934) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832607389) (lf 1144021518340046878) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 882808893070671932) (lf 15101321437) (lf 15101321437)) (lf 70927023743073)) (node (node (lf 1368103) (lf 1135002772938129454) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 8264952087519248678956) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007723) (lf 108861583835156) (lf 1007723) (lf 1007723)) (lf 3408153))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 1466515) (lf 136352864755832) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 9298239982621621616704) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 8117261028144852451348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 1135039055815114819) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 11006271524) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 1302685) (lf 1008898684836642856) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 8855446047466539712540) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 114696) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002361)) (node (node (lf 31338833158153) (lf 1080962875944468532) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679555) (lf 1144024268058640428) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 140747824168986) (lf 139104396091627) (lf 139104396091627)) (lf 3326245))) (node (node (node (lf 108862792450183) (lf 3260783) (lf 108862792450183) (lf 108862792450183)) (node (lf 9002839869819446395028) (lf 1117009268907638868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1035953272043389028) (lf 14430036119) (lf 14430036119)) (node (lf 16980549845) (lf 8707854076080038838292) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253525) (lf 954870333855924252) (lf 1253525) (lf 1253525)) (node (lf 68723570860077) (lf 1008916277895102488) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811278492) (lf 14765416540) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104127525053)) (node (node (lf 15101075609) (lf 837764098019508268) (lf 15101075609) (lf 15101075609)) (node (lf 17248559293) (lf 8264916051025648255006) (lf 17248559293) (lf 17248559293)) (node (lf 1062975421309026468) (lf 738671705165299720) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141303419248833)) (node (node (lf 1342130966965354530) (lf 963872584167505978) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906611405) (lf 9372026949020989390894) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 130854501072956) (lf 1957999) (lf 1957999)) (lf 3506487))) (node (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 1564823) (lf 1026943869671735392) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 8855464099248444571744) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 8781541999571487998020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 878296495940796446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021037) (lf 8264916049926136627228) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 17181892736) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824415)) (node (node (lf 99517145063587) (lf 1116987274916986924) (lf 99517145063587) (lf 99517145063587)) (node (lf 178127595151426) (lf 1008916278968844328) (lf 178127595151426) (lf 178127595151426)) (node (lf 8121016421) (lf 9932275726) (lf 8121016421) (lf 8121016421)) (lf 3514795)) (node (node (lf 7449468943) (lf 963875882702389312) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756686) (lf 8855446060660679245876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762365821102) (lf 14898937936) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293509)))) (node (node (node (node (lf 1161964990027153414) (lf 3391829) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1581225) (lf 117661167083606) (lf 1581225) (lf 1581225)) (node (lf 64327135043605) (lf 1035937878343729216) (lf 64327135043605) (lf 64327135043605)) (node (lf 958547) (lf 990900775847247886) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 109961364463640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 1144039659006836836) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 12013142024) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 1153043558988234832) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 900825489059872796) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 1112519962998456388) (lf 17248821469) (lf 17248821469)) (lf 70926889590881)) (node (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 7822257251347178405932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 129752305074196) (lf 16040943843) (lf 16040943843)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93089501971846011145191444) (lf 138551888470140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 9372081002112122585152) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 8117306064141126238228) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 878288799225069596) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 1144046259834699888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 12617932860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180253)) (node (node (lf 12953313433) (lf 1035920282600914984) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 8855464061865049227292) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 12616957960) (lf 7852564549) (lf 7852564549)) (lf 141304358969585)) (node (node (lf 12416524453) (lf 1116999922052169780) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 8855401020266358947884) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 11006509092) (lf 132507057823917) (lf 132507057823917)) (lf 3260715))) (node (node (node (lf 145138219417609) (lf 3482023) (lf 145138219417609) (lf 145138219417609)) (node (lf 417815) (lf 1144030866671910996) (lf 417815) (lf 417815)) (node (lf 9076798001593970114710) (lf 1117019164847833190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 7231970443788607258660) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738740763) (lf 1080949681804935196) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311925) (lf 9372026936926361485336) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 14899634270) (lf 53332690034775) (lf 53332690034775)) (lf 9445872513899808129212)) (node (node (lf 11208532131) (lf 109962706051116) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8855247890182446678046) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1153029265336860680) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)) (node (node (lf 7315234853) (lf 1080971125435793466) (lf 7315234853) (lf 7315234853)) (node (lf 7449747535) (lf 8855274923874838855732) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 120959433146436) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506491))) (node (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1080987065200279648) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 9372026976508780085344) (lf 16711950537) (lf 16711950537)) (node (lf 1153058410315284664) (lf 1071964470836330564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 109961767116830) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472877) (lf 9371720694350722990108) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 738671710735466516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099734106302)) (node (node (lf 125905692598437) (lf 1144008872681259052) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 1117002670025932840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016361) (lf 13153894414) (lf 8121016361) (lf 8121016361)) (lf 3211529)) (node (node (lf 130854635823270) (lf 1026926277485690944) (lf 130854635823270) (lf 130854635823270)) (node (lf 184725470445649) (lf 9371972909123995729972) (lf 184725470445649) (lf 184725470445649)) (node (lf 7584211053) (lf 122060555403356) (lf 7584211053) (lf 7584211053)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1080969475363537064) (lf 123158725681248) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14832804051) (lf 9371900858127027437632) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 140746078945294) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 963853892469833752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 1117019160754192486) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 140754065293320) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 9445804943405474496604) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551960982613777399830) (lf 878307491728326696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 1035937875927810076) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 1112510067527876678) (lf 6913040483) (lf 6913040483)) (lf 70926889394241)) (node (node (lf 11745419399) (lf 109964250480692) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 900825490133614636) (lf 647235) (lf 647235)) (node (lf 68726792478765) (lf 103364428267546) (lf 68726792478765) (lf 68726792478765)) (lf 3326235))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 963886877818667092) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1117009269243183188) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 882786896194338836) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 878300893853155356) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1144050657881211000) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 16577495108) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719069)) (node (node (lf 1286297) (lf 1116985075893731368) (lf 1286297) (lf 1286297)) (node (lf 1441222253865320508) (lf 9150666010240467468316) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 130307497681061) (lf 14764703752) (lf 130307497681061) (lf 130307497681061)) (lf 141304358772929)) (node (node (lf 7181033517) (lf 1144013269854871604) (lf 7181033517) (lf 7181033517)) (node (lf 1794243) (lf 9150593961442522431532) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 130852890460196) (lf 139104127590573) (lf 139104127590573)) (lf 3440943))) (node (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564857) (lf 1035945571368353878) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 1144046260170244208) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 1071946878650286116) (lf 974951) (lf 974951))) (node (node (lf 10404369013426366930962) (lf 1116999920441557020) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33538661785629) (lf 8486258964412544385052) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 15839158380) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 29140078370853) (lf 1008900883859898412) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 8855446048566051340318) (lf 811075) (lf 811075)) (node (lf 131407143526599) (lf 122052099571720) (lf 131407143526599) (lf 131407143526599)) (lf 3187075)) (node (node (lf 12684992677) (lf 1135014320964337722) (lf 12684992677) (lf 12684992677)) (node (lf 5302181903) (lf 9298023803242437673012) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 140750642741316) (lf 140203907735727) (lf 140203907735727)) (lf 3440961))) (node (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 1117015865977405536) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 8855473108646722584676) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615675) (lf 8781641078763290329156) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361557) (lf 1008893187278503966) (lf 10537361557) (lf 10537361557)) (node (lf 139100905971869) (lf 900818891990007836) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 81369229582356) (lf 1843297) (lf 1843297)) (lf 2105473)) (node (node (lf 125906229502117) (lf 109964250431534) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8855464068462118993960) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 14898937870) (lf 8121098281) (lf 8121098281)) (lf 3211535)) (node (node (lf 12953444521) (lf 1080969473014235200) (lf 12953444521) (lf 12953444521)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 7584211025) (lf 129757271130206) (lf 7584211025) (lf 7584211025)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 417811) (lf 126457260564582) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 1153052355081388046) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 1035911486507892760) (lf 5838675991) (lf 5838675991)) (node (lf 4228341787) (lf 1144040762276560998) (lf 4228341787) (lf 4228341787)) (node (lf 14967070875) (lf 2023438) (lf 14967070875) (lf 14967070875)) (lf 68726792364093)) (node (node (lf 14966579351) (lf 954855489308098600) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 8855392004271011168284) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 129754385449040) (lf 15504007331) (lf 15504007331)) (lf 70926084087873)) (node (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 954873083708735532) (lf 876611) (lf 876611)) (node (lf 13429734148749317144620) (lf 120956614574106) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 1035944471856726100) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 1080987069293920352) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 8117459186528457113620) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667218440) (lf 878307490923020316) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504365) (lf 8855139800492854706200) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 1466448) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 1843357) (lf 1144006673658003496) (lf 1843357) (lf 1843357)) (node (lf 17248559295) (lf 9372062967922403770396) (lf 17248559295) (lf 17248559295)) (node (lf 130307497435301) (lf 17180917768) (lf 130307497435301) (lf 130307497435301)) (lf 141304224686305)) (node (node (lf 7181131823) (lf 109963646165050) (lf 7181131823) (lf 7181131823)) (node (lf 1925259) (lf 9298239971626505338924) (lf 1925259) (lf 1925259)) (node (lf 8855504637150434525356) (lf 12617121852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3522869))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 1117010368419266646) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 9372026969911710318676) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 9445615774628938547260) (lf 2023655) (lf 2023655))) (node (node (lf 102815008776339) (lf 1144000076588236828) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187765) (lf 6862963500321660567580) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 15973376110) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358985951)) (node (node (lf 10773132750418941878306) (lf 1035922481624170540) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1859779) (lf 8264916056523206393896) (lf 1859779) (lf 1859779)) (node (lf 1108012517094375590) (lf 1153042459476590600) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163)) (node (node (lf 129754989961380) (lf 109964048228416) (lf 129754989961380) (lf 129754989961380)) (node (lf 14966972615) (lf 1080973873812209716) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 129755660517446) (lf 140203773255855) (lf 140203773255855)) (lf 3178821))) (node (node (node (lf 10182836931263069331474) (lf 878287699444989976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3825541145) (lf 1144037463741677664) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 9150666050922397696102) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 9445804930211334963268) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 1116979578335592478) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697948) (lf 9297969746852769595420) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 990873289868673044) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841345)) (node (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 9150666016837537234984) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 84672327663636) (lf 7449976939) (lf 7449976939)) (lf 3326223)) (node (node (lf 16174817455) (lf 1116999922857476160) (lf 16174817455) (lf 16174817455)) (node (lf 14698602707) (lf 1080973874214862906) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 140753327095916) (lf 70926084186193) (lf 70926084186193)) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 1581229) (lf 1144021520621748288) (lf 1581229) (lf 1581229)) (node (lf 51132995625029) (lf 9372026955618059157562) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 107757508788238) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525703317) (lf 878300893584719896) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 1117018065000661092) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 1466376) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 999920069864292432) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730837) (lf 774711504212951080) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 8855274910680699322396) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 891820490371940420) (lf 17248821471) (lf 17248821471)) (lf 70927023743041)) (node (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 9297969755648862617644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 9932767252) (lf 16040960235) (lf 16040960235)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 136352865214584) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 9372026958916594040896) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 8191048004439824875540) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 1134990678310223896) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610971) (lf 1135039060579942512) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555767837) (lf 12013830180) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237)) (node (node (lf 12953313437) (lf 1008913530189774888) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 9150593952646429409308) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9932275720) (lf 7852630117) (lf 7852630117)) (lf 141304359002353)) (node (node (lf 2751766537) (lf 1080962874132160564) (lf 2751766537) (lf 2751766537)) (node (lf 1794253) (lf 7896161321232462676012) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 103365099356196) (lf 139104127639781) (lf 139104127639781)) (lf 3162411))) (node (node (node (lf 145137145552902) (lf 3285391) (lf 145137145552902) (lf 145137145552902)) (node (lf 9002857884217955877012) (lf 1135023663659057236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 1080989268317175908) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 7231970438291049119770) (lf 16980549813) (lf 16980549813))) (node (node (lf 1515673) (lf 1008892087766876188) (lf 1515673) (lf 1515673)) (node (lf 68723570860061) (lf 8855446045267516456984) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 14764925020) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345131228)) (node (node (lf 1843393) (lf 878304193461829676) (lf 1843393) (lf 1843393)) (node (lf 1581241) (lf 8855211861385427648542) (lf 1581241) (lf 1581241)) (node (lf 1099004218327990436) (lf 81369229328392) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9482770506747171700960)) (node (node (lf 1342130966965370914) (lf 1008908580441292858) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695823) (lf 7084387492795500675124) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 140750105870396) (lf 69826572574823) (lf 69826572574823)) (lf 3522871))) (node (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 1026943873429831776) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 9150612004428334268512) (lf 16711852233) (lf 16711852233)) (node (lf 17249018101) (lf 990899676335702084) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618172539877081226) (lf 878300893987373086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021021) (lf 8855211860285916020764) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 12013142030) (lf 140202699579551) (lf 140202699579551)) (lf 140204578824383)) (node (node (lf 125905424130211) (lf 1116999921515298860) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 1026930677478359080) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040425) (lf 10334978062) (lf 6913040425) (lf 6913040425)) (lf 3547567)) (node (node (lf 11142328850567594819598) (lf 963877535526600768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184724396580942) (lf 9150593965840568942644) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 15838576720) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 16174817449) (lf 117661167542358) (lf 16174817449) (lf 16174817449)) (node (lf 12544308438262509879364) (lf 1080973874617516096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 999907975236206606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822122132367603810436) (lf 109964250251288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 1144039662764933220) (lf 16711688377) (lf 16711688377)) (node (lf 8255135771) (lf 16576544776) (lf 8255135771) (lf 8255135771)) (node (lf 70926889607277) (lf 1153052355081388112) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52231030431771) (lf 878300894658461736) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 8265006121918684200988) (lf 4228341791) (lf 4228341791)) (node (lf 1843421) (lf 1153057307447263300) (lf 1843421) (lf 1843421)) (lf 70926889590849)) (node (node (lf 15503532199) (lf 864790093830291508) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 8264979109117012951084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 130851816718356) (lf 16846282987) (lf 16846282987)) (lf 3244315))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 139651399639166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1008922878186094676) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131061) (lf 8707601874500905631764) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 756690508633669660) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 1135043454868357240) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 13153894451) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180221)) (node (node (lf 15100797081) (lf 1035935127954047016) (lf 15100797081) (lf 15100797081)) (node (lf 1441187619047702584) (lf 9150611967044938924060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 13153894408) (lf 6778560549) (lf 6778560549)) (lf 141304358969569)) (node (node (lf 101166412513444) (lf 1135006071473012788) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794255) (lf 9371909854331165917228) (lf 1794255) (lf 1794255)) (node (lf 139104396091597) (lf 120957285662756) (lf 139104396091597) (lf 139104396091597)) (lf 3309867))) (node (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 516119) (lf 1008923973604081750) (lf 516119) (lf 516119)) (node (lf 15101255893) (lf 1144040762612105318) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040562678857908) (lf 8117450188125295378468) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50031738707987) (lf 1080949679992627228) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738221912093) (lf 8855148809891132719132) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701915) (lf 14899142750) (lf 69825498701915) (lf 69825498701915)) (lf 9335178535360133824700)) (node (node (lf 15235063971) (lf 109964250415148) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 900822190659158046) (lf 565315) (lf 565315)) (node (lf 6913024071) (lf 990900775847247880) (lf 6913024071) (lf 6913024071)) (lf 9482770504547611443392)) (node (node (lf 7315365933) (lf 1116994971498381370) (lf 7315365933) (lf 7315365933)) (node (lf 5436465167) (lf 9297996781644673400884) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332567638062) (lf 122058944790596) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3350935))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1080987063388209219) (lf 4362543157) (lf 4362543157)) (node (lf 15101141145) (lf 9298276029010826690656) (lf 15101141145) (lf 15101141145)) (node (lf 2056315) (lf 1153029265336959044) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569883) (lf 109964250300446) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 9150368772665060474908) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 846758101792555028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099733975230)) (node (node (lf 99517145063557) (lf 1144021519279570988) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 1144024267790204968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098341) (lf 13288128526) (lf 8121098341) (lf 8121098341)) (lf 3227913)) (node (node (lf 11745468585) (lf 1026927930309902400) (lf 11745468585) (lf 11745468585)) (node (lf 1728595) (lf 9150666023434607001652) (lf 1728595) (lf 1728595)) (node (lf 70926084202605) (lf 129757136912476) (lf 70926084202605) (lf 70926084202605)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 434227) (lf 125357748478052) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 8412724209487914467392) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 999920069864292366) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309060) (lf 1008889888743620632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 1117019164512288870) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 417806) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 9445804944504986124382) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579287) (lf 109962438205480) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 1080973872201596956) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 1112511167039520838) (lf 15504023779) (lf 15504023779)) (lf 70926621089889)) (node (node (lf 15503581351) (lf 954870335466537012) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 8265006130714777223212) (lf 745551) (lf 745551)) (node (lf 62129722662957) (lf 107762474844186) (lf 62129722662957) (lf 62129722662957)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 101716973625493) (lf 1008922874092453972) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1144030867007455316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 8117450179329202356244) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 837755301926486044) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026797) (lf 1144052853146370172) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 13289021510) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719037)) (node (node (lf 12953297049) (lf 1116999921246863400) (lf 12953297049) (lf 12953297049)) (node (lf 1441222253865320504) (lf 9298239962830412316700) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 125909316706469) (lf 14898937864) (lf 125909316706469) (lf 125909316706469)) (lf 141304224751857)) (node (node (lf 7181131821) (lf 1144021519816441908) (lf 7181131821) (lf 7181131821)) (node (lf 1925315) (lf 9298167914032467279916) (lf 1925315) (lf 1925315)) (node (lf 139104127393965) (lf 140748495257636) (lf 139104127393965) (lf 139104127393965)) (lf 3375413))) (node (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515687) (lf 1080981567642140758) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 8855446078252865290324) (lf 15101255881) (lf 15101255881)) (node (lf 974935) (lf 8191345250811324891172) (lf 974935) (lf 974935))) (node (node (lf 10404369013426501148690) (lf 1134992877333479452) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570810925) (lf 8855193845887406506012) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 15838666860) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 55528357437477) (lf 1008913530458210348) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 9298167906335885885470) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 140746078945288) (lf 131407143297191) (lf 131407143297191)) (lf 3195139)) (node (node (lf 15906218149) (lf 1144016569262653498) (lf 15906218149) (lf 15906218149)) (node (lf 7449862223) (lf 954873084245606452) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 13288210502) (lf 140203773485231) (lf 140203773485231)) (lf 3473729))) (node (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543145) (lf 1135030260728823904) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 9150621013826612281444) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 9445723865418042146884) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861595) (lf 1008913529518686238) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 8264952078723155656732) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 98416223453204) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841401)) (node (node (lf 125906229436549) (lf 954858787842981934) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 9150611973642008690728) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068073512) (lf 15838576654) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3244303)) (node (node (lf 1433769) (lf 1080969471201927232) (lf 1433769) (lf 1433769)) (node (lf 14430150867) (lf 8855301948771138011194) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 130856782774366) (lf 70926084202577) (lf 70926084202577)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 1482931) (lf 131954818244720) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 9371954901322555981888) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 1080947482781679640) (lf 5838725143) (lf 5838725143)) (node (lf 8254873627) (lf 1117024658312331376) (lf 8254873627) (lf 8254873627)) (node (lf 14698569883) (lf 12013699092) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658419772)) (node (node (lf 14966841503) (lf 954870334661230632) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 9298113862040845713436) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 130853897093200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 116061638510497148659695712)) (node (node (lf 22542605918217) (lf 1026919680415924276) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 1008916279237279788) (lf 876635) (lf 876635)) (node (lf 13429788193594314407980) (lf 122056126218266) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 1080980468130512980) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134423) (lf 1117015866312949856) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 990873288056635412) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 109961632899100) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 9371720692151699734552) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344076) (lf 974928) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527069)) (node (node (lf 15101075613) (lf 1144021519011135528) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 9372080982320913285148) (lf 12953559225) (lf 12953559225)) (node (lf 134705543946405) (lf 81365202747400) (lf 134705543946405) (lf 134705543946405)) (lf 141304224686273)) (node (node (lf 1342104577880981538) (lf 109964250529850) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8634058124478226382986) (lf 9372026947921477763116) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368015970476) (lf 120958896275516) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359031))) (node (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466535) (lf 1135024763170685014) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 9372081013107238862932) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 8117459208518689669180) (lf 2023639) (lf 2023639))) (node (node (lf 6862900449933387776138) (lf 1144021518205829148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472891) (lf 7084324429206577840156) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 15972884590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358887647)) (node (node (lf 10773348923201055662114) (lf 1080958477897957420) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1613893) (lf 900818892795314216) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 1071978764487606280) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326211)) (node (node (lf 1433647) (lf 109964250579008) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1135017069340753972) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 130855172161606) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195205))) (node (node (node (lf 99516071190675) (lf 711652313336627224) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 1035953271707844708) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 9298276037806919712880) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599003) (lf 990900775847329862) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 7084387479601361141788) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585337444088922204) (lf 882803943590625306) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70927023808625)) (node (node (lf 8412526037914533249156) (lf 1080959577409585198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 6862999537914772619308) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 90169885884436) (lf 893035) (lf 893035)) (lf 3391763)) (node (node (lf 1974447) (lf 1135012668542779456) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 1135017069743407162) (lf 14430134419) (lf 14430134419)) (node (lf 8657969233) (lf 140753461313646) (lf 8657969233) (lf 8657969233)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p30432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c79785db147e1c1c525424f813a096412a82710cae013c31c807913b6093c284812111da0c2c44ac271042e069c0d18eb70465152e3b487bf04a1093e04e825904aa195c02780bb1a7e350c3c1876910263a94265810d024223b2126c24d08b224f2126c659121619b42a5824f049a0a2414a828f04da2484233845b146a26644f288950c7201e448e82b514ab08c4529c7b90ec21f4c19749218cb2242c336854b1242284432c866d052a11dc147825904aa294c32c866d051e276c32c866d04aa1c2452a82951119295604d8a2f0cf61bbc27388ec94a7013c77c809b14a627fc48087090242139c55b4a538e2a276a527ca470e2a27824bcc9af0e2a263a485c6411216008c32080110c7a05fc31f863b0f8a0eec1d5802112f2116c22c845f097e024c5088a09149e056450b4a4f911a01e471684a51451283645586fb114d275e01180190dda1bbc2ea85d108863c3a4bcc63d0c76184432c87c514a6297c49e8a4f0e2a1c4437d89e514ae298c18e85670dda174452a493d88da28322a5c54b08ce24862298a0c8a9724842a58a3508b62822490c2891217266422d89928a9700840088289052a024c14787c5004618e42a58655124201e4485845b08b2322c0d389db142233b438e81790416287a485c21704da279449e891c91071ee43b087850171152e147825704aa1f14485888313ca24742a5818712f207b42e985db14ae1c1c5314883851e116c44189da926b151c2a085ad02f1220e22d84590f8a242c441892100f218e413682570cb224d430d855b14221c7438a897b0cf61744551497b8e2a1c244e28681156d242e441890a926b0954129804f056211643e28883124201e431c826d04ae24d44e28a7b138e1c1c2a58a6d030e25ec2e981ec938b085c38489d7127b02e415a878904621d943dd493584aa094c02782b108b6116432c87c50dda17442ed8a110e3a272c4bf81870a95248614a828f04aa1964444889d112a116444dc8971df21c74384889f115619ec2e886ec91070624441854b1136247612a8253009e271415886870d02298c37e8a5e9217295422d8a1a91c31424274489b84aa094c027845b08b228444de870905621a1c5174883851e279422d89da8a9718e410b82950cd20a3c13683ab004a004418382b504a21efc3b487b7046208bc03c815102aa056444a88831136116c22c836d1df216d42a547c5809e24d432c8f2712623cb44928ebd12263bec384863b127a19b433d825304aa09b414a82890dde1bb41588881121a132c2ea85d11222085c485892d060e19540c587c51242114c273891d11c201e404d8eb5817220661288eb50f051f1632a809d04a21f143b288191d4a247423389169d7b3cb44928f2712621964027802300320a3c33686110c2a189c31e863b0c7e19044948939123a243437d8217127a0c7437786ed0562132c2ea85d1122224b40cd86750caa14541358099088624841f88ebd1d493cb6793893108e2118c22c8881123a248404e8f2c9e5f065c2e9855e9e5b051c099813d0416244c47088af120e09e41858f2b80ee3ca616780b9065e1e1c42e87d49e4f196479389250a123ca4489828f0cda184431d834912721be449e4f298cb21c4c3838939127a18ec33d866d04aa1bba793c6590e3a1c444898939051e3c9631d866c9e473c6c3774f218c3e09aa78fc0210032110c08e80b29e3b19ec3124f1b87760ecc09684ea9e331f441974d49809e34fc6a4810d1a853c5e32d83270dde1bc430f81e904d53c5678a871d0e2227fa78ac9e90e2629da789c67b0d8e07643654f1193f61c745394f0f833609aa786c71514d93c2e3b287889e132abc77889ce9e0f139c0904f0588ba11bc781ca7307760ecc4fd8edb0e2a196c7814ea184423a82781caaf0cf61bac376832909d53c06110865b0d0e18924acc95902ae05544cf495992b205644a04eff93da055c4a44efd843e0902122c21f04893bee49c89130e2a249277cc897114e1c544444ea18d0e3a8277bc86f10253bd633d86ec9de705340cd46d18da218443664ef184421a041574eef8c36150a776c22105513bae32286ce9dd30c2419bc33704a23b9e75a87d09dcb19740c9851d0ab515162a286130a953b8e60f8c6d0e3231c2770c25504c606ba63fcc2318fe1bf46404edf820610b426047358c9215021a4c735063a1bba19ec349067a09aa419c44107111d763ae88328fc320e43dac8570fc1079e0f382510f6a3b7642e87c287170d641c54edb956629cc38489fa9db3063c2af4ed7832e145c2ad495d92ba15b44834ed590c61e9a769c34f0a520d92768c5290b393b3e42388209d9b0d3c29883649d97069c02447af8eba1eba764c34f06ca058c763c7e50f4720a43d14ec5893218923d4c8650f513b0e02a8eab9d561ea2760c49d077d3afe01e80489d7b183c40a8ebb90d221423f4c8630fd13ae63cf88650ed93ade12887b71d6b21bc3df4eb3807e0152751c3290cf63a8a758c8630ee53abe431878a9d5b1e34755c8650ee91e8642b87a09d5314ac2ce4ea7894a18cc350482f906220ba752c3f1086d3a8e32d84e50e521bba750c32305613a7e1918687055931f60b3817300592df60cb856096f72df463e857116f52df62b1856716f93a762b18c509d37063c2ad40a7889a029c23f4e9984de085c0ad82c9045d) (ReplayFast.packedGroup 6 0x290c3e289c1094e29cc23784571146296c13e8077013a02e43c187870ed21d8c40987d5135d270605d8a25049a290c10f802300322704451846f050e117406089c5025a3c147888edb153e196c19485d10baa3c3a4e2ca5b14e60eec1d988fd09d613546f649c180ee36224d7c27d094e12ac5398aaf08ae051c099864714b627ec47e8657013a0c2c75284db156619ec36582b3065d267e42e8786849b02ec12684611449264e18c82a8849b02ec126897994b625de2288a2491db013c0578f06849b02ec476824d153d23b6539864d043e1c443828f11155e2acc14182eb0cf6090c21186ca849b02ec109824c912b16a42d8817c849b10cc539864d13f63b6c7818715155e0934451888d88d22892126c5d10cf610cc1d9802500320e3c05a847d0726180c20f86c6817702ec127824d08ce264a126c24f0176093432c87c5111a266c44a863d0cda0a3c4c789790e3a1c244d289b30b5219ec363889b0d912256127899b0866009401083bb080619641de8023133e2254336825304aa0a3c4c789790e3a1c244d289b30cf6189437685d10a3d225632c86110c7625e44d787110df626944d9831d0dda17442b389a2911b093c2368992901b196431e889104ae19b2127c6590c820a2433640bb849a10cc32c87c507660eac0128023004200640088227017619b4309863d0c7e0dcc0bf824f08e211b404983891412285c0ac888d00f238ac2b885670a52287c50d8e2f0c061562127c023044e004432c80bb0cda18f40bf863f0c76189c30887c5049a093c4068895148e28ec38886fb147e292c18e86ed0ba2159c51e48958f8a093432c80bb0cda189c31e863b0c7e008c113801102fe203412786150c2210cc00c889515121c4437d8a81151a0c7437686ef0ba2175478d819b1e3e09aa44ac3ab077612fc2198659112a11cc51486fb145e0c74791489582b209c411380210022024c44a88a7141a0c743768711113e159c2e8889c912b085c32b809d00f208cc71687b709f21da44bb480d87560eec25f802500220dcc1388227042e195c0108a3714ca29dc1f88159142211cc049889700f208cc7168e2b0f6e1a44291884e849f09c410b824f101a28dc5328a7702b20b3411787b90ec21e1450884731df2027443fc0790171203612782710e2a293c5448159101a3be42398a28901b085c04e8079110608ca127c3ab077612fc0088227004227844f489ed13fe056425289db08e6024c77c80791c5902ee3e28271044e093432b8659004200441298255051e19a414a824f08da119c04980bb101a27844f488890c7201e404e887f137223b450188950cf61bbc2658ea51333204c3b4897b8f0602e244ac9e10c7227a41dd83ab009e12fc4ff84a51c4a0a7444a48ed8cae0c4444a487f809e0ac4340868713fe1bec501480d8866009401083bb08060954129865710fe02744068a370c7201e44bd861b11da271c3408f0114ee1bf453d48ed8c72195c476497b809e0ac44e388ed860e2252427c769109e183a406c09d04ae095412982710cae10cc027871d0e12203447682b112f628fc52585d1146925ee04e86570c7201e405c89c50f061bbc3b484cb12ef204c75248ed813a195c30d89770aba0fc403c8375017210e477b8782901b1c2401280210776100c13888ed0c3625dc31c8079101a3c044bd4977949e19ec525480d8e2a09c410b863900f202e44e287830cf61da454c89d30f7e062440648ed8766009438480210776100c13883bd009e008c15886250a3e23b427586ef133123b638a822711da274c52783070c7201e444a48ed87760eac47686cb024a1302476c89b0d8e16d409282f891370eec1d588ec90ff009401083bb08060ef41d580231df2225c44d89c081770934219802500420eec1278467080611b414a8669051e094c3e282710cb20ef41d983ab0046006443f838f12ee02ec77c889713831c74384889f115619ec312851f0b521b1c36488ed820a130205dc25704aa094c13882170cae013c04e80bb146e23b45278709017a292c3c1867b0ed20ac43df89c1101b0c1c12840bb813a085c32b804f07e218e403c80bb0f061e143b4876110261ee44068ea50462104415982b509f23bb44e349778cae27844f4888907e218e403c809d01761e0c3c287690ec2204c4068ea509f2104243fc24f08ce11b414a8669051e095c3e28227049a19644bb887e94ab24843c24999949618e403c89c492ef008c00888910a2e0e442a3854102f216d42d68f1515463c344fa487f8866009401083bb08060044113809304b20954129802302fe21fc4bb889b133228d42aa85d10c4a19ec78a8f0d154528d612b82550dda186c2ad499987760ecc02784e9024228d43848a37133223d251aca4b1206266603c8d4892ef00941d58011123b0dcc1c9487f80420044113809313c222244f6807902b23512127c295051e0954129824d0cae19643e2824f08c6223404e887e9123145c2ae487f84e2085c02789db14221c5438e87091452287c517867b05621bb44de85d1060e0ad450d818904a23b9c197487b90de1f42127c24d0866004414a828f0f8a09c41138021012611dc12788891122247443f830b0c72085c09e887b059601ec52a493d8fa6248643487b8923b096412a804f0a120482127c24f1411242e34386ee91db06240c38a3d12ee)) (q (ReplayFast.packedGroup 6 0x23b4480478791fa02ec38b8627017a013c01180110cf622c44af82ed0f7e1b443c386cb0212272c2da8647119a05fc54089a5057e05646d348b191fa0c7432d867b0dda189c05e80bb0cc2174445884790c8a1b2c176895c916323f418e865b0cf61bb42e88627017a02ec47688e31162251632289418c061b1a471c31d0cb6087c14189d691630084008809311621b442d8895c9163013c17782df05da2544458894511c6250403d84a70196389247ec0bb0e361c0438b8627017a1984126894913ea280c2d8867b0d9a1b1c17b864508f223b40a446278176189c44688fd12cb280c38d8a7a91fb02ec313824d017a19844b2892513d21c64536857311fa2844532847906ce24724bcc7d510b7217442d49658176093433d87170e3627d449ac9131223196c2b6857313e227b4486c5d10a2e156c13186ec8c4f02ec05e83410c4d23f632d856d0ae628445348a650ba2145c1bf855891eb23d453d86f714ed23d63868701156d226e01180190ba217540cd4895912a29b43868aa2912b1c2c38b8a768f0b15b44d146278392189c38b870d0e02084c3c247878042004433d86cb0c8a191c0494785877a0eac5548aa30da219ec2de87638c861b2a3b0ca6d0dfe29ea313c9250aea084c53640bd87760eac31384c1020602f2116c7170e022aa4104896c817b02ec31383ab077612fc26080bd05de04ec116889512a908b601180110e3608b44a486470c861afc0bf81dc85df0bbc17b8786817b02ec330862708f20eac1dd84c1017a04ec44640bd809e0eac1dd84bf11363bc426086510ec2249444b8a7b138e09fc476821911ea026c187876313d20adc05e476387560eec09d84c08ec31c5c38d87610cf604ec5014761809e3bc40e4802300221d8c35f813b13ea16a40be8761048f087c1234763809e3bc436486470c8604ec3b0c1c9004600440bc89e1122622244dc898f1dfe01e415e8e288c4f02ec211841f08421d8c08286270d620d040a4888d0f0a1c5c38d891313ea280c32d83290dda17443b047858176223449289e914f61c6432d832914da1bb42e88784911b1c0438189e88f7f013c11089928ec7223447e87c5009e0cec77689350e2e1c043b181a105391d8e3e284bd0f7e22044578911121a0b0c3b147bf8392008c00887c502f225943df8da705aa0b0c4c547bf839205544ac89a50f7e26ca4bbc67b0d91259610988cc926b0724011801102f2249444b89c71336055415e8e29034201d425e88c691fb093425e814911fa27a438c870314da29ec32d867b06521b2430186ec91fb1c5c380871b1406244c4fa867b0d9216a42b989ec911b22344aa8207112b27a438c820b14d9223638b822d040e084c4af47c5843e0a0c121422d845a1c5c380871b140625244fa867b0b621b223dfc67b0b521b223dcc2eb05e61e1e4a4871b12a91e162b68a688ec315b44f8462787760eac262824d053a0ba40d0429d924a1c3449c424d845a29dc38789e8845b1c3438d89fe834315d42b6857303421c345328a6d0f0e29a20d0caa315121e1c54c40bb8f8a02ec12689ab0c4e068409a850f14e6228c1168079148612f414e422d8a1e29cc116829d955e1c5409d89fa845b228c082850f04e2085c02784bd1de2290c23c89cf0c7226bc47e809b01721e143b087b9046208cc15e815102b2259454285b503b9068631387c5017609344d5827107760eac46989350a1e1304262888d114601d40d088950f721d843c280b9013a25e20d0c9ab00ea09c410b804f1de2273c15f8cef1c3e0a74512845114b6027405c87830f0a1da43b087bf0f7209440d0822c911b189c1d583bb0a1e130405d888c926b0084008842301291e1e28b8023002224d2313c0bb0f0e189c22e8a24923b190c2d485410c361b1a313c78701761f14126862714e60ecc1d58025003200440a089fb1e223b6c7818715153e2abc2e8867b071e223423a89770d8e190c48e49778756009400885a912391e1e05d87c5049a189c3c388d312ee11e409d8a7313f63c4476d8f030e2a2a7c2e88aaf152a19ec32286c70b52159c542497781761f1412686270f0e234c4518a731356013c0108011135e23f4504813b13f61c541858aaf0cf625dc08486cb0852024a4bbc271042e0acc17b896502aa0cbc3e987610f7208b403c89771485282609d8eda935f049c4d74787914626ac13880e900ea1e1c44a87b90ec21e1405c809d0136296c47e8131135f3b6c476c32911d922561598271042e08b411881550c6a259455782ed1e22082c54f4627935609c410b813d11a6050c45180750f0e0acc44a87850ec21ee4116823102a205540ac86270c6a25945428aaf0b6a3bbc363489581720274512845714b51e1e46989ab009e1e1c16c82bf1e111e1e46989ab00420044451808d0ec701d46c0424d8176013c4d788d31412093408482f505d22abc4fd8715027a29ca126ca09017626bc469824d043e0eec1d580230022143c08284bf0c8e090c12382831e223b6c54f867b112a1b2205ec32f0fa21f543b487630f7e1e1c12881a30179282605d89af11a6040c05d89af11a6040409e813b1411283632386ca941329cc4fd8edb0e2a2abc4e9c6470cf61b2a4e2c81b065e1f663b387d8935f0934010801101d226bc4e0c0c5011d26be074824d07760eac4d7850f098126be05d8a25049a) (ReplayFast.packedGroup 6 0x240e30285e492031b7c27748fd8d561adc31248f98cd611f247ac0c5084e023a479c0c5084e018c018808e91db0894111802c907b20a441e859e91d31d442ea874a91c700c41e0842d06d92376414883c89e300cc1b844ed89e20ebc27648d787620ee427548cb8cb60c8c48546ef8cb61bba042c21f010a0a1c12142a984420aa2313c62713f62abc3898a9e8ee71dcc431876a918f013c12cc25904aa048245dc50509891ff63fe83a091631f7c40048ab8a1e1312154c32105511dbe42b876e914f219441b40bd8dea02f2150c21901960a82437c219054121b6437886c913f24f4198489d8916043406848918eea1f7e43287de90f31fa441a47c98fc20d923c4c35107aa00fc1bc80530f0b1fb442b87768ed3209443187fe8ecb01e4118475590de1f2233cc30705760cca176c17105f102f605d8211017909060c7855c817b02f405d83bd07561e140a389f50482118c32284b708c22a7c3818aa90cf61b2c36382ed05ee16f4284867b0cb61bbc3b4825d04c62242176c465113e051c4fa8ea311f20bb44e583070c8a12dc33d86cb05661b1c32d8463153e0a041de83ab119a032c3aa85090dde19e412a8075134a0a7417987648eab191425b867b0d8e1b2c32d8465077a0eac01080110832023410f82f30c4a16f428b85090ed1090605e850f0f0a28fc05e814713ea013c3aa8241021204a409c82b305ea23e444f89a504f2026c31c8079110509063aa80bb017a0ef41d58021002204e408080930da2087c1428647048205ac3b2c1710b791d563c288cd147e02f40a389f5009e2274451875513960884778868105c20acc15889a5060a09bc31c8a5304611d5605e8785147e2274284814713ea0c1c15c88a7113e09e433c80cb026623e233cc21910f213d40278e271c46380471283cb09060fac3ff81330eaa23e43f98111074202e433c878905421d943e648a788de287a451c0210022270244ec0770286227a3c2c0bd028e1e123dfc8d30dfe23723c2c785017a02ec3c389fb0dfe280c3df86430ade27b243dc09f07e210e23dfc9db0a12118401280210776115c201889c8f0b02f405d83bb004a008438c87bf0cb619ec1768785139e0c1c453846108de115c52188a314b6100c13c809d0cae0fc428486ef0ed2098c44e86130c8e15744d58375056a271421c481390f6204a44ec65b0cf60ef41d586ef0ed2097431285170a1e19ec44e86c6914f196c3c28a24913b3c4c2de48918766009400c85171122189421e83888ed319ec32d83bd07661da244dc0751107220c11847bf8e0e1c6405d8787156502f605d87bf017a1e1c33648978cb23c9244aca9f15661c14539488d888213aa444c4150c49220632185a90d8d1efe10880ba8f7b040c26047878cb21e161498f248ed31bbc3668761864e178a336c66d14da2a7c38d89f48cdb3c44336871713d119b638c871b14d911763b087170e022aa2146c659052619b20fec6590cd904b6062808c817b083405dc12d0ed202ec05e81fd0cf60a3449289e90e3229b432d856d0ae629a44868a64853b191c122428d81761c6c05e8769025a07f438b89f50cf624d2126c11504a23b743cc41fd911a259205ec141017906860788d9c825b1da405e80bb049a0a7444a88f5051a196c18e845d018204b43c281fd04d6087c0d041fd8ed202ec44a88f5017a093418e812d03fa196c1dd83b3004600640cd889b0de21bb4275861b0882156222ec31d0cb60a34060845d1e361bbc378861f113609aa22ec3ab004a004422a845d06d91e1632d83bb0766184430a86ef13ae13aa176c32305d91d9e3b387bc8463085c1184769828602f2366c65b0cf61baa177c8bb0e322332116c21f05d60a0c3238242817b08b405e42098aea287a05ec2ef017a02ec36687190e062aa445582090f0a292a104c27b145e04cc09e8457120623741058209061601dc794896c8d9b02f417780bb0ca2280c44482810d9a27843c389db0f0604cc22b876911d22794104881309b63a923dcc65d11211e162308a2e8d9b11844ed42ef817a143c05d80bd05de1b34284867b0cb60d243778323064e1e14489871912611e163c286430d8e16d43df871913961ee44bf47bf8aea27d23c2c5750ae62a02366c67b0cb614241a486ef0dd60c8c2e887bf0a1e251401080111282191c32180930d9a24b42b289288d9b008c32380110c8605fc3c288810d9a04f410582f89103190c323804f0b621b044ac8109110201d46bf48818ada232a177c22d05dd1efe440856d11391ee60d9895e85df02ec17786278c4e1c3c38589f48c4f2a8c38c89fe85df02f405d820b0c4e0bbc49c88a70f7e27fc13f8a2903fe11844c28a47027a0c2479588d685df02f405d870f05dd1e1e4ed846108ae27844f2813d013a02e403b88ba85df244c32d89110ada186c4f885d10ab6098c177462792921c3c4b442ef8a121bc2176c04f04421a1c158422d828e02f2104c09d013623ca05ec0bb017a189c116895505da082412642ed92aa0bb444b892500460084008867b040e27a438c8a6d0b621b3436387b905de190c4cd88c7011a05fc532807502b235fa176c8f514f61bfc44682ed14d908b631380bd01761c5c38688fd11621e1c11648b19272241c49882ed85da16c4368478791fa02ec38686270f0e25a4104c20911291efe04e809b14be))) (q (q (ReplayFast.packedGroup 6 0x12b279bc58714053cd61ec810d00ad3cce2c58f318b121892797c64b048d3cb60bc817d0a76090a795c37903be15342f14a738b06052c5394f29938e18942c583be9e4f14841b24f2586ae0f0c1df4f238b061f0a78fc7b90bc53c6e017808e9e2b10f42014f13833a0122788c34b068e225a4d9c3c313653b9e1ec8ee69e1f10f4786c06508053c26013817c936714f44d949ed93da090a783c3d50aa2079404bc3790f0a28ea048c09700260242782c1a71c5e282650480489df30f1429d85351df13c0e35686249dff127c3124efb878a16e44dcc6bf0d5a271c4dc86249df3271c26284c10d5a222277ac31f0fb538a62c381d71c5123d601888f49dcf043402949f5806614f44fa4edf86de0db41df85330a720fe424d86249dbb0f1476dc6b90b713b66205836296fb2df402a4ed7806614f41b94ec186461a1c3794ebd8a2e156a75dc7250d9521de1ed8876948f0f4c5234eb387460ec42de4ea5884e0dca74fc5871c513a7624587fd0f2a034274dc58b0b123a6620b84250c4939761bc8ebf0ace0d9272dc44b0165392e22280b29c5f14bc1b24e298c0616f2713c6450d95388e55b8d449c031d7c3f34d498dbe13a26a2c05d01da0342056c26b015302a4056802c9a873ac40294d3f8f2233be3bc805299db046407287db1155322e02c8b7d9d5607022cac6490861164e20585950b26297e259882114bd2ade3c58a5e9567052c0e04aaf8fba121c3bf4aa987c23b02551c1df00a9214e1dc8852953f11041c34a998eea015254ac57f02961d7c3fe4a8d8afe1f0a544ca0906c92a160e087b10ff92a062b8804894f703d451e4a778a1213aa539c1e5038129b624187fc94d3053401640d3890e034a20ec41d0c49219e07a886694cb14dc29f862494c712744294a5f88160d8252dc63d0a2e150a508c02f1421293e7578487149e034252bceaf090e0354527c0090efd292e2438968948f15441bc4a4386f2173442487ee947f00dc0234a3d80c603824a4c3c1006210b41b94939823a09aa488c57f0efd240601b8052818702fc061826a90f70f7c1c44877806e079402a4869806e0152433c063011d219624984950a6e1892431c68706460aaa42ec10d113a00040294857804e0232053c65f014d21561e483e890a70f84480485187c22522426c65710f520ce1ee883286c70d3c1b14361869e0d821b2c34f06c910de32b84369083195c75246658ca2199221cc65708711b6632986d88daf194c36b437986a20de2418c5651d3908be10b822e8467085c119437786a20dda3edc22112711f3e1f089108f371f6c3cd425190ba09423afc7cf0ebd1ec63e787b08f4b1f3c3d247958f9e1e523bec7cf0ef91f0e43287c2801b2194006479f90ca1e7a407c831101d1e5e41887968f6721343d9482990d2214202fc86900bd209643488668ff720a443b475990ae1d623f6c8570fd91dfe431877e8ea7218c3a947f990c621023fbc8631049183e42a860e8feb214c30743a18ff20e823f9c7f707411f0e3fa83a08f831fec1d0477f8fe60e82128c7c304a11d5e3e0825080bf1dfc02f400d8eae00323afc75f00191d6e3ad800c8eb31d6400647538ea600323e4c34f0f9128ee1ea8eb2848319741204a378cb63bd2278c35709e10d2632d8348946b197476b4a2f8cba3b62071c04f01c5037e02780de81cb013c07240e7809e039a1c7c359071d0e1e1ac83868dd7196c37542b184420ac2157c221055d1bce32d86f28ddb196c37640e1809e0382201c35b08050db61ab836c8de3196c378406d844a01b2121c21f0485157632e855c945319745be45618cba15822acc65d0ab1285e31b8e989217197474d455b8cba156a2afc65d0abd0e361ac838c87130d641c4451f86ba147a1b5c35706d50dce1ab837286e30d5c1b8436f86ae0dba226c65f089910ae1ab842a8c33186448548478e6e1e1a05dc6f50175209e42388268337155c0cd4a1184d6030c11b808c94131f7c3b6442b80660f04215853f06e5244e287891294070f7c1df49c7892a271a471c3590722238a489c3c1122527fe2488505111b0f7444649fb87460ebc2604849905221224fac3c106ae107c1b949f18daa173a4f6c02f02f927a62be85ce93cb0f84248850509d527863f0859c8ee31f3c3b849db89f60faa4ebc3570782107c019836c939f141c3a7418384a2183c75d87c082f7060c00a817a938f124c31247c784a21f6c3e3478d90ca1e324e2c027012526e61ad83be93670d5c019836e935f396c34a8e5c9357088474f49a593d6281c38089fc872b0e5c1ca840b09660d8c410c821108e1f8a4d1cded01de367a4cdc6850ddd264e34e859e92cb232c2f247a792ca1e9a156c2210559263e1fb862490a32144307498b81aa001c0e249858536392a4bfc01d02f925b640f8800906f20dc43288008f031db443287808f933b4429487c892d3017406a478b8f16259643187dc902f217440b42ab84420aaa45dc4911175257e28684c492bb1894776868a92b3163c2c6862492ab00a41df4951816a023a480c50b1201252637484ee928b1b7c2f2494187823b7a49cc681055524d61ae8624926313e4258492d885a023a494ced51069249620284b29227107c260481f90ca207a488c4910dbe140c277490d8cbe196c274490b84be188c2ad4907826a11fa3c8c8470f21) (ReplayFast.packedGroup 6 0xa6c07780d4a143019c08b80e0a13f08e40bc50758b0641d284ec53b0a6a189284dc4f707960faa84cc3cd079639ea7ddc3a71f75425e10c830f0f8d42562aa838a9cbb20043ff88030fbe1fa43b78e5c92ab013c25082a512a90dde1ea8376a1270f341f4502da05a3b4a795c03f1d621fa47958054a12305f40bd814f047618921d0c57f039e0a6c1d087c10f221ebc06a908f800e3ff21bbc7e91d6200fc1bb805308664032782c0371e0916961e283b90b4a131a1bcc03d06f1423629985392117271c25f50878a52421a844c363104212b2843c7e511ba166a842ceb71fd5420e035840290670d641c88832a1030d64419507f867e085283ec6bb0b7541ee2488f9d878a3e7243fc27310fd41e604f8840a0ef09d43324f4580823d1283ac6d50b9541ce05a8478a0e312441ee84e89d6b01540298049008e026c189818704fa3ad2837c037079e031e0638046a0db029c23a506b804e005404949c5805e27140c04b8f91962e3a208c3f10821280e40283e68a2b0d6450141838a2a060a834c5ff07d925564aa80e486d70e441b550679daa06fa832c3c106e53d0e0728f4301c1418e1ea8376a0c30f3c1f346b58d7e1ad46fe505f892e29ea82ec10d1201416e36286c30a8141663168664a0af12dc32286c6a0ab1394829c3290de11946328828101360942828ca6500660dca827c2cf05aa0b0c5e34b7f96fe40a456d82b515bd40a65bf82b9057e2e025b6d02916da15a45b4504d83ae3f626a1c0371a8601225a7c10d05362d3a5c4cccd197a410c64c83cb00a52dfe56e8b7f05962e22821cca1199a043464c4b938442087c8214121820a0bfa052c0a517362e1c15a8b92814b02945c482c11701029615d82cd16fd028e051812081430294050802ca097040c2168031012941261b288b107cd411e1e78054a08b041435e84c2a08704141a286bd05f921767578eb107b22172820c6011fb140fe6b3805d1ac940f6055802ca0770ee41d7865d0cb617a2028c03700a140e63b3860ea06f134c420482b90da20aa81ac1871dd140ce1e78056a06300fc1ea8058987330e45b2857118792ffe16c82bf17fd40be1e783e8a05b22c41f4502b87720e9c30085b8966315b459850298aea15ac626502787720ebc812c65d0cb6177a811c0370091408601b8fdca03f00bc046501d80c2023280dcbfd162e032c5a950199e6a405e756889c9f1b00bc048808f043e3e3280ad015202e311c2b98c50a02f15c42ba8c48a02b2dac5b6856f16cd404e009800f01654046226837f08fd403e2be83cd0efd240e36f8902a01b042c275500b890e12c2804c48307961f0a803c4530711132601f83788987130c1d384c8a00b1b5426f4291852206ba1bbc03f06ed400e24e811b09d535162438d44a00320842574ced99da03827ffc7ff07cd3ff62bf81c49ff700f41bb4ff991620d8a2e1c24f02f116ee2dd83a90b853fde0cb855a9feb12740714191805a23b40c8826a9fe719f433f83be9e8f00c41c88f469fe30c5436b4fef801e00740c0486f8cf61ca436346778cee21ba7f6c6710dad3fae3198279059a1d927f4c6fd1fcf0c341994fe586160cca7f1c2f501091da604d887e89bb0f2c1f2876909b93f86387827b0cca25e41994fdf9da61f243da839910060fa27eec3cf07d23f6e7d580549fb3161c2df4fd78cf61bba498c48312613e46086848b1f22014a7eac4911fa70f841df4fd1938e1ab425f4fcf879a17d41f44fcd807a3f2e52385f51f933e5c42a4fc786521bca7e2c4fd0bee0f927e1c4031e613e762868f9c9f831a3425f4fbf8af61a342df4fbd8efe20d42cf4f739ee628f27ddc3b90b793ee607c849709813ede1dc84c09f6b140c6a44fb381d212c2217c41508423cca20ec42f0839031e7d183e68183031c060826a9a930f846a44d439a861daa7d8c3a11d9e12b27d7c0f5023628f2798c5c30b7a19f47984fad9a861ffa7d5c77d10113ea62438fa78efe1ffa41fc1cd0bf615fc295859d1f1e1e963d2883e9f4b17ec79d88551f471dc4404405f801a017c3ab4fa18dbe13b27cfc05b00193e7635c84be9f371f6c0734f998a7a075c1b98e9b0b793e5e3f688029f2b121c3e14e9d80ba3a727c9c5870bc925463ee89509f231df43fe4f8f8296057a7c6c06104d53e2e1b287e50fce1e8c3b8815f00060122156c68105593e2675c815e9d8f3b1c0af4f878fbe0d927c2c5170c493e0e24d84991ed93e0601f83d500a53dfe222838892a30d8c023840512a13df612784789ec7109c7b141c18afe070279fc0e51e7e03827bdced90fba3ac40f28a3a8f4f1e9c1b24f79829600327bbc4c50982191433e86249eeb1a1c19186ec9ee70c840724ec383ca3b0c5394f718b061732645c1e519153dbe250849f1edb14cc29c86249ed71dac3f48a469ed317347b3c8490ef53d9620f8f6387220db27b0c501097d3d7e32185429ebb0f5c3bf4f5b88061892143c28704853d6648d8573144d3d5e2488f558a0213027a9c0fd00c603927a8c16900593d3e0d3804c9e9b122c0684f4b8a1a12fa7a4c58303813cf61e18f3c891f00cc1d384a1093e29941b9448d891a123c20887f5901e1fd27a3c3c3084e0db279bc3591e6d3d16021826a9e870c841554f418876100a554c587009e2aa279fc3210fb53cf629e8e289e77069c75f4f3989f2)) (q (ReplayFast.packedGroup 6 0x16728e9ceff01cd47462028ff99ff20fa28e7c7db10c61d328e6c25703d9472e0f586e10bc122262108888a393125c07f84c4a2df08e48b7516b8d7a45aa003c29b000d471e289874ca2db03e48b651c581ee05228e1c50f0846130a16fc31905be1f6a141c0c50a1e040c2618149050602428d4c0c5084646a2038c071008d47061ae814f005946fe10f80929f43141c7d045818b0212243bf51bd8ae62cb28ddc6430a9120ae36c882b09fd46e62b1876b0fd244328dbc10509853b1e2978ec6a36b17ec3e44e23890e388a428c50509222142257ced9104212ba7d4c5831f5112be243840b01da12ba8d9c237012146960e689e087cb469440085fb07c946c67ae87fea35f197c32d84eca35b122c54651ab89fa0fb28d4c103011d3ece34e8fb2a34f040411c8090a207120c88190fea34b0d3c54651a38d7a1d428d0c65908f9467e8688090a33b069c7c745a186ca1f842d0519b854609aa8ccc027203d465e18e86f09c4b1064712519588663fea8c9c483151946460ef85e0a31f1f74769518d8bf63f7a8c5c43b0c491a2634482aea313114c3a351878aae0e3a712c0651e81123667e8cfb091a38928c2c14f0a3d1fd6220838e88230fc43fa8410a3071b943455181812a45fe013818080e301c43a9517d843e088c0bf49cf8dbe273a458c855116238ba8bdc0fb01c945e62a88c4a956715fc0e68ab28743121c07783a0a2ef009c0bc51758d2e167a3d2c57f1f1e1e942d05173a01e1ffa8b8c06701cd45be03180fb203d45b624b80e2a2d703fc2615169a2ce130436189c6a2cf13142618421138d3d4e24b8f529ea305dc7a84f0980263c228b2c21f044606028b1c1ad046e05ea789c0351e2625fa8b0c2390202457e1a08302a2bb0e9c1dc85be8b4b0f142dd85a50b81400620590011db11e2e76c878b1a89456e1e683cb1d21456627b84fd1ac1455e32e838ea2ab076485c4f4982963d22794c3c51e51454e1e285b9077212fa1d8c3a3076145461e685f507c9397601e8e5ca29f0f2c8a6c48b0efd3d7624185831eb944d60d691349c93121c2418e48a297089411080e4a29313ec1f351478a2605228a2c06301f600bc11c8094a287192c06282869dff128477f514186c644fe45883eca27b0e9c1dc85c0a277200484d4f1b818a3c6a89cc43d0c4944de00b802b02f144d611a817a9dfb192c77e513385f644c607b82b0a25f184430d8546a25b197c057826aa25714bc88c5129878a1b1408288ba8ff31fe43ff49f187ae27c2893c6430a8d43e687c87fea24b0d9486fc8b121fd434e11c817aa06b09dc81a4f9187b23e4283ac6cd21bd413e1eb9074a053413c814476984e61da27e2c3cd1f89164e1cf85928dc7142c371439b80160e6a72dc0411cb5433613a90d2a08b0c3486644c987aa132233bc51120890c4618886769e8312647a04f6380623d8a531c11b14c5292e0768a4a93c327841b2428385d60a0a7f1c6471fc50ec61d885bea247447c1f450b9878a42e2890c7530ed601224f6c9ed02f5447e4588364a23b125c07c84c4a2371ebc7fe511986ca22c47e75117906a1682802c4f920090876017821ca22b03d408c90e106320522889c64b0a8125463b58950a223200487f47618ec2177a84fc02f213d40b62fd902c901317fc27e83ea843b08e453480c3203d086e1e7834f043a086c01b83e90ebe2022887c4951ed944361e483789ec312447b0510b81ee0a8c08c80dea213046c24e80f701c1441e2fd83e8a20b1e843d55103951a2002880ca8107d143fe1e584f707cd24d61ad8934a1fb0f342f883e8a1f7113c1c350f986a2120c1e8877ea1ef1394377483f834e20fa752c0311d493ebe24e8faea1eb125c07c8912a1e7120c2594a03895e0f2c7678a02a1e3131c09e84be9daf0f0c76b50ef834e42927b2c3c11ec93ae675c815c9d8f3b1c1b250ed9db202e2875c44108ed43a61ec8052a1cf3c9c2de50e589063d72871c5fb10a9179e1ee83e10ab117862f383b10bc1438603180de94d30d640218a688a87151c1e185428887110c275436986d215041e28430a1bf1bc4465831d05fd175e2eb85dd077d1a8633a86a0a1bb18dc11850db8c9a022414350d98846090a86bc46b0119435631a8230a1a718bc1174283850643463238efca0ef18bc83b50bb809e42ea867c3270de1433637e90cb8ce21b62864c71306711b5e18f85e4838707540c040d590da1b5a003ced51d5e070c0df839f000e0352853c3db214d3f863148fe091a714140a448af915e15d4469492d8d7a131244ac011004224b2134c26903d9117622e8894a09b180c82650c7850a192c0b88244a18b0a2412150c38512190477e4f2b87aa3caa860c3bd0756075c2df50bf82960572177c2ef11a542f630386bb0b7d20de41b859ea1770c7c77650b98d8a16fa85bc00500a942d60a58ec89ee321247b846e38dc6047c27750b38c7a0a32858c85506ee1ffa857c6c30c4942b6222855704d541761ec905c953f0f7454f50a7a14e0152838c44120e142ae01f8a46a147121c851496d92da12c2854c3b700593e9e7d383e492ff003c4bf50a78ef621242e74781803a3b941c5407d8a2e1562025c04b0f0201f2852c3cf006e0fa47d180489ed73e8c75f47938612079a1cec03d1ed63afa1cdc39b00120e74851829b0f2607163d781c4a147) (ReplayFast.packedGroup 6 0x64c28e855c846709cc03c823295ff2ce459a870116492bce5bf902915fe2bc415b8af295ff0b2415e8afe960b2c1457b4c71a4f249ec60d870718e149ee382871d185549e638c87170dfe307a936c02f04720602912cdbf1b0203b46ca4b05857a0b54582451f8b12147a803c467200d43a61e286b920812d4e61e8b5309ae3152055c3ff015601b2496c50d12593f2601b90e893171e543d8898a9e4f3f248864ec3880a13c275cc5fb035d33560d785910c3e1854110821f068249bc0ea81050d8e0bea5e5c103018a2f2a068c78d01a106be0d78eb919612f2e2118090835f335475c81ae8b6f075c2a341af8c46185479385470b6e06ba51ec49d0442089493645b7a44a3c9c65381d9039207cc1018207190e32641e780370b6e3b0c66e45b7993200dc30f825d0b0e16dc1e28edd19c628f43778ccd0bc2179427d854d07be418465b87ff16bb1fa42644a3d99c60f842488505195a329c129821f233e02ec64f83bf045626a44ce871d132116de2c38cad0c3e185466285b70b721a343658a3d07c2251251ecc99079e08841128ccd09ee43fc24188010ffe207c75884b100a62e240748a3c8b6f161c30f825d074616dc2f28b5d0dde333428984f717952d7628486df179613f467141af9e4e06bc65392251f7616ec7598c8719320f3c01b8b5d042a077c7a4d10100a92d7630f861504ba087c1a58341028e04c46718f490d962d741e284fb1d3e333437684eea44b3c9c6538603225633720d7cf2704be094c0d74f27843e075c6438f2719ba17d488c852102f606748528c989e4f087c64381d719320f3c9128ce30bfe42941f4819d10023c9c0bd522583ae32641e78c87006e087c880805503be180c111834b042a0674024876d0fbe0d8c1b284050a4248940c08cc5005e3b6464f52778d8a46da93ac807212549ce8778c98980703e460152718b0e0f147ea526f8442087c1a081d505f13ae675c8cd4a4d70884112926a9d733ae464c83cf190e00dc9388ecb0ed63ac402a81df0eda1e7c0d3815107860d5c0f2926f029633747a48cad02ba161c301822b24e63d8c64f52738c46097c13080450aba23b41d985e2a4e349946534eb999320f3c75c803319aa321c653803724de01543bb876f1d9549be129825f03be079466e860303b20d040d782149d7300cc6538031193e32b41158c87193200dc7a4814b034e3ae4765526d8236039a935c0f701bd49a640090e2a4cf052c0b1526583ae088c10f853d0301498e1e28f36a2971b7c283874c8d4318d43504c03892e452a5e5c221043e498c5e58c03056a2fa25e5c221043e0aec1668bcaa4c7088410f8bd117ea0b0460e5261878a3cc435f85baa4bf07446c9500f800a403a8bdc063054a45ea92ec06b14c9496e0198f64a4b3146c2ad5257879a40b2916c43d24594956517807d1dca05f2929c53d07863a9242bc857213d44ee804913aa45b01ac916524f8c0e493a832c60724a13f061e0842b0066419429085370b36271c7e052518a1a1ae41e29153085e16e28d1c343234542be1e290aea21f107c28686070d723e748a98493221d493e35c85baa49b00f4523524b9092413a1cec1a7073921e60e6803d0afa14ac2f68a4710f216727b8cf71100d49262b8815ca48f07346d44bb1928605644ad4b5d970a2d740ac8bb082c708ac0b152458fca1e8c0e68f8ea34b17c4298857d23492fb61158bec9947328c650826aa24f0d741d283b70b7e449c2de5243839636ea7a4c1cb19591e9e3d38f48a4830f341e58df6a47f17fc6ff523d8cbe11e291dc50f18d9472607380e101ee0aaa8bcc5f522f142be36291c88d631ac48574f218c2e3c8256fcadf1dda2dfa56fcadb01ca2b7c3ed82cd15d548e6080823905f148de20d8065011d460611c9180a46b2db46288c4b0ada2daa3dec3c50f7944063ba87771d621f7c3b787ff22020d928c0c02f230148ce77289eca463040436291c2a45f0bc4049522d882a100a8f4c17b1e1247a2915c491111948a60d681ab04d546061b283630a4210148c045a586ca0d8c29084050b49489e1e483e6832b01ac07241918322065413552258d7214448a95223842a488612b825503d9487e0a38214a43b018c07a80e4a2b345646ac84fb1ab9486e013801520d604d404a4f558922040c7aa52198d3224c2875c50921d5485e0ec907ca42b0ee42635213987a1c4c605521180c603d40464fc39f763f0a89fd13f06c9477e290819d23bd483e0ef819d042946462a69190a41b0c742f2520783d2481a8dfc225237d28f608580de81f703ec51e520b85620bea904c21f044605e2903c1eb04d54816017823923be427c013814f0e6a0252901c86d0db13c9e3ef8f26a3cb03d48f2513583aa44d278dc0f500c63c6a900c5310b4147fe08d888ca3fb07944f851fb87b21dfa8fcc24f02fd47de0ea8214a3eb192c14351f382320caa8f8c6b10d86271c3128415087a27ec201801b07112abe5578ed8a3df15f42f6859aa3db120c2565173a2e643f28ccc239233147ae784817b23ce47a617080e4a3cf143c8db519f818a040c211919f238547960318a10a333466484f51e39fae17928f0c0632351477e0ea90d2a3bb196432d874ea15b0f7c3a8874d0cd61b847a28389215a0e2a8edcf45210145860ea9160a3b30f3c81651d7805e219a8eac57d0be2)))) (q (q (q (ReplayFast.packedGroup 6 0x52c54a800d0eb21dd43d58053019a3ff2111c375035e0d5c646862304be088c112855d0bf6326467388ed21520ecc548855119ba178c0ef9021190d339e1ba825f04c20112642cc25190a30b2646cc8d0b2233560d78cbc991b32346538fdf039a3472646cc8d1a3a32f4673860519aa3f7c68fc1cf1959339e66e8d1d197a0f34673902d1961339e7ef81c922c932362f585910c0649940d78c8d1a16347c2c18ce707b6079443b8f6922eb21dc3ba87770fbe1dbc95583649fbf3f7c65e5165806648227efc5eb22ca06bc7ef8cb0a2cb49cc8ba81af0bd6459429091d511ba49d28b2cca7006645f41029164a4e717ac9398c86a2eb45d466e52ab8ace408a904c21124113aae7559046a2eb180c68e85eb0c0a338c65e8c87193220fc1e7857f194e45d41f4517d806645f28bac80119aa229c8ba8caca553077c82344e789ce0ca405786ef0c3a1132067c3130136152a006c7a902962a3400680cf1ff94a9e58c8ad10aea2c5a952cc01166f06cc5e14b3386b60d5c1d284c508612bbe5778b2716662c92577caef16761c4459a4aef8e2e2cda574caef15d10db61b68546a5470c7437752258d0a3b1290acd971b9a03b46c15187849e4052739ce730a56393a865c3dd07253e261e78f88a1530ef48544b0987760ed40164aef961206cc5775079815601b41fd847495b337cc0768d9090570e941db85c0862f19c426b831710550a8618782a095af135c18b90ca917f22fc461802c95a72b4c56c856f15ad2cbe59a8571165d311638686fb167920c64188c449b130e8c1d384ee9347268c6e04c499b8e370427d8dbc967f1c0459f4c05964e2ca437b8b2a977b010c1ef91869723312438586f716712cde3868b3696671c2c5994b1f829a05f20d0c1a124492c0e1d4921495c72b8c58182c5163d0b0e16182db058e2e42161cbbd058630126bec4db20f131e60ba837098ef196432d8746989b31344d78dc2989b1a6434b8e7298932cdc59d86ff167d2cce59d871716512cc61ab854095ab2ccc5988ad50ad22b5a598c57516612cce56c8b350ad62cca5bdc3890f7120c64188c4d0ade312a5bac52116f62dd2623c1cf1b7106860d08d7d01de36220d0c0eb034131166248c450ad2311a5bdc5730ade24ca5bac937154215c45434b7396e62dec63c8b7518ed2da625584a914712d9e5b38b6916d6159c6254b69988e2d9e5b48b670ad631125b3cb6716d3158c2b88b68a54316fc2a0529f9ea23bf2942c3770ed50db62a1836ca01b1a544984517870e0e2428b81990c4a3af4250858f0a292ebe0d390d08eff3ac43bf805309024032523c03f148e17d45d751ff80920de442ac56b10a91fbe2f987ee812f00fc1ea8096a14f079485350d9879e1f743da8eb10fd2200c7dbcf8120c613541f346a382d61a8a341c6830dd53b7e1ee883307223b7c0219259153d3bbe1a78f5c9917144435c84c298eb0ea47db4b798b06322a5bbc6111ddd2dd62b58b7696e72dcc63a8b750aca2de263ac5730ada31d25b9c5750ad215bc5b950d1821a350a817cf811f56489a7aac4231ea93c8e2c383e11e492f3e7918800978f093c23f4baf9f2e40ba5d5c49d11192e6e284849d23fd031e01e80c6970f0ddc5c0c3b91e551a962108f6085ab1a945c082db05aa2f525c0c6a517360b645c046a5859e0b4c1658b868d470a14868418d831a4a12305c6a30c161a925a4c28921b10cde32a827703120cda19cc21f050a09aa19ac7250d99092619c824906692c2e396928895e32bc415e82d705aa2c2a578cb4915e20b6c5e74b49858a0b0c57e4b4585ae0b145e34b4396862eac5a284db17712d0e5d78b4309a62d225d7c4d509ae2eba943c2b705a20b245e74c7f984a31fc9438c26a53b370c0e68da6a2430d4401e9120a51f1014256527b878249ea612c6d31849257e1e2895ea4cb00cc93246a185821a82893c357224d0a0e2118282a04317ec810524b8a6a4a3a7b9c0631ee508ce31c8232a45b127c91652178c0e485a428c11f10a1470e08191c29a3b06bc68e421d82020872848d17d21213e661e18f989eef0ee47bb47efa49a154492587eea5371dbc3da8a8106c9484e9098c40a03301740769018a5330e44062842721d54a5e01880c5084e219a8d8d1b121fd3eb61e780371f5a0f9a94ac03f0dbe0f8404bc5e50bbe077c2a6809692070f8448152938dd20cec19551c78696471a410c365104212c2948c56b22194a3e0a7851f8aaa147a126c6070d7245744af4187862609f40c380b704993e261f48fa3147d317e1c889b298b73e2481140c78792031a60ac5df0ec2266a609c3c91cb930466088c13182a1c4c62f4c138df21c1c6094c1198b6304437e8c5c853b0a7417f528d8f0a418a945c7e920c54a262ea83270dd932169438c7f18534a1c6424c25985231fc9438c2498531bfc38386f9185132163898c84a50f1c643819286984b1bfc37b8c24a50f1c3c6415285864a44b25cccb99177a1bf45df52839b9200fc6b652818a5214bc6d94ead821a35147568f809d6b00dc75a40fd892e03f4260517b894245ea4afc6b912bd494620f92510a7214cc4e38f9ca4ff145c1c54edf86ae003c00c8edea4fb44bc2dc527b885a3d5293cc833001e3d927c2c49909360ee41f086df0c0241042de85df0d663e12814c50906ed2dfe35d90408a3b) (ReplayFast.packedGroup 6 0x266e6608cb522323382379c7050e2e2f022eccbbb177e1c045d943958d5a14d4321865908ce42744e3845b08050cd64f083350cf6196c0bb802f02e6005c00885350a7a169c2d985b50c8616a4290909d0bb21bcc791848119aa127c1fc83951336328419381730b6a16a410a43958d1a1aec35c872b021226ac5798dc11b7206de0d0834f1b7e36546c0839510422adc5578e23081606dc26a8ba69e4714541c946f38cf6196c01780130c321b347e386f31d821aec35c91d3257604240d08ad48bb3196c91290cb077d0cd629e8591257e16cc2ec867b0cb605cc29a85a70c8616a419a909c8bb319ec29a853d0b4e16cc32185910bb21ba436f8f23257f06bc1108d0a8bb3169c2d981730a6a190c2d485d9246a1866392889704aa28da2ecc65b002e004430c85e7244a0efa19ac67b0bb20cd436686f3257648d22ecc02f002e00447e992bf0d761ae439292350bb20efc24f81092583068495352bf8cf63c8c13182550aba225c91a4fd38022003c1ef838907fa3cda791cfd7002e004432d86ed244a3f4a66ac65f0cfe33522afcf2307860dba28dc55d0abe146c37483e10bc945f6049917d218530e661c87b918754af62a381d70a814aee13186e10ab54ae60f5890294870d3c3fe43d387a6290a95bc67b0c761c94364493d897a389a351c7110d4508c652982308ed309bc50b893d0ed14ad634086cea56718f42a052b1930e1c3c4c152af81360c2c2a552ad8c521c34332488384e601d431a82d911054aae17487c490d71cec14746a3894a182a350c09d10fd0c8643586a0855b027464340d981b20c8415642e385e61a8a154c2e305511da618483308c1b027c26a871b0ed209ec3ea885b102e183294dd0b30b754a6620f84c28c1b10dc3068664a5233d141c752758c7e0a3a317c2730c5d221e03d8077110d3b267648611051d21ae435889b90b641da317c62f1135425e04d9096a4e7177c0cb85e4a4df0f0c29e85bc987730f45b2856b187549ae6078c5305762ff292cc6df0c0a352422d874ea48b14742ae835d005948be13592291de6064c0bc522b8bfe0faa7cec6b9078a181c0eb90650b7e457429d8f33082a3e728dac57f039a46d28d0c2c115b5250632f91a0825b4274032812c90cb25244a0842b10c9125624a8ff3098d48266348c6b0e1e30628f3c41f23cd45a61a2914aa2cf459c8b484150d610e1e32f865d070d48063018fd8846301ec11851bf8b4e16cc1df4f03a37e271c1e292371e06131a8bed22f011d3c8e7c18f22a2eb127c84e51658bfe448a88dd0430b7d44462bf81cd0b39431679f8ef09057410c0ed882aa153076c93650698d4e1acc49a504b8ae627f2821c6af0d8224d279cc4830d2a3ce281ec647048520862df85bd0d1a14844104f8f8a5e3e3a80dc8010ffe1f0c75884d100a53f865cf8bd90592302a7efc3091fc13c3e9258f0f0c493efe40f87c31f7e12c27d9c48323f52e0601e92910091280e27b848314051dde1f087dd1702339a2e6c8770ef621243bb80370b0607941ed9175253617327b4c4df03be1b4c2f24f4d9f023eac8714ec98e621bb275fc6750541347e57c80791579347680b905c81a34174086848b00ba03443ba4ce78fba1ed41bb880309ea489a55bcab71495338e534925899ab0ff484e4a899512408a666c0430aae0e2a4c9c57f039e264a662c5fb21dd32de2c3860322a914c629881a7248a38ba656c8770f0a4932651c4fd20d1215675f8855221925161f0860112890c5e25286fb062d29563928fd68ed309ec7f2462d84f618b43b48a550ec90a3e14781fc99430c744cd4c9f971200bc86140ad864a02b264cc635059a08ba209c3f100f2104a643c23314aa21fa601c49b09d12e4e17a8a0c9713190486242a981b20aa2122c64105120912058c0b120790ab617382ac95231a0c36685be947b0f3c1e68d7893c308840068cb091db0d2c8a547ab844216440d78d0a8b6f16dc2dc45a18b060f4c3fe422184423352130c57d07b61ff2110ccbd0f5633742bf85a1194e088468f91b484430d3c12f825d04a60984110821f03aa49bc1a080e9020a040407b82fb198a327c651868d147916862bf8c8d0a62073476688ed13c216843da8cad0bfa1a34401834119c6452c5c98ccd21fe331251ec395155d23b60a585310afe3b349008ec90fca0b0488d47ab8be232646438623806e07947ee4223874e0dba06fc5691435003665e8c8719320f3c0068cb7006e037c1118775100201545c480530216418427a92790882331427684fd19c61b7c0f28cdc8447326406f8037001a32dc3c68623198a1eac111927917111eae129825d04c2097c651821f044a412c64f805d0f5649e46668f4d09f603ac6718b9319591eae27a810b2456410a311c78d04a60974130825f1932037c651800d196e188c27a84f709fa3334671839125322a7c2208c9f1a8a042c27686df0c31188e129825d04c2097c64c80df1946003465b81af1f5a042c2fd8391191a088461e813d2035088e75887ff20c1037e01b83cf180628f46628ccd0446207c06f810b00a63ac43ff90fe81bf300c6628a3d199a120c27b81af0442089493580df1f6632b2111ca3d199a300c8888cc4801b06bc1a883c9001a32846018a3d198a440c666400d84463264643803d0062327c0198ca707920d440d7805d039a)) (q (ReplayFast.packedGroup 6 0x45c2008c0110a2600441a5827104be14f429085a90b6a169c1ca8b6300221a9c35d833502ee00bc00985b30d1a1d3c8ee846708b64274201848109c606840848ef107a22bcc0db8dc087a3372c6e78dcd1b7213dc5828ae486fb120c27c90888023004429e837d1baa14f46e582710bfe0f42285c3cb13b50f4634685a90b6a16cc29e802f02ee0e541e844e38cfe45d21e8cd831b9e37341e5848309f6426c5f28a6f1002207c7df807b09590df61388395005e1a3429083650f6a200c1be83d109c337946f18d87090613e443543d1994637b41c6c3cb22910df66fc8deb1b220e346f9401184be0e540bb8173002e004429a853d0b6616d432185a913c20f441c9837d06fe11bc2368ff30d96197490f83411fee04cc14b9013240d0f4612f8395005e003c009853d0a420e4c2308457071e0ebc1ef840307a2138c0d086af09c1138e074825f0a7a118422b801308061484072868109c3266c84e43d184be11b40b985a9027a2b52138c25f001e14f43d58bbb07260f743fa425f82e6005c008800f0a6a169c2d985a904e20f4428584e304a6097c44b92350bce1ee41df84e10711138e27186af0b5205cc13883d1155e004c84e8bbb246a118c7a044e38b5205cc017839504e20f442858aaf002e004400985350b66190c365861f1fe61a045dd84e323a606840848b1515a215ac58b43d187a209c427a83950a7a1a345628dcb1bc6227c6f24b63844232c2562c02f1b0d2b0693987b90bbd208604f8c8687a30f4413884f5005e14f434688211a6e349c697889f890621ae205908890430f4413884f502ee00bc29e868d1042373c6c1848321fe200440f84ad096201ec03b8143158120861e8827109ea14841b287b51006454487f886b1bed0f4613884f5072a14f42908ded1b9a0f2c824438d8816120c27b908884e30f4429e8591035e0e3441082710a42227c69783650f6a200c87f8d36913f16441e881af071a227c410827102ee00bc29e85b30b6a16a44358dcf1b06372424184f7079643fc1a880c717b2200403a8fbe955f19745d3489f8022169c2d985a90a2a409c562486b8b2206bc29083650fba1f9c3da87e90ee2200c87f8855104233445628dda90430cd42d385a91776227a1c6c3d104e2003c29e85a90a420e344108dd306ca1f743f387b50fd21dc440190ff1bee420442a8dde904317d47e69119187a13dc6e790811b910e361e8853d0a4234ec88c8d2e84e30f441ca833502ee05cc00785350a7a05442da86430b5214844108aaf210209c47fb915b071a448c7388bb9042a0d2c73b438d8bea37c2138d235071a30ec435845304e22d8c31c8bdd16be15ac5ed4aaf8a4201f45578b651d0a44647314b6596ca15446f84b65989644342fa87eb1f0e39d2557cd4f22f2356a410c59107a206bc1ca83350a7a169c2d485211042153432e8bbb158a37341b287dd0fd22abc8868dd89043177c2f083c707c20f7c0ef8dcd22460d943ee87e71d621fa43b88821155f35046a790d91ab120865c088691c190f461ca83350a7a169c2d4852110422abc1e885df0bc20f1c0ef8e131cce354c1b2889110d10f465578821072a14f4290854d0cba34647338d5317760d9474387dd0fd22b1473f83d106f12b1600885a70b663f4c28a867f21392abe41083950a7a14847338d531d120d943ee8eb110ee384a410c02f0a7a208471a8821155e00bc29083650fba1f9c7588771158a3bbc7214ac5805e351c67b8335002e004400785a70b6616a456283bf24e6177c66a8b7a958b33e467a83c71d6a380a557c335005e003c29e85a70b52148471a8cf71a8e39041b2908117761f7471d87e9249a390c44fc3e10bbd20861ca8335005e005c008800f0a7a169c2d98643155e10c41fc83f7077e20846e5889f07c2379244fc89f2102379244fc52107c613b40858e230236366a410c5a70b66190c29e8aaf066a05dc0b985b50b52148424184050d1a208427c8deb0d7636f40788a5f1b9520865b28bd9187a310c2ba8c3f08d621ac5628c0b1fc201d43838dbd10421aec737427196de2f745d18b6b18aa303c1388709113d2dbe5b7856b17422f6c6278c0d04e22e725b7cb5b16be2d845b7826f173b1c7444fc2c9061a227c1174b6398622d8c2b58c32955f0cd40bb81730a7a16d42d48c3508161eac5b18c33185e30dc557856b0e0a30c461c880d0d761cec5ce8dbc987319645e0909d0d4e37aa61ac53d1b952f060078013087a100c1d78388973b2e745eb82c918112eee32e8017002214d42d385b30bce0efc7f9849921392abe5b18c330aea30d21cac5a9072a143c0b98aaf246a197435685350a7a1eac44489071df12ee627d85ff18792d3e4448f408de710f484e45d98bb21bcc5dc86ff17692abe28783950d5a1ae419a8173002e004400985350a7a169c2d986430b52148432c889704a6095c14a8ef9138e42744448477077e3d0421e855d0d72225c12a82570d5a1b141e383e3187217840ef81251f720aac5578dbd1b3637945a78d70955f2abc6ea84fb1b9d2abe1b287dd1d62448c2ff8aaf1bc111d632c8474974f196491a43958026148432185b30b4e14f4008801713c20e540078535174e0ebc66a89c70cba0e3c1c94ba78a1e1ab41df8f2307260dec5d3899b11112e9e2608ab7826a11e2557cdf91af640c40868fb91b49) (ReplayFast.packedGroup 6 0x374442385c3248d20f65ba81ef133622f446888ad11aa20f438a870911b6237c31d867b0d8d20f645688d5107a093c45a483d919222b446a88d116ea22f40f7899b076e0e941ab801706b60eb401482271a9e21f40468d5b11b61b4431d84310d8e21bc46289550d02237c03c82f90e0e38e471b8e210392121c25888230afe20f26adc227115a23544688b75117a07bc4cd835d06ae0d6c34686fd189a237c17e8dd11e021a5431f8e3700f223126a7c8ad08e22352456c8d116ea22f40f7899b0e1e1c6c38188db1192237c368886f1d460acc3228647115a23146c088b491a32dd445e899b076a0d741ad80291a9e356c46a871b0e061c6446488df11a212dc32d8ea30cf6323446280e1115a1ac449a89ab0c8e22e445a82b51b0318b40a1887c9ab72dd445e8d4f03de266c1ae835b0cb2143c464871d0e12234446f8d59991a1ac495b4d4f93360ed41d284c511b6131c387846311a933c61da863f16652e8e67886b0828b266c00b8029011a02540a2846b174535069238dd09a330c6c9064d0582b6394a67cc09b190d33de27288ca99eb0d5c6238ce78a1e4852623c01700520234232809496f70d741ac8b7a96eb081c109834103de266c1ab8b75176317e42ff8e6a96eb0d5c4b18ae5988e3742514cb7515c926864d08a2914fa1bdc53c4a298e021c3455c49a195622ad437d8a748ba70d741ac85d31451055e0658e4682ab2ec40aa8157134133566588ab90e1229e2658c7150dfa29f2650c7150e362ac261fcc3f15621c6c53c4c9980f238c2627cab50dfa2ac251bc329146d312e4cd8c3f0e1e1bf482a8ab498871c344f54c3f8e1e1c5453a4c35914a1c3c4454c31943a090448d4b7b8ba2156257dc35d06b22bec4f94a7f952e15bc53f4b15828e2e8a1a4cb1506922a82582c65b0cf624d254ec9fd0aca27ba4edc26f1931260e03c8e2a930315b4513497186ae0d641c9492ba56225c22aecc351275151e1ae83570056005c2e1820f8c7a151a0f7c20f03de15722dbca190aca289a2aec5eb1861083e0f789e106b20d742ac83b7074a083c2de85b90aba16dc54185650ace2a843c389328b6f158c49585690f0e2a1a2aec3b7074a07bc4f0820f0b7a16e41ae83590ab22a4c53f892b0ade1e1c54b420f876e0e944cd81ef0aba16fc8938981041e0d6c84e89db0b6d26061ac835d0ab20d5c6848d0d0aa217cc54945b7933607bc2ae91270b6e0cd60158017066919a685981788b6f0edc1d2899b03de15742df868106b20d742ac8b7b0b6e2dac4c086690ad22ad2334c6ff0cd227440fa81b31305260654b86ff153919a637f8b048b6f266c0f7855d16f60edc1d285bf0d020d641ae855915422a4c55689cd0e0627e40d9898103ea0d222aec35906ba15641ab92bd0b6a18f45b2820112562a8454983498ada24ca0f7c1ef075a0edc3019025074a0d741ab8359049e094c1a48257052619a42ae8935187e177c33d85b6987f0e941ae835706b644dc2a38f3086930edc1d2889703fa18f42dc425384a618540fe41ef875a0edc3019025041e0e941ab83490a9a178c2ef8863188615ac2b48563150e24dc4e881ef03ea48044b38c3f13f9310e1d686030692153410783b70bbe218c2f19025074a0d5c55089cd0aca15b4541893303de07d4900896313f230fe4ed82b71a0930e65138c378aea246a1a4c99b041e27841a485ff06ae372a1a4c3ad076e180c812899b074a0d741ab8359152609042ae8b7524e62a0c4ed904d17462d9489785090691276e1db83a506ba00941d689b90cf61d8a107c99b076e0d5c1d6820f13b63434617c6032049276e1ab83591a12196c32c865d0aa22a5c54e8703068227ca107c9db041e08446174c3398662a6a618c35706b237246e98c311ad930be0ec83b7074a276c64690430b820d5c1ae85470c7a0d643018559185d30c6941858303ca15441e9420f83b20edc1d289db191a410c2e086030056005c10785c306b20d742ac8c30986b2454387893698672a5c38789f298630d5c1ac8c2f8726246c513856d1439083e4cd835706b242cc1078c0d87262eee4ef8a270e1e28b24edc9e113b52ee633d8b6a96cb2d945538aa10e1e27e25d1cba314ea29e43858a70974f04f453c4ba397462a9c38b8ab097471c443868aa0974319ec5b58aad0e062a825cec99d0e1226da5bdc96f12c61bfc4b34b6b96d61c1c38c8ab496df2dbc383871315712dbe55686fd154d2dae50386ff13f92d965b28a010e1627f25b2c7190e262ac25b1c71914e92bf61e48e5d07d124ae1ae8357125624bc2b8857514fe2bf454b492b86ba0d5c2b4856b0ac624dc57e892a962b15a4582c56b126d2bf631e92bc95f7090448a42d9876a00a445e82d9218a2802572ca83125615d45434ad18ace2872562cac512960af44c84ac5856e0ad44a1499b958a0e941ac8deb1bc234f46bd899b06ca148401f85291f963c146fe8dff1c5236da562c3571ba9276e1db83a503b2446a4cdc3591bc20ed41d690d919ce37e244fc6430a8121ae45e89bb058e28023d2c1cd0f49215e6cd8d8701da378a3facafb15f21c2c57e436b8782107c1b547ab809e125c93145e78f6a200c91344e381ee046c7fa43d1844a3d0a1cac02f0472076c0808856866b42cc2e14271818a108c0818f0284bf1b9c7c94225844a01ac84e41b7822e))) (q (q (ReplayFast.packedGroup 6 0x2d946e88597156226b42cc869712ce04147268159040a15722cbc1550476148417b883d0622266c0e18c3f0972193c5ba8b6506ba0d6c387870313622ae478089d5056a192c2cb82fa8c970d5c726815902b624ec102896a85ef05540e18311107a266c25d82f70c3e2d8c538461f8e3a1c6c55042f79336070c0aa883d062212ec292865b097a08ec1ae835b191a1ac430f871b135a192c0ac815b05ee08144b3464b8a4a0e941ab8e4d056a27447dc89aa8c3f29d430f8573124d187e1ae83590482170e2b28a6a8a4b149453e870314e9149638d870915690bde493871b126d05560e18311107a07bc4cd8525097618ec0aa82f7256e0a344938709127d151641e83110976070c4cd878712661c7449342f78cb20c441ae835b04a61ac20aac5250c7620f418884bb047614840e181ef13360d5c2a2861f1a021b2417b81548a8b18ec32c835d06ae0d6c3588935256e1a045ce81591c9a0ad44e4870913b114962928a2d06220ed41d2846708da12fa292c23b03860c4441e899b076a0e9429285450b8632c425f856716f6119c50e45c383de0d5c6e8823b0b3211b4105894e8a8b18c438a8713094626a4538845902b212e452c89db14820fc432587ba8a4b08ec31881c313361c543898311094620f429289a914e2116425c8a5914820fc420788110ece3fac23888a08a4b08ec31881c313361c5418884a3107a07bc1ab8dd10d1e08444878927042e12e422c891f1246195c1f8840f1016204442787670a4a276a11dc1c3062220f40f7899b047615142e18a8b0e2a299c349c46d143115161ab854515161c3c543423b86ba0d5c25d823b237618b6533871b150d08ee1ae835b0cb2170c533871d0e122a0c6ac8a8e838707bc1ab81c30a8a2dd41ae835913de18b411d8a010d2624541208847153a27ca349cb7513de08ec50081ef06ae18b46e88c8d03860c4441e835d06b61cd417b86930d620554681473596ea412c1ab81c316ea08ec500883d062212ec4f587351322056472681ef0c761b2434089bb03ba2b1239acb7503de266c32390c30d9227f433d83f38e02281a11dc1ef06ae18b46e88b750b32252c11d89fd040a1cd211dcb7503de0d5c3168dd10b32252c4cd869703860c4441e823b040a245211dc10506ae393486181591321070e41e802b0476005c1f98b7513de07bc1ab8dd103861a4e17a82f1140216644a543f396ea08ec4f781ef06ae0fcc5008dd10b32252c34989fd066a05ac39ac57312290cd64f7835d0056005c1ac817f04820cd2349c3f304760c441da83a50056005c34984bf0c7e2d24146817e8d270d5c4cd8b7507e628040f78dd10d2e0c4441e8017005212e44f1824f08e226444458093193118b65ba862d13f1192e407840e8c5b07bc4cd835717610fce11d8311107a2dd40f7899b097627ac1f989f90e0a1c5c50392b713f90fce5ba89ef0056005c1f989fd0f0e47e21f9cb7513361c045038b7b066b15944f9423b862207bc1ae83570476227c5ba81ef13360d741ab833525662d9219acb7502a207bc4cd8a0106ae374434986970bd6128c1da83a506ba150439a864b0c7a278c25f899113fa13d437b90cd0f76203c280840f1b8236f41f983f109b908ee0ea883d062203fc5ba81ef06ba0d5c19a862d04761502316ca01133600ac00b82fb02f242cc4fe86f71d42281a19ac35d06ae416a188c83d16ea07bc4cd83570056005c188833514021b4417a82f70c5a05e40c08643123a42cc3638bb913f118b65ba8335140207bc36882f7116a252a19acb7503de266c1ab83350a8a27bc73986951ba10cd619a899b0d1a231219ac99b03de0d5c626824f0056005c0ea833503010c46316831090df11b4511462d933607bc1ab8dd10d2a3732188c83d16ea07bc4cd83570056005c18888db0da20bd417b862d0302190c48e8ba10d8d18b60f786d105ee0bd4159899b06ae35044b389430e361c0c4ab896f1d4621bc472864512a618b409c888491b70c4441e845f133523465458565186523264cd88c596ea21f61ab83591819152632585488b2f266c5ba820b16c9117e6508ba6862320f418885970826117c17890c288bf104c4d8845f051a07bc2e18a8b06ae005c014863f14922314454887d22fa01e42958e38918b11cc516445f936207bc2e18a8b06ae24ec0ac8e4f118a266c1da8357075a11c453c845f09f2394409184ea918b21f42338a2c90fb22a41ab8017005229248be89828b870d741ab85c2882707bc1ae83572566054401580171516093c4d8817f0c6e21f453c8463149211c445482330f76203c22c841314c121f64cd871d040a2a9a2cbc02b002e165c19a824f0301170e31e85488b2f0c444b581ef11690c4641e81ef13360d5c01580170da218ec363868105ea0bdc43e88ad0302165c1888d4112b50c4617a82f70056005c31d88ad03020d5c1888d4112850c4638382f505ee00ac00b863b115a0604159835704de18dc2e188b512c6251c423890902aa393c117857f0f6e167c3aa883b06223b3c80548b586ae35022e1c3571ba1165e41e81ef0da20bd417b802b002e18ec45681810d8e19ec1ab896f136e170c54785971a0922b61ae8b308b8718ec0f786c70cf620f436882f712de00ac1ab80170b8521f631d81ef0d8e00ac36882f70cf6266c1ab80170e3a1c244b785c3955a) (ReplayFast.packedGroup 6 0x8142358095074a0ed426383571362292403d8e37094e29e43168596840b081408380e9025e070c00b8029011a0afc0f78357047708ec6e842bf876a0e942628463098d08ee08382d306ae187c4d74205820e03a40e18017005202345ba83a506ae22a44d88075059638c417e88cb221222ec2cb41c3849e04ba0adc15b154e1c7453c415b8e261c54538412f820e2dd40f7899b06ae056c16c812f03862d945588dd1040a104c54385990416259a102cc3f005203a41da80e519e9070e16c810702b604bc4e882b9057e00a407483b501ca266c1ab81c304763a8c47f80cb19fe2c141728647040904be16c82bf05e204bc2a2821f0c8e2c12178c2d913361c3c15f8029020e03a41da815b01ca2dd40f78b65187e2dec61985651516104c67a42d9857e041c074815b16ea07bc4cd835d06ae27f416c8b65140221ac6e88b7b0d1e1a543868c3313d6192c475832909ca1bbc308854115390b665ba89fd057e2784582864313de15cc2b28afa825f041c0748017005204bc1f942bf8052041c07483b502b603945ba899b06ae0bc44fe8a070dee280417982bf05b2485215fcb7505e20bcc4c889fd1336281c37b8a010a4a041c0748017005212dc04a82be85e7266c5ba82f113fa281c37b8a01025e0bca178c99b16ea14942e182f10a1e0bdc16c854485ef00a408380e9076a056c0728357025e4852178c99b0b862dd42928b6b0052041c07483b502b603940f7835713a22a8415c8c8d04760b9410282f124290816074835706b608143228c4708610b9608380e906ba0d5c00b835b00520bdc25b86b1135a0254522807b19e508ee08380e903de0d5c00b80290da20bdc25b89ad012a291403d8e3082b7041c0748b7503de266c1ab80170052193c5b5852502b6170c340831120ae02542a28a45135a2a8403d82cb0476117c718415b93362dd4327852516d6041c07481ef06ae005c01489fd13f2281c37b8a010d020c4482b8991012a278c15f807b0da22204172833513de056c4a545258a4a2692327cb7513360d741ad8f011196193c3348c3f13fa310c5004669820e03a40f783b5074a0d5c00b80290622191404a84c10da2442490a464f820e03a43168ea08c9726ec06582a10f9a1e5c079463788ca222a316c3b50052039467b80e08b87313c387870315710bce5ba899b043e191c5828a070e0227ac014810701d20ed40f7831101ca0d5c673412f83de0c440838b7513360d5c09786d105e608e42e18d410e06252a097c21f0c8e2c1401480e9002e04bc503870113d612dc047814313d504be10f8647160a00a407483b501ca0d5c00b87030a4a276425b808f0b86055c09789048b87087c3238b0506ae0bcc11c8d4112dd0fce04a842305b3041c0748017005202543228b7503de266c3638c470cf614941f989ea857f266c5ba810713c203a41ab85c3140e1c044f584b713c601ec22f8e31057e0b644dd45c38cf6196c07483b5074a0d741ab835b00521ac449a864513c6130403d8ea31c62038415f89ab137515164cd835d06ae0d6c38d87030e3215143228431096e1494538865b0cf632344444545820e07bc2a286d10b8612e430fc10701d20ed4014859701ca442446545c386ae360a2cbc3572429151608380e9076a0e941ab84c10a8a165c71882cb057226dc4c685051195165e07483b506ae00a425c8ea301c226ac2cb8157131a01ec4e141578572055a2cbc8e700f623c22a2c3b5074a03a4260835d06ae0d6c01486c308be12e432d8ea31e021ac40708c8d19fe23ec06589cc8973293403d89b688bf0d741ab835b19e62e8a17bc99b020e2dd44fe81c3096e29140f7835d06ae0d6c10f831113a20ae417b845f114a01dc67986b11c61117e323821f06ba0d5c1ad8287196a1ac217bc0e9002e00a417b808e8623191c34082e10d910bde0e180e9076a0d5c01480e513a20ae41788e47019604bc47f42f186ae0bcc11c82f6840b29140748017005226b404a807b040908ee52281ef0da2266c0838b7513fa070c07483570056005c01486c71102191c54389ad012a01ec10282e50302259c0adc15b1c5508161ab80e9076a00a407289d11c42032c09988fe838703a41da83a506ae005c014852514ea196c33d861f191a24d432286470982025452289ad094e05fe03d8e36820f07bc1ab823b020e0d742a086431191041e178823b020e070c188883d16ea266c1ae802b002e0d640bf8241040a1c3c468871b06ba0d6412084bb0b8618b2102c2f1020e00ac00b818102fe08ec0e18311107a266c22f84bb14ea081430f445f820e005c178802b02fe08ec0c08b75133608145b2441386ba0d5c88942f183de08ec41e831103860bc4464423b820e07bc0158017047647e4207c35d06ae4aca11dc24f1336103c0e1819d0a8a42cc08381510622128c41e815508261c4c38a823a881f0c441da83a5108e0a3431f90f0847726a45388a830c6e276c25c84590f76290452c880f07e2103a0aac02b002e19a40c04107862220f40aa823b2186041c122423b82aa070c188883d03de266c11d870f08be0bc64cd84bb05ea165a11dc15503860c4441e81ef13360bc411d84bb0b2f191c4bb852485e30d5c17882f79a82259a11dc99b03de0d5c5ba8b651ba22ac434b8e4d041607344b34155862220f45ba81ef13360d5c11d815505ee)) (q (ReplayFast.packedGroup 6 0x90203cc0cb049e01ec0658079025e27ac0aa847313bd05564c8899b0e2227e40f789ef020e222c0aa89e313be116c4f3852f0559055623389de825f01e403d812f019501e60a3807881e70d5c1ad863f086101e64cd80790426055419d80cb01e63b220a2c11d088503ce10980cb076e0e941d6835901e607c42f1880d0b72032c1ac8213076e0eb407981f10bc6203401582010682005c8fc81dc81e705140794155955a1c4453e41458196093c0aa40f3876e0e9410985bf0682032c03c83b50052430c0ad886301e604dc09380e724ea0ed41d28017005205fa079c34100f20edc1d282130b7e032c861815b10c60ed4262814501e505fe04984bf0211056e4b789b705ae4a72079c3b500520394079929d034222ca079c0f311660b1c4a340f385b60b1445c40cb933605fc386807900f6056c50389eb0196142446540cb933605fc386807b02b627ac099807b02b6266c0bf870d13d604f403d88eb137619d44cd870d13d622f443582a101961f2c3e6879701e612ac4f18637061e086403c807b140e266c5b281850ca105fe03d89fd02b7266c1098b1480f301ec4cd86d300f226840ad86f7028e27f20adc07900f628044cd86d3028e268203cc99b00f2056c0bf899b0df201e4437815b82b61be437d8a7082b72a9c3828a7880f3056c0c1847308da119c454845b14f2093c5248a611362134c04e807904e626644204183945a056e0f7899b0df6056c53381ef0d25056e338899b0df6194c0838631030611cc23684671132116c1278a3914a2056c4ce418393361bec0c18a1508c6282a0c1c67113361bec3298a15020e18c4238824f08b2223c4ca8a0f02b70fc410b852f0a4640e4119412f88da277a03dc99b065a01ec36986fd05e205fc2e1407b80f6266c196887c80f701ec1ac812f216620340f7893b153615ac553412f80f6266c097815b02ff11b4516412f80f62ae45bd8a9b0caa093c4d8821704de28b42338a49025e0a3422d84730c2229844548b0b013a261c43f830903162062097ca8b0ace24ea03dc99b0e2a01ec097817f030633540ad92890c220a34129418382fe01ec097846303f2081423685d31466116494486110cde1a1c238828d1236282c50c888f141e26fc50e8277031218cc04e865707e20864183818283f3266c389835d06b60d64859863d101a11c40f78b6f148224cc4508a9308b23c0431982770caa062452c89cd013a086418382bb0a961edc3b2824f135105fe03d812f03f20afc0bf82d908da28ca16cc99b0e260edc1d6835920aa11b416c880d03de178a16cca23123628642e88ad082ff11b4519817f0c220a3215fc99b0e2a0d741ac8cd512fa139c1848a510cae0afc127828d0482267431f8a6b042e09bc51c818b142a11cc44c809d21090afe4cd815b04a633520fcc07b025e266c38a81f919aa056c4be88f7057e094e16c8a6703df07bc12942d9924e2dec2b38a6a857f0c244cd871506ba0d64127828d0482267431f8a6b042e09bc51c86550316285423988991fd6026c75b4253a166151a102c99b0e2621ba0fcc07b025e11b409e88c283df16b420741c386ba0d64618412f93361c3c09788d4830b06142e885d51866062c4954185830a266c5b2835d06b21584619818b031224ac0fc855c825f04f461f407b80f603a400b8029025e070c12790d6838704bc03782d313361c3c196835d06b62d9461f85c316f630cc32a842908ca113c78088a514ba274413c809d04320c1c05c87830eaa152c75f818b11fe24ac2ea8c4a82ff0ca487b412f81d2005c01489c080f703a44cd87150e1e1c4c19683b5074a0d341ac807b025e2d9461f85c30c5a05fc2638a45095618cc5bd8cfb1c7a33f4619854f177638fc22b83c9091a29747d38673082105fe4cd870f187e143c0e1844f135a119452e88a5013a220a097c07b049e03a415f812f05a6266c38a832d04a605fc71982fd03de11b432c810713360d741ad8cd51e0218f453385290a5e39144158e2c83df0b4c4cd8715142a2654505847104de435422c888f0f76283c78586a082ff2da4255846d141501ee03d824f13361c3c196817f0386291403b8c35028630fa0e1c35706b61934218417f9336143c61f407b81d2266c38a81c3025e05fc238899d00f628e20e1c70f065a30fc4d6807500f630d42328a4482ff221c4cb8075112504be2318cf0820f266c1ab81ef16ea041c074812f02fe070c10282d9057e0bc46e882f315721a5471b846309710bce0f7812f13360b64179840f020e070c37e830d13622a2c13782cb05ee22a403a8a5321b90bde097899b02fe0b645ba847105e10bce08380e9025e0b6410282bf03862dd40f7899b06ae28044c88dd10d2a38dc03a807b111611ac4f142f199aa281c50086fb13d50b66102812f0cb2041c07483b506ba0d5c1ad80290c760b644f089350d621a0407282e59b0636e40758d9685b304bc31d8205020e03a40f783b7074a0d5c1d686d10d8e255490a4205838604bc08380e9002e00a4102417f825e093c097810701d2005c014817f040b435c04a417f96ea0b641028991140204bc08380e903de266c1ae835706b60afc62682fd1e0218fc4f184ab02fd0b66097823b8c76094c5824205825e041c07481ef076a0e941ab80170052070c102846b098e025411d810701d2005c0e18029025e) (ReplayFast.packedGroup 6 0x341c49a8e61004a17d47324025803e041c36d80248197288c00f83b706ae0eb432e865b204a287451985c71a19029e00f83571d72342a044c4f7205d021e87f8eef0ffd01ee1ae8357113d007e4b8801e80f30ed41d686dd09d100ae5298a1680533234014401f8112323403c8175002e007c014c72d061e01ea00fc17500f2022400b89df142a289c38d827b13361c9c516801f00524ab443087d9005623bc7f282b3059a436c4ca402b82ea01e404480170256007a014ca27145a277c13d8a150e36282c252905910be20bc50a835b06b213fc265906c803f11fc4ef8a15144e1c6c4cd8727145a0d741ad801f059a0aec4ca89bf0c9a3c0200fca15144e277c38d899b0e4e28b47ef81ff12e9005e64689df142a0d741ab8a330e120c344cd80cb144e1d2c13d8017003e223c23f864506661f544a0885b20d20a0431585411431007e50a8a33003e282c22a8a0f0c1a04ac477401f84f61c2482c88610fb23f9a00bca151466032c513827b0e1232341da835b075a0d6406a80871416416442c8ef7002e3f8c4ca82b5137e036427788ef014e35f4507401785660ed41d2802b002e007c01488bf09820b2c16782b9132a253c4df86470b624ad2043c2b30056005c00f8029010e436c45f82cb132903561ae802b002e0d6c00f802908fe19144a086250d0226fc15a82b9132a0bdc45f40cb8e12266c0158017003e00a439b8a2d01960acc16882d3059a0aec4a788bf132a26fc5c4808b14160c5c15488ee81971c244cd8737145a032c43a87d910e220943388ea714163fa413c846b111d032e82282050996134c057c8ef015e283a044c175142a01e44ef8a230e3a266c044874d0e9e18ec519830d23ba0d741ad822120d223f4312866f0d0226fc0658a1901aa08ec0c640cb8c7622b2044c07902ea28544ef8a230e3a266c8ee83b7074a0d74015801706b6007c0148089145a1d4411080cb0b2216e40b6863d12363c043128277137e19bc15d86790fa6209434f86a30c1618d450584a309522654079808b117d032e03c8175142a277c511871d133602243a8835d06ae4acc5118a19019606362b8891a8197288c065856314390226110807913be05d450a8a230e3a266c3928a27058a2c1203cc175142a01e40c681410402288c11080888403323458286450c7611fa0c6c07902ea2854519818d0e7e266c3808f11144d070e1a4891a831b01e45198175142a288c382899b0e7630e4511870513361cec1a640898e562c144cd863b0e2e289a03cca2d00f202243988a270c521bd40c68141111e0a0442c8755076a00ac00b801f005204c409d88ef117e038410089ab137d0636516834500f10226516807902ea022448d81c3143a26040c68a1c8387070c5168079041e28cc50a8a0f09a628b433880790dea289c3a3827f0ba64ab44ba8859062a480a0e1ca2d146619c403c86f5142a070c50e820f144e1d1c13f85d3255a25d442c831510da1b6410284cb015e23ba107c74305e5070e5168079130206363a1856b144502265168a330ce201e437a8175142a067414582e3144632343a181c3144e18a4044824b10b221b4107820512ea0634477424b850205044474089944e18a403c86f5141e0bc4439885b102e4ab483b8281049616dc4ca888f206e431c0448a0a85e319c403c86f506610b8e516807902ea17ac3a380cb02da0bc450e4293944e0d24511423b856a0adc4ca82e3129d05d60ba8a2304760a4c1a6ca2706930d741ac856904822872149c23b05260d245168739112d0d260ba823b0196288c50e868d02da0bc62b18a18847705d4511891b05e2289c11d8a2d00f21cbc179856b143908ee1788a2702ea288c39c899b047628cc3838f1113bd0bc648d81750aea288a0bac34912360d34513827f05e21bd43a2873d0e66277c5168a33061a18a433288610fb23d640ba8a1885e30d2448d834d144e01e451682f10ae628621a6cc8d06ba0d6c32c874100f228b431d86250d0226fc0ff820b12ea06cc4a743498692289c3a0884700f228b21a4c19d038619841a48079145a0bc42db4349833a070c37a87450e7a1ccc4ef8a2d146609ec31486710cca21644368331841e07dc4ba417586620b44166894f132a16b40ba42f1991a1cf4321899b160a28cc381814713bd08c61658230858b0d741ac86150c860b1417843358cb248f2188c67b0c763aea06acdbd0492370c3e885f101a90bde04582f6861f18ec5824087810e191417b43098c8a2c1217ec2bd1b810bde1ab835b097a10c2178c35d06b60bc4514865d05e6190c78e42f386ba0d64012855885b3072c6da417582ea0b62178c349125e2a4c2ba8a96804b0edc00b8025003e0eb4014835924e649142ef42c584820b1216cc35d06ae1522162c2c51526159454142c594fe158c2b48a86815f0d6c1ac80af08990a061408664841f17247f8407b80f601e4500416d876e0e941ae8357041e18f40b692a0857f0b3415d898c841f0d741ab820e830b49940c242a1820a24b2139c60511d9094e0ec90bc849b0d442d042338cb6489210bc2d11689056e383815a840b1bec56b4201858e3afa0fcc3df199901e6346807883e30acc56f41efa3ba42b20eec3d5252906261d38f84830b00cc7cc418387523dda0bfc3c50499056e2f58c2882ab0f5c2c0412f8c920da2065c35d06b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc40181a70b0e180c6b68d7507860f841df85df0dbe052c6bd9121194640fc93d8d7289570c3479d876d0fbe38bc3b788031f4a06bc87f838d1aee35cc64e8d6d221e35ea199c30d073a35e2186c30d0956349401f8fcb1a76161c301833306930d2469b433389560c34692803f1f9634ec3018587099613dc87f858506661ffc6978eb10fd23cac1e18a3b1dce13241d781df1a5215342f084e51196094c43144e59f02042c01f835109ca039a2cecdcf05e63752199c5e71c5d0c362558d35078a32242c881af1a4a114c69d85870c0645540a58d2d03960ccc697841f040234f41868d37076e02f47b0430d895616440d78c891a6a114c69d8d250296161c30191551a5a072c1998d2f040234f42ff84fb07da143c07e830d1a4d114e5238d2486cf0f1435c84530a2214e42998367211512ae2558d388b330f8427983b90bd1165e3e78205021610cc2c7d28d1f0116161e487750fd620047db45818a2242ba07ec3c5084603f424645678c0241f20eec34b0dbe07743a783b90b1e1634333918b1a91158e7b68ea48ac31b7435391c68abb067405d455987c22e1a2a7c71b17a5152e01e8eb104ee3e0477388cb021645b46cb42939d621fa41498f808a93440c6b940eb80ba03aa1a4c2f307c20d2469e4547a32a400a2a2d0d90eee37d22a0cdc30cee37f2292c10b14f5139e2c3894489cb016c7bc44d3890613dc4b6909a861b08ac18644b9807e43bc8dc8eca861b20043ff879f0fd2499c186815c896f14ac88840eb81d60c3a1cfc03f094a07163ad839f038912ae2fd90e30a5620044539110895300f41e4878f0f221dbc3f6880523fd0c1e18390fe894f161c3bb90e6894b03ac02e814b05361d643c78968861f00fc18744958afe3e42246cf55090b0a0c12c919e88ef1f7476c4475807a3b2c3b6879f233911ce3b58a8088e346cc7c6423b87c208ea003c0ef000d11ae87c90fe88b70f8422d446583b6434a07dc65b00c6474c4318f01228a0fe407d445f86523e4a22dc49b0b1e0d72229c5871db510be21784be818f0d7c28683c9244e031c40087ff016a1f7c3f483631ff61014219839308ed110e35f86a48827464c6d844118b0a1f0a207c3e1204a3b141ae43f18c060fc21acc03f06b10fce429890287e307643578fd8802f005c8df43d7802e1252054c017015102b600b80ac8323005c0c840b1802e02c2050c01701410f4e00b929e877f005c55443b7802e49c21dac0171ea10eb600b8f28874b005c2eb43a1802e3fca1cdc0171fa90da600b8c7c86bb005c1df402d802e00b2198c57f156624a4198435b80d242721acc1e50b060f4a1abcfbb1e7d0d360e58a7286670ccc45843499e5613f43ff9226866738bc76387dd0ad62d72198c5fb1d510c869249266862b0f3c2fe84fd1f4d0c3e80b8ee6861b159c26443099dd611fa183c85d0ffd0bce2c382f285ef1a6427e896d20c10bce30081dc85e3043404440d39a7e034a171c48309ee12c2169c39b07410b3e01e84910f9e140c6a4810b0866014c3c28ffa858b20043ff88030fbe1dbc1b283630092054c03842bf81d6034215dc36515121f740ce82771e5617749518214855f072c0c642a99d32420a149c4d51ff50a2e0e59266850b1e0c876427f8d7a4a6213dc7ff10061fa43b78b8084ef00f475887e9208e4644886424b8fba1f9c3da87e90ee2200c42a423b8dbe2b0210cc115090a1e6440b8436842343641b2420f8afe073c2ce420589223ed2100c60124a1070e7d190fe832717f48d5418f8bea43ba0c6c1e51d5629ca0bad0a901aa427a0b6c47f019611f2095c5fb07d220044538992820f05f40bd814f0c9a1892079c0f521c1036615982af15e503560c787b8819719244c740af850a05c477e40a7802e064c0cc802c80f748d451a9014805309e4957897a804b40543dc9234803f0254234808c802f25c40128211002e009400f81070dea0d6448d8a27130215cc50e8a190ba62dec03e897514661714300831500f6104c51689951fda226c4394017804a007c083874300521d0400b40798cbe11d2012c01f020e01e4289802480f3288c053801f020e01e40659069160a01ec0574025942a01e40658a23014e24d40128a0b003e041c1da83a506ae28b47a584a501b102be50c80af144501e600f81070cce01e2057c56305e62872012c01f020e288c01286670c92289c2b78a18804b00942318079944e288c1498c36804b032c51180a7126a007c1ab8a15004a0c2451980d500f239a426984d7015d01e600f8079020d03560658a23014e24d4012801f020e41a450a80d509ee03cc03cc07908a6289c2ba81c281e7007c1ab85fb1cf1009650a80cb1446029c49a80d5003e0d5c01280f3025613dc2fa8e7a8257032c51180a7126a0d5c1ad80d5094610c450a8a2d0952230c045801f020e04ec07a810113be1d344d582bf1b7903ce00f810700f21b748c440d5803e041c2898a23003e0d5c06a80d99cce007c1ab80250bea39d206aca1501aa288c00f81070dea0d741ad835908461aa4516802501b211ac2298559111e283c03c8a1d0cae02740798a330e623c044ef89bf04f2086418382bb06661f542a9825081e7007c1ab84d30b8e39ea06cca2d076a2ccc00f81070dea0d741ad8a270ea21d1c9558f01132a0c844df40d59446032c00f835706b2) (ReplayFast.packedGroup 6 0xeda075c04b007a02241e28e290a4201c410884508113022469c40bb99b211444f081b500950226228804b0b0e180c69a834908a201c486c804b0c06161c69a808905e243fc76c810b1a521ffc6938f2b075e29ea038c451009600f403884530376374421583c101d637d41f084910a0a165c1bb8dfd0ed6408c0ce841f122602ec7b0810508b61b22075c45100e2114c0dd8dd1007e03ac6fe90f51b420e347d58ee681d7114401e807108a606ec66c8dd113c21bd428888651b1a107c87a854101d636820ddc9e100960dd401e8f3d0b0e180c0eb83c521d238a48268dd5072614ec29a86ad0bfe287c2078dcf0a961ffc1c6407188a2114c23a8dd11bde336422889e1009600f41e480711bea0f8428481b51bfa13f41f387ff0fd20ddc26483a70772126c24c854d20a229948c28e98836b142430281dc80e337bc0258451007e0d44265858508d613dc87f857b0ffe200c75887e90ede28ec7c08ee720c613240ef81b5037a06ec0858da10866136c2a684a900e209dc79588cb075e038c13d813d180101c626584ab041601c446585e9174a0ebc2378461027a29ec55f8ba915da01dc6c6407181e62e2c6c6846100e22e32255c20b09962e3c5a144a988a23ac47c0810b007e012c1a8860504ee3cac36d86e1075e3e7c8e44475809600f41e48f3d0b0e180c0eb8dcd08ea373c2ce83e109fa3cac7ff4475996a161c01f803d07920d442c284f7090643fc3ff8eb104ee3cac7c08ee707460ebc1d88eb30216365c7df867b044a03a40704453809600f469c8f3d1a5d1146025803d1aee075c2288d2515fa114c87485ff1af5114e01e804b1aee11440eb8c9d1a4a180c2c389e11ae6304c87f92271aea13d427e83e11af60d2c48186df03124ae40f484ef09d21d3c335912c88a33cf46b643678c020d9a21ac4f723d90e7643180f2861b109c8d3404b80960c346fd839d1be2438c40088a70bf6338466e803d0792143c2bf902d1ba6104e20f8fc0873b012c1868dfb21c61ffc3f488010bf60f241a88d79007e3d347ee90630626086604f857f151a3e5489d8218866700bc8d442f39a6a34bc7778d3681b303dc15280e280970c346bc804b01b234ea025c03f007a0f240eb82f31ba634ec57e8e5d009617ac9138df709ea092c1b2852115023eec759928485e700f46f881d719c216440d78375078600cc4d9853d1dae49541798d3b1d4a012c6c78e9b1d3211842288df70b8219ec27684a90216046c6a28da2861b3f3422942f38b12461206cc03d13ea16440d78fcd19c2374c57e85ff1f3a37fa025c591035e00f41e48fcd19c237c427b848321fe200472e881f1ba60f0c29e8ed7080a3a6c256868d03ae170201ec04b01b236cc87187ff0fd2201c3fd85fb079234ac01e8fcd1e4e3fec6da854d08660bcc6d88d691e9a3f7408581df13ca16646d786d30dbe36dc27e86950e3e15b485242f3809603646d985fb1a562bf46d490e3100236cc1e4835105e636bc87a91ad1b250bce2658db307920d4420940d980960c346d780d91b6a161c6b483330bd617fc6db82f31dba36c4290839d042236a21ceccab194e443a199c04b1a5635a406c8db5061a36bc1e483331b620f841db82cf092214146db83770ed615748114333809634ac57e8da91ad203646da830d1b5e32ac653820121ea36dc6c9838d1f56417206cc04b01b10c36186804b066636c41f085871ad20bcc6db8ca30ffe180c79543338096329465483c921fe13dc40387ff0ff63ac43f483331b6e17fc1ce8d2b06f23fec0d181a90ada10d46b48f810226136c12887230e3e1f5434c832e814f029c9224333a1fe1ffc3f48eb109ee0c340258ca519520f2437a860106660de47fd8553086a0e740d4856b1ad228ec7748513069630621ced0ff1ed60cce0258d2a861b012c6da80d99f9a34aa025c3c9061a3e941ce8f3b0ed63ac43f48ffb08660ccc7c0810b095603640258dfb1bea27946f7404b81b212ac1868f3b0ed63ac41998a3b03be1db43ef8e2f07921fa41bc854d0f3e069c02585870c06178c1d183e11bda373c8aa8dc10296072c23a815d0a4208ac7528d8a80970364255830d1e761dac75883331f02042c3b687df1c5e0f243f48ffb08661dbc40181a7073a00f46e98df11bee0f0c24884b91bfe17fc1f684f5050644a448980f9083e13b46c78dc501d2368c7b0805d0456012c30c907289730c3479d876d0fbe38bc1ce8dd3078612ac6fb80d91be21dac75883331f02042c1e487e91ff610cc30385030d72235c2df85b90a42168206cc4ab061a3cec3b58eb1066628ec0ef876d0fbe38bc1e487e91ff610cc1bc854d0ede200c7d281af034e328c85283e70bd613d42b085e10ab2196c6fa8dcf1bf2161c1e1834b0db61b842f18253075e370425c92011d3e085452a853301b23db225cc30d066612e42724561861a3cec3b7880307920f9c27a81a7066642942f584b9194612ac3b58eb11476077c7c0810b0eda1f7c71787e91ff610cc7d281af073a37ec6708dd31bfe37dc1e185610696235c27682531b8a16842df85bd042a1c942998f6d1f0603660578e99080611e4035813501b1168618684e5839211d2255c30d1e761dac19983c90ede200c14983e6840b35d46b982051af50cce1868fa51aee12ac199830d1e761db43ef8e2f07921dac3f483790a9a)) (q (ReplayFast.packedGroup 6 0x11d61398d7a88e71ee42f0446f87960f3c7074315844a0c5205fc02f0472040405f901c80e30d040eb8603242e1aec0b883b103b6161c03886010d762b0418182fb0db644c2235c4f90906400221ac801103e10d2229c6c523cd1146899915e885b34b4693842d1a5d10de1f081eb0a361d82190c14b039608ac1904315878a03e418a442d8a5e08ac0e590b4883b1a644b688088813180435d9168873f03bc44e439b874228321bac5bb1f763e6a1b0c703167107160a5829b0396129402e81c4862b125c6764097807a35c401e83611982075c1ba8587012e0f14874904d1bd602f41cd8de5078a38a429a89e1209a1ab4444850f062a3ee42048ef886fb0df407343618c06161c1b09155012d0d8604b839f007a35c401e8dad078a0d8487a8dca86c303e40a5803f092e0d44297850f1f7213142028f3f06c2016c700439f807a366c1cf8096882319ec713439f883a104401e8dbd06a236b46c38d7100ba0a6c0a581cb073d107601e8d9b078a123401e8d71007a36f41a8803f1b5a37946c3848b0949104e06282f088230f147aa440f81de366a206c7171625091e1e282470c9a1afc263440981d234cc6cd80d11b0d0de628791c31796031421186b9178d0c5628783c50846470c5e580c50f7a0cd435686b9043e124c127847f0ac60e4a178c1db036a009c93642a988121034414420f88b6103a069c4f91bd5025e01e8de3041e025c00682f106ea494c30180d305520f5401e8d9b1a6636b45d78de485530f0c752858707c2409456086e51c4a3db2069d2530c06161c01e8d331b5a3cec069876a841f025c00683c305e20f542c3803d0c063cf46608d871b5a34cc79d81a70eda1dac6a1879f1d621fa4795810b1476418c1bc83af07c2077c219854d1bca17847568d9b041e36f411582a9039242fa154c3c31d3e480429c85330cf60aa4312420f81ee094c20840d39d623cac7c083af0a49025e18a82f1007a0dd41c98dcb007a104c6de8603007e0f542c38d331e0a36b404b8de5041e366c077829b021a034a107c02f03ae00fc03180f5041e254204bc03d1b7a00fc1f08faf1e56025c6cd876b0fba218c14d804906ca15c45fe44138c06161c01e81d9020234cc7828dad23021f747588f2b041e3e041f08d9b021a37921bec8631f250c56178803d06fa36f46e5803d062a34cc7828dac862b180c2c3803d03ae361c76c840b062a03c43f183e107623b3c6f2868d21e50df60ec86030b0e00f46e58d8708160c541d183e10762094c6f2868d06fa37aa208c8cb01c505d628e817487eb19ec39486ca87af013c031802c86931ca47eb43159e5611da186c04f1ede0d72178c03d1ae10b3e50483648577098c3dc87608527379c2b38dea84ff040c0628033078210b491b88950a1e0cd44fd83d720a109ee062830c8317013c0c542778a1a09fa0c5c063001a00cc0ea82390316470429b8fee849714dc8c242198b162222108c02f23c1083e3f484c90a9a3ac47c0810b1476077c2c386031e5617841d78eb30762196c33d822501c10816062916e83bb075490241b58472040480f41938846470c28784791e2205220c5d17b083a4512075cb4f0c49031e294820e81771a6c293859a81131224208407183b6159a025c9b308c23b5a01ec07121c601c42bf818b01d6031c28780bb01122784025803d10021ffc4538eb10fd23e04831810b086627946688df90bfa2bf42098dce831703ac063850f094602ec044807100960f2416786050696333c66590e30dea0f241a888010ffe200c5468eb10fd209dc3b78a3b1f02418c26486db0dc2062c0f1809f07ea10dc40d88170f361f1c416811509fe032406682b117ea40d4026c279009903ae03890e300e2012c01e80bb0afe031c28784a3011227841e488010ffe229c3f48ffb0866327410285fd15fa104c6b640c780e2438c06380bb00e2012c1e4835110021ffc0758a8d1bda12041f0902881d70f241a888010ffe3ac43f48a3b1f02418c2fd81e30431031e05d808900e2012c1e483510afe35d46b983e10a12031c6bd85fd09fa064c7d387ff090e1fa42a38d66818f02ec6ba8071009615fc1e4835114c6359c7ca9268817701c41e4835101d602ec287808900e2278401e80c7193a35ec2bf85fd0a162bf44008d6d114e104a063c07121c601c41ba857f017602241e4835110021ffc54687e9229e3fec6b384cd21ea031c6b640eb83ba1612044c1b50a1e012c0da808900e234dc69283e10922165c07590b081133494044807083bb2a340ee9061205e1ffc26c928a83bb1344266858e83773a643728c02836b02ec69281b500e2012c1a88d351a6e34f42bf83e10a1217f418a8481216106d64f0804b0c0a0d2c28991dd036a34da075c5fd1a7902ee1a883c900e21524044c0890ffe438a044c0710b0a0f241a88eb10fd23e0483184d9151901c6025845100e2022457e85eb017606ec0ee8df50b2e03aa0eec0710112114457e85eb009602ec0dd854506ca03ac57e803f07920dd4063829308e506ee01e858703ae0f148748e29209a129c29086ad057502ee0448071037637bc60990ff244e37d427e80bb1bf906f63728a0c837700f40eb804b0b0e02240388afd0bd6114401f824b06ca14847598f2b08e503ae2ff8dfc811334e4044804b007a03ac1e2904d03ae43a469e8d37017a) (ReplayFast.packedGroup 6 0x292100c063005e27840eb81a5012a023400f845507120074020922902f1079e7c9831d042906fe1ef85870c0640940df81eb08bd06fe8968f4510f50696031804f047e08dc77f8f731e7e3d141da85ba833f2d6c5b082c916bd058601b83d920461dcc02a4153886a43fa02fc15300bd057e297913e82bb218c36b82aa821f047c37484ec80770f3c70d40078076001c6d6403b800e025c01d8dd681d73bfc79b403b800e34cc0d3810f01d6372c0038d710f56366c6608d33197a00ec6f2810d07b2350a087c0eb07be001c2c3860313c240946e5810f03921334003858707be2784301902507863a7c1868d9b1bc634cc6f2815d1ae1043e07580071b960f7c2c38603204a278426680eb000e372c6998de31bca35c40d3810f1b36057682e810d0eea1e346a28f471b0d043e1ec803707860f7c2c38603204a27841868e9f03b2408c6a18dbd02961db43b5810b0f3e3ac40ae80550456077c6c3839d1f2503ae0038d3300733c146b84007812e00e46d580391a5632ac0038591035e35a41e7803701d63ac43ff91011b5200ec6d8820108ed03ae01c8d2b0b2206bc0038d69006e180c3d58d931dce411c6d881df033d00e601c80971a6200e42c881af000e34941e78cb71a5a1eac6948c8901d634bc0a581cb053600ec69b810d0916043c0ef81bf0f5a1ebc3c8877b0003035c0008058821f1eac6948cb71a5a16440d783df0536180c64485870bc63e4c2aa89ab021e272c4de85ff06ce34f2087c3df078a161c79b8efb0a72271a01dccb70c06161c1db849102c2067c01085390a6642ec01d40eb8072001c69283cf06be14bc07591651a7903ae65b86b9238610b201dc0eb0d5a460a01cc039012e35bc0d390230eda1e7c003803b1b920f1465b84a71b76052c8ce815d0a4208ac7528d848077069c2978a891add00e60d2815f000e0f7c2c38603204a32dc1e587ab0b2206bc2e281a704a60804167838d1002200c3c6879f0f521dbc8118ecb1936325c6b58d670006000401c803b09160a6c06b810f039605740df822903cd0b3e6bd90d11b49094e6b690d11b2d057e00381a50b2206bc3018cb704a6069c0af83cf006e408c3b6876b0f3e3ac402a81df033e37040a581cb02ba316c11585211292362a0afc7ab1aea35ac6b38161033e052c0e5829b0a42077c25c815e84a732dc3018591035e35b46e78db9034e05840a581cb0a42316a0d2c007196e069c717852f0fca2a243d18d6b03963e3a0cfc3b700420f7c2c39025078a3e4c2f186e50aaa110c0754161876e008c01083df0b0e40941e285b90d7e1ab428f80ea81e700dc029810b13fd001e0038d2b000e36bc00380971b5635a40b0848309ee00dc1ef8cab0b2206bc2c38603033e36a41e190ff10021ffc40f8eb106da4174823810b1b26077c1868f931d3e16e40ec868d1b4e218c25880f301e235fa0cfc60309ee132c01b83cf02a63eb41f3906f1b26042c40087ff016a1f7c7588ed9208e35fc0ef80f301ea3e4c01a88ca82c3025c6d586031b6235a46558591035e05842668da882c300dc1e783df194a32a4880904700a6077c18984e71f2636dc36984fd0bfe328c837913f214a4504403809b0a5a148c0d481a30ae6101c3fd87c70e3e1a4430740358696451a003c19f000e34d46b980351bda00dc1e78cc907be16440d78587034e3b2c6a1876d0ed61dbc08687df1d62200c6ce8e2f00aa0e340278dcd03be37cc79283c3061a180481584a1093e131a01ac037199216440d78ecb0eda1f7c71784cd1b99001e0cf800702c2069412983df0b0e180c8128591035e069c7828e2f0a5e35d43da8f8b059e200c0e48035194635ec0c481cb1ad60d0c28392592101094e0038161095606966b681a51b9e00dc8778ecb0bfe1dac6ea8eb12552139a0b0c007033e0f7c2c38603204a16440d7816104a613346ba4253834e0f7c2c38603204a16440d783cf006e43bc81185ff0eda1dac3cf8eb100aa077c12984cd1bf1094e1e1858709ce094c6e08f630642362a0b0c00721fe200c3b788070eba20043cf878d090613dc1e583c30c06161c0d381c31e9e408c0018001000a00e405a8409056607641298e9f1f7e35ec29085ff02c218bc2bc44099ad6072c0ae822b1aca00c485181cb1ace0574113921085ef03c490c4007833e0bdc69b8d2509b634bc1e78e2f0fba1ed440188091a7a139c2048a6303be34b469481cb000d136e1ef85870c0640942c881af099b20cc1c8800f0032157a20ec48701de107217bc2f7095634ba17bc2f71a490db61e78eb10fee3da481942f7833e0f0c24184f70b2206bc83087ff099a34f41c88f6306da349c69680f105ed13361e183df0b0e180c81282531a5a12a4694804f061a145474f85b90cfe127c0f984c78d6618942aa85e2895303bc42e436d87860f7c2c38603204a07641f88e9f1eda14cc29c841717820db2162c1d920fd067e04b819e834b00dc0e1419f9ade37642548d3082a7043427b8fac80bf0d3c01b84f721fe3eb44008803058a044408987df0ede0d8c1b29023080e06940cf815300bd12a601b83cf1d9643bc0e1876b0952376c7588aa309cd070e0e18eca8973419c3ce44aba1be38ba254c5ff1bc1129e9218daa894b102c52f449b9ad235b46ba8d7b092714bc88f838c891b047472d4489977a09aa23bc38d1b6d))) (q (q (ReplayFast.packedGroup 6 0x387a04cc067014602340d080070a760f7c2c38603204a27840eb8f3d02a23bb4054812d051e0bbc0b38173245207d404c8f931fae4a8c860861d014216541be8af115c62b6c6438aba86fb371c3fa85ff157a321c58e42ef83ae180c177835f8b6600443b183a1004605e2177c2ef06232bc457591a115b90bbe6e38aef0bfe2b5490f8b350bb62e42096c1a113c22bcc6e08dc7025a059c0b9922921660bbc0508d6b1b7e17fc1838a031a3e387a096c21503be35ac6df82d50bfe426a054c067000e3bb4051808d07be161c301902513c2075c925834b15e6370405480110d4e427409681ad02ce48a47a2806916120d7a096c1d7025902a61a580a3000e0f7c2c38603204a27840eb90c1025a059c0b992290152028401a412d842a077c10084f71b7d023600383df0b0e180c81289e103ae00bc00f81eb1f261b9c096401f805e27840cd808d003e07e406140a380ce0f7c2c38603204a278400381d71c5216ec1d58ef101460c44084802f22c60f440cd8a6906fa09aa1e8c1eb023e4a4a1dfc1ab24520df6061848c8623028c03380070c06075c2dd8e2907560f7c2c39025062208fc1df81a106f90efe4f0802f22c6066c53480fb023a2842188c0a300ce001c30181d70b763bc47dd83df0b0e40944f0817b035a0c440d08367112e0e7419d9229076f112c08e8a76873b2bcc6e385ff166a2c44284871b16490d9e0fb84e686233fbc0178181004e007c84040a380ce001c30181d70b763bc41ef80a3021206841ce8367060a07ac19d8f9315e61b841888dc70bfe2b9c59a8af9165a2c4413ac27500550e760d0810906fb2e2481e8375835a07c21b6cb17161a1c6458c436780ce028c003860303ae16ec7788fbb07be161c81289e1249605ec914835f834204241ef85870c0640940fb820d1f262bcc33d8fd71b821acc31280690892100c2028a031b7d028e301800703ae16ec1ef802f01460d7c0f5823f1f2604d40c0906b0dc210421afc0a3000e075c8b1802f1c520eac30183df0b0e40944f0819b1e8a29a413580c304530494725410798e23b8c63487031831028e00381d722c600bc03386030b761a3471483ab07be161c81289e11e7a025411f819b1e8a08a407d8a69005a268c051816508e2101420c81070d4e0b0a190c0ef1b490b0e1e5810b02a634d416183e709f637ca161c8010ffe1f7c75883631f92382211fc60303d63e4c37089d28453001c1ef81d7012a458c01780670c0638a41d58587204a27840cd8f4501f600b453480a3037e0594238846703e1085e59386ff165507c65698b2f0aea46f204ac02f22fe02520cdc02f0036009c030922902f208dc1359207033503ee0178a6901b709ac7a28445018602ca04ac02f203e3fbc04a8455003e0e22033c3df0b0e180c81289e1000e075c9258067077e12747d78a630236037429d85b301ce097c1128b890f8a1b940ad85df0d1613cc6e380db06fe0c846c880f11be5039e08d849d07be409407091d310c604f46c440dd8b0e180c81281d70b760aac16b823f036e3c22052c229014a085c5ea82bd17f1019e02783df0b0e180c81289e1000e075c79e924b01f607c45c482d701ce004c0138067245205f479685210a760d1c77f8215002e037409e88e9061a0d5c2ff9208840335ac16a906081bb001c1ef80fb03e20b5c4f085870c06409407380672452075c00980271e5a0d1c10a81df009e492c0be853b1dfe005c8fa852117123cf41af88e90292042c06e820106ae2bbc2ff82c286bf001c0eb89e101f607c41ef82d701ce004c01385870c064094033922902fa013c925853b1dfe005c79683471e7a14845c4813301c6218c3a4815b06af37e46ea91251be50c8658d8ae105a22c320adcc25190a31fc0ad870b18550b5e0eb860304aa079c81e82a782e216ea073cb89009e0f7c2c38603204a3cf4925823f0a7647d41da8eff05ae049409e80e72392218c30e82a685af0f7c2c38603204a3cf41e880e501c218744318133054f16542ef838308fd08fe0eb823f024a0dd20f8c3df0b0e180c81289e1000e492c12f82ab0a763bfc153800707be2784155825f009e161c301902503e20ab60d68f4506d107c62c38007249627841ef8603204a0aac29d8eff04be07c40eb8321000e0f7c4f082ab009e492c2c38603204a14ec77f801704be07c407d81d71e7a05440928135027a04ec07391c9239e218c30e85df0b2a0ab2166c2cd05ae2fa41648c1c855b0c341ab837f059a0b5c6318acb18b20ab45f442d785ae0b445e842cd970a2edc1668b9686af2f645cf82d718810c866e083cb024a04f409d8d6b01ce473c10a8dc703be13ec1f382d58ffe3ac482380371a590aae12f85870c0640940eb85bb1f7605ec0db82a783d604641be41b7a4521f6c0db425f8b0e180c81281d70026009c033806b02f2060484e81ad2452481c12f41f1800e013c1ef85870c0640944f081d7249608fc29d8eff002e0f4485080e501c2218c153810b24e6179479081df068e04cc8e7820105aa07c4155830d861a13ec27b8df2861b37b427e8df885572ca416b8af6840337046e383cb09f635ac8198eb10ffe48aa07dc3df0b0e180c81289e1000e075c925806301ea080411f81eb023214ec07d8f9284a7075c2dd823f207a06b4784423f86ae16ea0f3c60303d6079a114c32d250e) (ReplayFast.packedGroup 6 0x8a20dec1f907be001c00b81db03ce27842dd85210b0e40941e18151012a0cfc18182fb024a03dc09e8135056207bc34381bd055a06fc9098715047e314a04acf451efe09aa00fc0170202180c00f8017000e08e40ed83df0b66025200fc3df0b0e409400b800703b608e418183010632007a16ace411d0e129473442cd879600dc880905c8593034c60742c7972a2e0c15a8b8a85870c445778dc6856f14ec92583df0b0e083c1dd82b721390b065798dbc856f111c27542ad86ae37aa155c01322ed0a9e37b8c6c81d7013c0754099813236f214bc01322fd0a1e1fe83f908f106960d28bff17920b1c5ef4253a412094c63787191839097e5f7854f17c9094e38987110e16306a11fc71d0e0a30b2119cacb19f22d5a114c6f90e22307a100c20104522fa438e8bd484531be43888bea84032fc45a68be317e60c5c5f241bf95862d4467c8c08837b2f7c5f08b4b17b20c5c5eb41a596362c041608af481b7051c099832b01b5066e1c78457071506266028c45167e2cea0b5c429012104b6017804f00c629a48f241298cbe455a093cb5317ba0bf45fe40e78082392a06ec2bd17ed034e16482b71799019e1ef85db00ce0fdc1c740cb82ca05ac01683ab0b79030e0618dbc81670ca419285e4810b371c1908df280cf191478e401787be001c30181d70166005c04281e7047e0a9a00bc0b3000e019c6de83df0b0e180c81289e11e7a492c5c480990196042402780d30a761f1477f8125027a005c3a88deb1756372c6f18de508d6361a069c1d70c063eec06e40cb80ce36f404c80b31712001c0eb860307be023c29d817123ea1f1410a80cb15aa04b42ed80351bd6056c2d9839a8197001c059860300ce075c04781710a761f1410a82431b7a02645c483df0b0e40944f0924b0266032c2d980d3141a04b41d040d3939e1d3c12c88c71dfe0e92065c75115de37aa04ccde301e2361a047cb8903ae16ec129903d03420dd2042c0b3000e0f7c2c38603204a27840eb819b018a08dc7a28085011e180c00381d702e204941ef8587204a278409d80990429023e4f083df0b0e180c8128007046e3d1406281d7033600bc71483ab14d208a4135408593c20f7c2c38603204a001c05982371e8a03140eb819b005e019c6de924b034a023c7769007018602141da80cb2182233445b86a70cf61efc4c2408593c20f7c2c38603204a001c11b8f4503ae066c0178e290756021401640c3881e378a059c0671b7a0f7c2c38603204a278400381d7249602cc0f5833b1f260ca437088630dce2bcc09a80c30212097c155853b23a5030e01780c30b7624f44e240b3800e075c03383df0b0e180c81289e1249602cc069853b024e0424027825f1dfe3cdc00b80e7021236f409d8125027a474c16691cf0145049e0038dbd13c2075c30183df024e04a43ed81bd041a2bca094c1d70c0645740c48129034106f60eb87db06be0d2c579418983ae180c8ae83111dda04a612f80e0824f36f4098813315e61f6c77691cf059a046c05140d38166001c0eb80671b7a0f7c2c38603204a27842dd8fbb01ba05ec3ed810924522bcc1a581f51f260edc7eb40b3800e075c1ef85870c06409400f89e1033604ec0928135031206b49148f451c95028e6f180d31bc9023677f80e0810b05940f8406787be161c301902513c2001c0eb8067014614ec0468109005e02cc040808b02d205c4042823703ce3d141e98b0921823c3c353867b049e49cc1358e4b088a04a423c40b3800e019c0468109005e028c1ef85870c0640944f080b303d63e4c09a86e7018742740328419012502ce0038067011a042401783df0b0e180c81289e103ae066c0598347024e04dc7a28e4b240e48ba059c00703ae27841ef85870c064094033808d0212066c01780a3249606240d681ab24520ab47a280c32182024c1df81f70165032e20c909c8167161c30190251f263f5c36d8125019602ca0c4c02f13c20f7c10a8179024a04d400e921b200e0a5c04cce4b240d0236003860307be023404c81eb06760b5c7c9886303110266033808d0342001c051853b13c2075c301924b0b0e3bb404c81bd02e22e243e2821507be2b5409692a70bb6083c1bf83a711c106f603380071dda026404681a1014614ec1ef85870c0640944f0924b03120d2c14782ef245207d4225811d1f2608cc53b41898132019c04681a1000e028c29d860303ae2bcc0c481ad06ce07f41ce4189800e0f7c2c38603204a27840eb821503be35ac16a8201079e13d41f485ff1b8e09cc0c48d490d4e111c84e409980ce02340d080071e7a028c29d81d70c0602640b887c5050e090c10a825903be052427a85130a4208041ab85ff160e2b9c15b8b10811b028c1ef85870c0640944f0800703ae00bc046816902e208dc0f38f45033600b486081bf05863e4c27381bc858727840f49207023a036a0dfc603000e00bc051808d02d2075c4f083df0b0e40940b881e7033608dc7a2802d218206fc1a58fd724e604c406d41bf8c06001c01780a3011a05a40eb89e107be161c812817103ce066c11b8f45005a43043468f3d00ce08540f492070186036c2228471037e04cc1c7840508ce176c3a7812d0586268a096c8af11990266051800700ce075c79e860307be02340d0809903d60cec7c9886315e637046b580a99b7e0c1c5018e470816)) (q (ReplayFast.packedGroup 6 0x8a48fb816902ee08d40f49207015a01a48e48dd71bb634c46b78d99059a37220f3c3ff022d074e2c383a30b562b020d2cddb09f6375a0cbc4671dad04fe6848d131a2a449468b4139827a11f2097c2fb014a02aa04ac0071e7a005c0eb86030762161c2dd8ac1057614ec82683c52182025c377861d012902ce09f813708f902561c988cb0a42025405580b301d604ec0a08147034a11f40b48177022f02c422640eb814a49ac0b88b6d042a065c01240b3849e0a3c05240ab9b7a397c6e091251cb102561a0923905fe08a42ca813d026a2f1a033c13b028e1312015c5d10715005e00b83c5000e38a401583df0b0e30ba015c017000e14ec1e2924b07be161c82689e10d5a26e44e3909d1112008478a401f98d20a9c635401983b6482a00bc01f0a12005c00f83df0b0e180c81289e1000e492c01583f11c52413484e853b056e111c24c820f016613a401080190806019c1a0811d245247da015c007002e007c4f083a707be161c301902503b6492c01585bb226a1b043578625088e2ef4275810f127100ae1ef85870c0640940ed924b0a7616cc01584e322120a94112402ba2c20d041d383df204a00ac1a083df0dd21b94158862505fe111c09284ea80570e9c1d583df1b1213a42ef812501560e14015403b87be07e41c38094803f007c1a0801680570ed4181401f800e005c0ed801f16fe3cf4714904d13c21484015803b017a0ab201dd24b07be161c30190251c5214ec07583f1213a41340ed8b7f1e6e305420083f900760e0c1b483b503ce0ac4065c13d05f100ee1ef85870c06409484e843d0022076c43d801d0076032c2f281eb04020ac411a82f880770bd409c81790f0e11ea015c00724960f7c2c38603204a278400f8e290a7603ac826801707e2076c5bf802b007603a406585e503d60ac408b82f9047208ca08bc5870c060f7c00381db16fe38a482680e9019617940f5924b204a278429d80eb07e242743368f370802041c10e82e88197076c7eb88cb05da079a01dc007003e38a4290801703b62dfc79e82ad0056180c01d809f84ea0bf201dc00713c20f7c2c38603204a007c714801707e24274015866d1e6e04d4143402b800e492c1ef85870c0640944f0801f1c5214ec075904d00221a34290801707e242740ed8b7f1e7a093c44b90b3052a0b1412c8179087a05240ef8395003a008c07490071e6e0ab4240802b05aa366c6f18d87203235c2015c151061a17fc6308ac716aa2f944108c56803f001c00b81db07be161c09786af0b6616bc35d801f05d64a8c0bd81f50bc9007e003801703b604bc36085b30d760bbc2d7801f07860e9c15983df0b0e164408b8fd7119602cc193802b027a050c071803b052608cc1ab8ae90c5615bc5888abd049225e4140403b802e04bc36083df0b0e16bc81286af000e492c35d81171fae097431281db074e0f0c2d982ef119602cc193802b087a04f407182f909ea050c8fb819d07de1d842a683050da61a3400f82b302a2025c01d88570b2217fc1f688070eba1fec2bb87210cc60cbc3ea87d7102e1ecc0e98bad168e027c21c403b82de0db41c180cb00b600ec2ff82cf1b36379468e8d70859f352c6aa8d5308d6351a01dcb35159e2c4455e8b210cc60cbc04d8813087100ae00b812f0d820f7c2c385af000e1aec08b8fd7064e02cc46581db0b660bbc00f83a70b2247dc0ce802b0076038c174827505ae0a4a13ac275166a1c6c58842758e3a103201dc0f704ea0a4c8ac82cf079600ea167c2cf1bf109d616e80a280570f7c003801703b604bc35d81171fae0c9c2c385af01660c1446586c10b660bbc00f83c3074e09d401580e304662c9c592856f164500ae15982f5026a0ab4015856f18322ecc5f28769178509d61ef8007002e076c09786bb022e3f5c19385af0d82161c0598305119616cc177801f074e09d417a80e305fa0c046008b3717650c062ff885685fb2c9c5928719161d09d615982f9026a00ac17e8c6518322ecc13a8be4805700ac5da42fd8e3215bc60b402b9592319c60d8be704f200aa177c24f051a05ea08bc587025e16bc1ef85e524e6409400b86bb0b661abc360801f074e001c925913503d6278444b8f4504d6189422480690712100c23084691c96045c09281f703e208cc08382e990ae08cc16ec4fd09f637b2097c603025d0b5e6f9821f89ee37e20dec4fd22b213ec8528e16825f007c1d383ab000e005c0ed924b07be161c81285bb0a7606f410f823502d205dc16b82dd05d234640a08f45005a0bf417792a3051e1874097814708f202ac09880e285fb161c81292730d160d6c13542ef8db61b8484e8f45005a01a41ff848885af001c00b81db0b7606f40bb816902e208d410f852107be161c81283c30756079c8fb920701624a442ed91c7049e09b60ad82ac84672b646d2422f98da31ac37e8c18837b001c0de801703b60f7c2c3822903ee1792114c34105f60c8c34381be84030f7c0f592071e8a02c41c441bd800e005c0ed85bb07be007c1e181e7037a165430e81bf868211420dec3c3037a001c00b81db05560f7c0f389e10b7614842c390250566054404b834122be049417d91f701ee04f409a81e905621a1c2ef874d07060dfc1568e4b18220804135826d037e0c3405141bf8c7208bc49087d30f6e3bdc11981bf16aa213463041bfa192) (ReplayFast.packedGroup 6 0x94c09e819b0286038c00d901f1ad6068405440858b76020629082ac805b43042dd853b0a6a45740658007042a433c7fb80b304aa0c7c0fe815b1b8e02940bb816904864874042923515aa031409e8081011611e41c0802c8167001c2dd8215219e14ec29e85210165032e0ed915d019604240ed85bb000e01f429d853d0a4245841a0839301aa1bc4075828d04d903ae91a834123ee47340fe40cb81d6032a084c3c5020a22aa075c65b0cb20d0406fc15b19c9032e0ed85bb0a76032c85c810516063ccc1fd81db22ba0f1408284c521720ef458185bb0762001c8af846102ee338c87d40cb8196162c0ed85bb0a763ccc1de85350a7a0ec400391610682035405881bf23ee05dc11a8ff703da3d141c783ff14d1032e0ed85bb0a7614f48b08341019603561a085bb0a4209540fe80d5042a431c114826c81ab095413283411e2e09b2065c1db0b7e0eac2dd853b0a6a14f429083b1000e02c406591f68163059c0d6890b245205cc058929081971bc4059c1ed04ae07f413640ad816639fc27c8e8081570ebc60a40a78026079a050c711047d025e0e6833081270f242374083809e145a03fc3d9203501a61e289b880cb133476f40258a0e4962011c3db16f100662378e8107b2382a00bc06508320ed4049400780460d2c0118601000e075c0128e2907563cf42c88097002e01a400c86bb0106139c1c981f700fd020e01186010b0e001c0eb80251d6640942c88097002e01a400c86bb0d4e057471483ab1f763cf435c839300fe020c418851d03ee17943708349245206dc05380a103a5029e0b7802f02122bcc6dd40838b22025c00b80690032008c300872503ee3e4a03fc17b1e1225fc80a8c9f014e2d9a012c0230c02005c2c3823b000e164404b801700d20064008852103ae3cf401186bb0d7218041c9802502ce05c406a91cb0fb601fc04183b3027e02ac9148af3014202c409c4083802e008c300802501aa161c10e407f8046180400b802501aa164404b806900321c940d24025812e005c0038f3d072614840eb859100d2006401186a70d761ae43008587042a2abc0f581e90156032c84e8a550fb61ee4560819f075e0a245c4826b087e10647864023800e3cf430180250b22025c00b80690032008c7888007072601fc106901480ff161c29a853b0b66083c5128a1f041215a448b80d51435011630d8a0c804b001c0eb86030046164404b801700d200642c38393004a3acc06f8d1903ea478a012c6030046164404b801700d200640568fd7004a03540fa85e0804b005c2c386030b22025c0348019004602b47eb8ac10766001c008839303ae3c44012923506820d1c0a6819903d2029c7968179243e01fc041847e8047001c79e8017000e008c30181d70726025c06f859100d201141f08587204a06ac21b92291f7614241f0814481bf461c0bd4045800e3cf40118007008a0f147144045802e01140038393004638a41d5860303ae3acc2c8809700d200643c385871062147412086210c26186c3658175086241b40a180df08f605bc08b40df83ee04f42f288cb05f1011601180070c063cf40eb817b049e032a011c591012e005c0348019000e161c29a853d0a7616a42d98045041e008c3c380d50726289406f8a1e8047001c2c88097002e01a400c80110b6a161c2d485b30a6a14ec022820f004605e4127853d0197005c10a81e907260092022c045002e03ac06a80070b22025c03480190b5214ec065850f07ea0692065c0450b22025c00b8069003203ac3c380070a7a0e4c2d9853b0a6a092432d867b0ec6271c44489070981011600380eb02e2164404b801700d200642da80450402232c06542018b22025c00b8069003203ac06a8200808b001c07581ab02e2164404b801700d200643c3853d072616a42da85870492232c7eb82f92472099415d80f720f201141d983688493005c06a80970b2201a400c82018b5206960fb85e081d7025c00b80070a7a0e4c2c88069003216a42da85210b0e08540f581e91fae1ee40128ac1049e0ebc1d980eb0fb6067c62480ab0a1e30ea0cfc2c7033e0b242b58bfb057a2f6a075c0070b22025c00b8069003200442da824f02f20074155853d072616a4557853b0d5e069461d846308b203aa0d2c1a51bc102ce27e84fb1d0501a60d78d108033005c003858700d20f8400c86010dbe2b041004019800e413400b8007003201a41f080b30c06161c0eb81f503563c7c2dd40b38c06001c04a806907c2161c812801707860e4c1e28007003214ec560828f0dca4274712843b0682142405990032581006603480190c02452a040c0810211006600b800700323cf41c940198c06001c04a806907c2161c00c801701aa08760fb85e28033001c00c82018c0602560eb85ba8033180c003806903ae0f8400b858715821b9415d80970402093c00c80948403005c10a81e90049006600382ab0031025604a8dba8033001c884801883a702c423e40eba3823d6a056c263063a0c6c2394069800e075c034409590c60292038c171014901a60038017012a18042dd904103a601a443180970b0e49bc1a583930762409436d909d075614848ae90e9025e02ac0b8816902ee03ac10a82891712481c20c80b11e1901a604b80170b0e001c04a860124de41041a583b1204a16ec0e986db213a0aec1d5915d00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x14f40eb926f0cfa16247138341003e10143468045033a02042fa803d072235448528e1081033a5c0a98e94808b075c00380de803f041c74c8391015a00f408b8c8f0fde346a009c01f0026005c04080451e220d1c0eb800700cf08340bd8b730c8e48ca022c1d7000e03b403e808f0102019c0bd804501bd007e00981d70682005c00380ed00fa007c047809100cf067404a90930ffe200c033876f204635ea04ace1d214a358a048cfbb0d5e11940bd8f0905c22e4c072823303e1023e2fa8dfe80fb3a3c70a807d1cdd007e290801f22323752033cd5d1a9a3bbc6b0401f9d2e3a548928e7c8027001c00b86cd0026007c0a381d71e220cec1a38341000e1174106813102f63c243238a0d045a27b430b80fb1dca025200fc01700263c441a082df03ae001c36685210ec619fc00f8147026204ec07180c315fe085c38b87051679007e78882df0d9a051c2ec81fb0bfe04a4952401383ae001c00b80ed00260e4c0508215145e20c4048809e8027001c00b86cd03ae03b4009809f1f763acc00f80cb03ae3acc0038109027a36f40eb8eb3000e185c30d868115e6023c11b80db042a25fc7fb819a803f1b3407685ff00ce02a4083813d003e039c084ca0d0d9605ec7f786131216066a073c133027a185c30d868101c606848b180df01b706ac0fb890b01b6006c0cd40df842a3fdc5b940a9a2b213f427d8e910b9a385a033c6cd01d6041c09e8133003e019c77886811e7e283414b406781c6019c4d1409f800e1b340eb80ed017a14842d987630d0219fc1d083c7013e02a4065c0a3020d02a66de81d7000e04f40998af301c602bc0618215146a2b5204fc5ff02520fac0838801027a04cc3ef801f01c6268c1b280679ba61b546138c0702ae2d62009c007002e1b340eb80ed0d821abc0658091226a16f47dd8eb30826162405481ab03ee019c00980df01cd019e00380170d821abc0eb80911d661b3407680cb0b7a162405481ab016607dc2098fbb226a17fc04f84f5027a04cc0848066815308544bf80d480cf075c7598fbb0d5e1b040548067035602ca04fcfbb000e1b34083809f033a06f2048c0170d5e1b0400386cd03ae03b43468521002214d409784f5027a04cc0a18091027237a42f9801f10ae33040a241398a4217fc89f909907d6200440f8138812308e491c901f0122484415883fb04ce427209cc535027232d40a2c225011904fe07080e305c20aaa09cd2151b9e0b8c6e6412f98e2041c051812989fa456c89180ea81db1e1c91188968197005c36081d7074e16cc17780cb01be03b4209812881cf039c42b801e82531a3427040e7a142039c17080e501c6006c08c812904d5039e7f782f90252466a009c2f505ce04d40928fef065604a4059826b029e039c0098180813f1abc00386cd08ca05ec78482e11726039404f41179d1213e474540ed83ae001c36680a91cd239b470381f70daa07945e240df800e17cc6f440cb802e075c00385ff01961b042d982ef226a0e9c1d186cd0d1a03b40ce81ab03ee06f4083813d0266050c178924107d6200440387ff0fbe212408481290336153408b80df025e413c6f6412f85e6429476c8d64822f038c07090a105c20a8c009922e821349041f588030ede1ffc346801b00823fbc07082e101be0cac1358f1319223bbc64940ed83ae1b042d982ef07520e9c1d186af000e1b34346821508ca25fc0bd81df172647a406a91850a9a027c27a924107d63dc406fc3eb1002207c6f88d8f1bee368c07682e2813f041c174809e81ab3fdc05840cb8d8216cc17783a70746001c366909900ce03ac08380cb1dca066a065c0eb07d6200440f86c10b660bbc0838133074e02a40ce86af0d1a42a406a80df1726038c06540eb89fa13ec73840df85f204f40de810681ab1a3417382e10302004c0de810707d604cc40080e1103e032e90a8dcf12623732059c55b0161019e357801b003a3fbc85482e11726039403340b1825244e41c740a98d5e11940bd8b9323d2019e90a801f966a0d845884017803e005c1e281d722ba019a03ec5cd1aad00b66478d210b9a33a200fc017078a032c00381d70b76457454885bf0a7a14d429d858b005a0e4c00f807c814b099c18a401f8a1e007a016c017078a075c2df858b0b7614ec29a8007152245741d890c1019600b40ad807d80fa371a050c1f700f501f628791c3223a12fc3448889014a096c121402d8cb2093c14683ad0556222478a4017800e00b400b81d70b7614f429d807d051e02561068393246900b60eb8017019616ec29e8393005a001c03e8521246a02bc04a8ec1025e029401e8dbc812b16ec290826c805b16ec29d80072166488c0fe401fa4260284607871518a5005e0eb80cb005a02541d8915d002e04a400d82670c2e001c8cb8131028e04ec8e48ce50312030c4d184fb0bfe007a00bc5bb0a6a0ec40168007002e430419d80b0802f00b41a3833b1e8a43042dd853b0a6a45740039197019602a40bb81690f8a05041eb80171e662572054c02d01960254155833b068e43042dd853b0a6a04c40a3813b011a03ec0d08eed05850256147853b012900b601686590cb6037a016c1d70059022e37886eb04aa18440fe4085832e26ca016c5bb0a7614d429e915d0762032c00390c1005a242c14680af016202140ad8ec1065202946de8dc11892) (ReplayFast.packedGroup 6 0x2ee6c18d6d017603246b683cf006e001c6e88341195e32cc81085fb07d242947c481df03c2078c40087ff033a06a405b881f1d6247dc12880530c0a1e646ea81151e7201dc80640bb879e001c6e8857f195e32cc2518d97242a121c81085fb07d242947c481e110021ffc0d488a7151a293c52b909701760d541a9829f0c1d036e43b8fab1f9d035601e8dd881a70e9c37140018916043400040cb93e21fe428540b989fa087a059cda71b62364c2548d688163121c6cf40af8aaa17a2056c55106b102a61e783cb1ae9029e294913e814b19ac4e740a3847a05aa050c77d2061027e0e782d2812b1364488408b872204047b18031018a09ec21388f507460dc423f801b14b60e2a037c67700de401c1d183af0541021601e8d6e810304d4261407d8722144c61e407b820223d203ac69d01e2134a037c5112345005608c82a30029019e5d98b4709ae2efa025c2f90581009e01380a6808b1484761402d8b1a060a00fc6cf1dd614fc1b940138026007c03a802d0d8a27d46de8d331ae243d407e8d9b057e361a00fc02d001a001c02586d500ea01bc022801f0cb6019a00fc6f519061c543868c27003e320203ac04b0daa004c37a800700de028c022406f8be6012a033c41f078642348a9404b8026001c6f4401fa4ea0a3c29c91528027007c36a84fb0025011637a807c802717dc2c881af0dea001c022804b0d9a00442878147184e04f459c86f500de0b2c15c8bf3180e191c009404b8bee001c022802d07861bd4025806700ea1bc4341919704c63b842dc86271d7a02141f18391246901d60a3815a80cf022c2368c54808b1bd4033804500f5007e2ff84fb0dea001c03a81d7003e01ec10182070d9a16d45b8810718ca093c5f281591b69007e2ff802d003e143c0038df11b8a1a6404a407b8dea081c03d822e80eb17fc016801f09f6001c04089f50a1e01d2040c007005a13ec00f85ff07861bd454880810d1a025601e8df11b8a377c26980f11e8e363a03ac075176502062dd853d00ea2ecc0a38b9880eb0b646e2401f8bfe00b400381d909f6007c36a806700960acc1e186f503b22a441a086d509f6019c037cc27027a050c0998b39159a2d6413c830b01360cbc3ea899f017201bc03a807717e6317412284610101007e2ff84fb0dea00b400383c303b22a4400f8095009636d46bc90ef1a7502561a086f5020e0764076408f878a1b140ec915522ba10ba033c6f500ce31b419686cd219e094c94d8214810b1a0c375868506b901f663691970d9a01ee045825280cf31b48cb8c18805b1bd44f08011005a019c03e80850dea2784008802d00ce0f146de8dad1b0e08ac6f280071bd21b546e586f500f614bc2f98c7b1e5e2fca042c007005a1bd44f08011010a023a048c037055d021604286f50936124c2ff90ef1a6d02166e78dd309f617dc6e78dd30daa0212047c02d0dea27840088db109f6001c6da86d50bee02161e286f500f648ea03ec50f01f901ee34186eb0d9a49f2033c3c50d8a04140ec915d115501163668c6c80730f6c0a5858303ca072c542402d93c21bd4008800700721bd44f08011005a001c2ff804502be0fb43ff8db51b623bbc6d740458dea36a424d90ef1a5d00e66e58d33007239542e68e048053026c014402da2b203ac27d84fd1c2e3c1472b401f878607641a085bb152216fc29c815b0b1607f41278255037d00766388107003a1c6c3848c80803b041c6388c270e02308a00bc0f70329005607b80e280271a0417086ca8023075c00b800700261b1435f89f5002a0044177801d068e019a00ec1d7078a16f42c48eb30d7e0bbc4fa86c50d5a001c022802d121649844188393111210f4058801b1f85004600b8011002627d400a86bf0d8a1ab4003801d1e2200b403d820d003d01ee84e85350726143c4448ef9087a04dc23c402d9a1e325467585cd1a45007e1a38535078a075c03d9235155e487c772813b138e4274796841b0981007600b801301221b144fa80151b8e1ab40eb80070d9a03b403e801d015e2bcc25e84bb026a04940168393003e0cd4379402d9b8e0b1c0478126803b075c0488535002227d435f86c50d5a001c10a922100f60e4c287801d01aa0dec00f8af313f6108c81e401f8a1e12f455b401d803600748d48f2c802b005c00986bf0d8a075c00f802d041a0d1c0bd8f0913da08b400a91a8805b005c00f82df00260214003850f1b9604ec0168ef8810b169c78886c5078a17fc05e850f026204ec0a0916d1df2197c32e83350326101425a835d078e3fe4172820d15a9007e00b80130d7e1b1435683c503ae001c076801f1d6616f42c48045035606b44858831072602cc00d800f1fde46a481e4045842a05ec7849221066640f200fc00703ae03b436286cd002214d404880851b7a011410a80af15e612ec2ec8c71003d011600380ed0d9a4884022850f18e1021604885350022001c0eb80ed0bfe021410a81ad0089024636286ad1de202943ed4085800e075c2ff8535002203b43628ef524420112040cc0f18a21c0c62a40458d7e1b1400386cd0a1e17640838c49003e450c81e8423066a09c200fc25f01a60372009c1d7000e005c36680130a7a26cc76b8085009649bc33e85891c4e0d0400f80451d1e38547468d5701be07940ce8160808b001c00b86cd002626cc76b80850096)) (q (ReplayFast.packedGroup 6 0x40c8e18bcb114648c40628c7513f6322c12780fd08f201a477c837f230901f601e8ddc80930124042803d01b6377a024c04900f901fe08d916c80fb01044f0807f01aa0244042803d1bbe32e46ed857d0be2107c87a850f1b3241743ba88a71f8201f2048c08501aa00f46ee89f51b56107c2879277007a377c01b82af1b7501fe02089e10122278403f9241018235e46ba857d0722275c6b488e31aca0dac2908f65001e107c1e090f500f2359c6b581d123aa20d441c914d0f42002c0b140c18722275c01b80c11bee039c6d840c19eca003c1b5839111c6107c1e090f500f203046e28d8f057e368a060c36b0782107c7b2800f072201e487a852113ae03047e788010ffe229c75891d520ba497a03fc391248235cc6f88ded006e15f42f8807f1be61b54853407f8be215f437a834b0a2600dc6618cc707d23f743ff8eb11f920444852903513ba01fc6054079820a143c03c410f8bea35e2083c5f5247d0246083809080f301e48b389fb24fd041e0878117020a107c7b2839106d6479c2878106822f3a4c06d8e18821f114c08741159d8241d435d82fe821f35cc06d8df081771aec05d40918122370c6f78d771bf600dc157925b1b6502460488109883e3d941c8836b1782143c2998539083e0f0c03c8fd11ed9024662f8090820f01e44fd800f24fe47c2048cdbf1ae637c40488dae81e3299484840ef868a23f417f40e395561b34552404993c2010a020c041009201da069cd2d1a52027c69c40bb8c0e471a03bc03d1a61012605d80410091019641188dd1325013636382a505f10126024804d00ea27840248065009a34ec6928d3900ee010c69b407793c20f3c241909b10021ffc4538eb11222001477380531a52042c04684b71a550196032804d00eb17ec69c4065809a0194021c077008501966968065252e34e469b8d290d3a03bc26940659a5a34e469b80751a4d01360038d3a80932784692804d1a7217c40248d370b8a010a026c5f50092038c69b4049879a426c3ff8eb103ca42dc7ae404181760124020804d00ca17c41e680db1ad61a744c9809f1076359c7678b9b1aea0b8c07480f111e63592060c18f1b4d010603280410099010e1c883dd106611042848a9f070e003c0218ebd0ab60dbc30d83a7111a13a408f86ed23b6030447c4041872217c42be85910b8a036c64e883f1ad200cc0ea81071af6144c0848d7507ba20cc54f87810086010475e818102fa0ce4069836e821313dc509913a820f171437a84fd1f8a18243ff8a21187a3d742848d7481d717d40754065809a278403240e387860e440714065872217142c185f501d60f0c4d980db193a35a403281a71aea44ec51089190c0e3b846bd86f10daa28c2075c6231aed01f60c78daa809b00f406d8d6e809302ec024804d19b604246da8033007a377c0758037079e0e442fd83e90ffe3ac4029810b00fa37dc2848833153e041c446407d81d600f46ef839119be01f2084ccc501d5041e0218ebd044503ae01e89e11bbe37ec62f80371b6a0f0c01e8ddf19c201940e18df681c70f741c3806480ef0f840768391070d01360038037020e01dc6fa804d038636ca026c4f7000e00f46ee8037079e278487f88010ffe200c40f8eb10ede411c029905d03c2042c0888da103be335c6698391011a370c0718dfd0696144c6059035009a3ba2071c69905ee038c6c6407780ee00f46628dab195232946d8839100fb40841e780370bf60fa43ff8eb100a60c4c24188010afe04ac0f08a8d00fa3e24852814704fa033c78c89dc81c729ec240903b251e123a03bc9e100ed02c608486ab0d6e14dc5328eff1d3210f4841407d89ee43fc50980e280ef00f41e785fb07d21ffc03b86050a2601f46ed84f7090629bc488407d8a260d2c30285fb07d22004453839100fa07bc51084f70d1a15fc095859b1f2a370429081091b3d01de1e785fb07d21ffc7588801103e00f40588ddb1bc241748068f391b3203ac7c480771b0902c605c83cf0bf60fa43ff8eb11002229c40f8391021e045434a857f016104566fc905d1b4902c62cd852109e210140a980b10959043e1c883cf006e17ec1f487ff1d62014c08580070946023436885fb079e15fc0958dc11b8e44ec34a8a2a811b0f7c1c8838701ee042429b853f1dfe023406c925c82130e44019913506de00ec1d38014820f001c01e89e1020e377466c80ec820f27841e780370bf60fa43ff8eb100a6042c400878d114e40840ef8cc5007a14241f991af01da36ac6f086950afe04ac2cf8dbb03660d0413d8d8514963e246cc80b52389012605d80491af2001c6bb4049809235e207dc1d5233102de346869508e9012601e89e11ade327464b8c9b072217ec07680a91aea0fa424188010ffe200c3b780fb1d9635a40958a8d1ad628840248047068209ec0d181a913ba359405b879303fe25ca07dc005122103b61c881f907be14242208a9f021e155406081bb21d503ae01e8cb9079e33146d5818b025636ea073c1cd0319038e8048800817702ec6d480e31a5e063c6b640e5a49a3e5c8a840e3817636a46e98d2f000e20fc6e840df808204b205dc0bb1a5e36e46b683cf01be036c6e940df800e04ac6e840bb817634bc0808d6d079e00dc06f80071ba607947ed8fce81bf37440ee85fb033a429205dcd2f017603766e980db1ad9) (ReplayFast.packedGroup 6 0x428400a812d2452349c7fc91231db2101429091eb1a69015e0ec80f700d21b142c0912900dd000e01480410002015c001806d800e01b2001c0751a52349469d80031a7101d608286c5225207640bf806fa48201bc40087df0b4901be7e783e71abe13ec6b140578052010402b8d35000e0d3c6948d251a72121c1e78a8d100201d41f440578052010402b8d2880db34948ec8d38807b34ec8d28d3880233d9c4f44001805201044f0803d00da00040088d2d00de34e2008c49701f2257c0038081002217ac69b8d251a7634f42c181e50195020624b80f912be001c69b8d2b092614bc88c8d62800300a40008d2c80fb079479a400180da00a40208d291a6e0a6c1e5848b1a4a04340008d3b000e34e40e7857f14861e543d8908f01ad000624583cb0b060794521877d0f2a0002036c06d005234b2036c04100da01be0e7918c80db00f4014804113c234e40368077000e0f14282849107ba24347ce809113fe28dc09288ba80db34ac0e580071a4a14bc69d81e50f4d019e2bf8911222d00f60338029008234d4036803d1a6e02a427b848307ca34e2036c02900ce34d469283cf01a5019e014804100ce001c034c03d1a6a34ec0438d36807b00f45cd8d3080cf00a40208d29000e015e69d83cd1a6a121c02b405f8c0e1ae4927850d0b7e457463b84bf0a32086202bc34f179e3f3a014c057005201044f0805f1aea327464d8c9701520d3c0408d77000e0f146bc810f0a1e019c7ce8d7b071a1b5427d88010ffe03943ef87f71ade0d8c1b28069080a148c6b28fb91ace122c0aa84dd09be0aa440a884c80cf001c04b8d7880bf015c05480290082278402f8591000e0f1406d80671bee33841668f9d0a1e368c08391d11f71017e02b80a90082017c816807c80bf010401480570152017c0368037069e27840468cd919a637d466b8067059a44046d08901208e125c07c922d0422078408581130222077c6c680e122da006c0378dfd071a17fc40090a522463fe404481a90a460aa43ab406f87be1bd4302806f10c6471c2f286b512b102360208057010101b68168dfa80bf495c075405780ae00a4020805f1aee001c1e28a3d007a35bc0878ff9080a41ec04889ff146e3d8202fc0570052010401e80db00be00dc1e7910101e5019e04980071e0a36d202fcddf000e01f202bc0290a0a019c02089e1007a017c64e8d791ade21448da8d690afe17ec2948ed3231a015c3f281c9039e23746b5859b020a0d04346915f0986458413988bb046a35ec12783ab1e8a1c543868c2113fe2e6c20a83b5023a01b2033d2570081017e8ec804080af17ec05340298052001c020805700ce02046bb8df500be0b3427b90ff1b4241bc40080b50fbe0d8c76c840523ae3632040c0a92059019e0548029000e01048168dee80af00f401480070082015c0338d6f23b201f2033c00700ce35dc1e780371736110478291011b4236cc480810b1f4237f427e85ff083a12bc89190a51b86477c6c64067a05a0e641e780b71da617ec84340578052001c0208d7323b237ba014c02900ae01046f88d791bf63c146da81d7147a35e401b803d1bbe336c03385eb220217fc48090471bfe042c0ef834b0a26023410a87df033a0d9481185210ede3eec401888d21fe37da033c03719be0fa48528f891002440413e81a30fbe240482380cf01360a12014c041005200f40338d6e8053015c02080290101024e7828db280530d3c014809301b646c46ba4093879a0d3c5cd80931ace3ea47e74093888214241ee83cd01d617d40eb91231ff242947c48521080a067405a817b12fe11e4320838f05de19ac772921713d900a60498097079a00dc2fa83e922463fe48528f89043602cc403840b225644042b981a301721fec6548db71b62240436a80290e4502ce02f8037079a0fa48918ff91f121ffc290840b016a44ac8809217016635fc48080f5019b042c01a405f99a6335c6d9805f1be9024e0498097a25635a2049c3cd0bea00dc220850907ba0d3c1f491231ff23e243ff85212502101405a8eb10efe11e4480857b0216223427683a70c3216e4105913c811b00dc3b687752046483c82340819ae6019e01b83cd03ca3d2202bc041147a40b2024c1051ead01060248d2f009201dc024804100ae0f7c0038d3507223d9420f836b24f2143c4eb800f178221ec1c584450aaa296c8088f5f0101015e0248d2513c201240208d3500ae019a042c58323f9019e0848d3880af01240208d351a76079404b925b1a55000e0f285f10afa0f3c87e8fdd10021ffc00187a91d62403c0e380cd00ad01260208049010a00f46e48d6d079e001c6e88dcd0a1e17ec1f487ff1d62240408589ff1b9e41746cb80f922da3e2405a8149006a0d04103821311962b94033408593c20354003807d011a0374049808521ea00f46ed8d9920ba3ac43ff910681bb107c003807d07823d847ab868d020a02141e7803d1b7615fc0e785fb106e0fa206ac9e107be02340038f6507220dac287800f00660e1c1c58b770aaa296c7af816d026a4a62046c0d51ae60e4401b83cf000e37bc2fd83e90ffe3ac4029810b198a36bc2bf8801114e40846648cc3198e03b46f6905d02223674852808d1b7e073c2cf86971be640d4302834b181d023e303850d011d030636980918a0241c2024c04901b901a6287842306f2))) (q (q (ReplayFast.packedGroup 6 0x1c04b802d001a003c0218015012201dc1a883d5007e00640448487004200540488081005a003c006804300ee00fc00c80b70112121c1ea835101050066006804300ee0d4400383c124f6124420f8f610102012405981c500ea275c21580250d92023405e845a801f00b400c800f002a0224048808707b2007c04f8427072200c41b880c51ec60f7c080827b00f6028c00d90950a85007e0498087002a02440078081016e034200cc01f005a006400780150112024403b80b906a200fc010c09f04f601ec03a805b1529007e0078015003e0222007c02d001a00541e0850f083e003c0188bcb1ec6031413f81032352121413b80211ef9003e0168087002a02440868093083e143c1e0800d000e020401383df072207e47b2836b13ae003c03a838b00f2069c2aa8a5b01663cbc7af847f0456130c09182911681009e00a802d0122021c287800d00ee024c02e83d9021a01b420f83c1057e0c3c3c48d43016603a42a681a722ce31d41258074803f020404880871d5a01da00ac0150a120f8480184331736132c01692970192026c054808100ee024c83187f10ee21df401a4015800e025c023802d001a01dc1c880150a260d2c30281ef0d1a007c03a80cf0125007e023802d00ee00541a585130722003430281ef0d1a01b41ef90f50112021c24183d9252e001c0198093006e00ac0598099039e00ec022800b003e27dc0398993106a20ec76a8ecf1ffa12cc15a840518f2269a00fc04f21ea007c1d481cf0906009a022c91100ce20742908ec30965009e34680270c0a144c09a894d03e6179437086db14aa0c2201dc03b119e02ba01dc8c1004d00ae1a585130722181405881ee804f2a34033876d15010056016800d00da011c03b808d0bf2021c87a808909f21a541c880930afe033c03a8027002a03a407b900d00ca02ca00ad0f5252e001c00a86d10132236200ac39107be43d41a08015008a00ec88582a303d647cc00d802a808b07541a09135046a14fc026915e802b0054537402789f21a5424183d900a201147d8401580660e441ef8015074e123c013836e802b07548508015245200ec0998235027e457a039c961015d011e0038097014a021c24180a907aa0d4404980730dea144c1a58605151a00fc1ea876d0eea1fac81180471f923fec264809d0226135419b856b183101ce01692970102120c1ea8351011a1a5403985f9015f15fc7de4073811a1a5427c8483007e0f541a8857f151a24443fe8fb10eea207451d900d036201cc3af40a5805a43d4044408380ba15fc54687f30ffa1dd43ac879500aa06e44b44027809e105c212844f12b20d744aa8083004d01863be805280330f5400c402d805a01d40378f05012500b601680af1f5e02440368007012e01bc28480c50afe01840448487014a02cc06181cf0536262c3f38094814b27840808341017e03ec0a4811f2451018601789e10a1203140818bcb10a2108c8d48c7508e2006c03081e903563bcc052824f0aae0e4c23f40af80de0d3c0578093006e02440038097092a021a05ac34f092902be0438007012e00b404980b50112001c04b80af01661a741a780c71e0a01d2063c48301ea0f640038097018a00bc43384050afe2a347d8877509f23f24066808c816b021c82f8211021601d406a8fc8815f018c0038097018a06d42988074812b3b4c04b4053869e29b2028cfb301b500b6003806f012e0204016809300a2014c2208b9b012a02443c5810b1f42023204ac5291db21f9446e84a30d2a17e406c85a3016e164a029c093005a0144284807707c20252028c0af01122e6c1a7803713fe042c76987dd1d623abc048805d0ea600dc0298051072e06e406b40af80ee022428483e109220ddc8c740959db21f743f4906308660f5401b834f0afe1dfa01acf81147628fc0c39022805b021c01683d9069e3b4c3ee808909062442016c0950442024c04380771da61f943d187dd0a52143c03683d9069e15fc8a68091245a03e40698075005a3b4c3ee83d9069e15fc8a680911222120407c90a1245a1f9c3b88eb10fca2374294850f07be01b401a85eb0c0a3b44063859b039202cc3468341236e457c0908421046a232c1528625240e02ba01ac3df01f20f6401b8fc900aa28fc08581df016a45b401a8964812b024c1a780871da61f743f490631d620f5404a8fc881b720d406c40a58dbe18141f085e524e6481c19e80a481b31a542fc859a804f2b04377802704c61ee206ac8911d99034e0e6919c803f0e8400f40cf8a56069c3d2401f8066007a045cf47011502ae13780ce8027132c0094027877202aa00bc49f002d0086010802681070e1c04140cf861608c204fc09f0165032e36686eb0d0a12fa025c4a101b1008e0e5814b00450006000804a8187000406140998002026205cc0011c9102de0008856816700046de40a9800232ea053c0011bd1026e0008cbe812f00046f34093800234ca048c0011b3502360008dea811300046f1408780023792040c0011b0d01de0008dd680eb00046d6406f8002372a036c001198101a60008d7080bf00fc7834057878a017a020ced5038100f61328268804b0d2c0124029869a4414145400383ca173a000c001005201da000c001005201044f0800300da015c07b834f007a322451e8d3b1a7234ac87e85f122e6075440084810fbe) (ReplayFast.packedGroup 5 0x404481d700ae023400380a70b0607941ed8093006e01543bd884900be17cc03b89f10b9e03040434005804a1f847694001803e006c0438001021a120c002801900ed001600f800b012e15f400d8087000204341ed8005002e1dd43bc877d0f1a3e5441380530012003c037839f011a02cc289808a802f00bc7734005803e025c2be801b010e000408680c907b6128c04080b71a8a3a743c8800519dd002e00d80870002007c1ed81e50b06002c0408f47004201ba005c01f03ca006c0439019000302440008075003e00ac04b857d0036021c005806f069e4394006c7dd0129002e019802b004e007c04b85ed001a077c027801b010e120c03689e107b6001c910803d001602cc07b81d5002e07b49148191163e01ac29b8a65054a03ba00bc1d50066046418f804b002e07dc078400b8d3a073c4c980af106a002c020402b8036021c00f802d00de006c043801f1dde1f7476c83630102101478d400d8056006c043801f005a01bc77787dd001a081476c8080801b007c00d8087005600b4037834f000e02cc00681d70d1a1a64046834b0c0e16ec8e382151d8201c2016c06d030a26cc3038093072202343f78076801b007c01585830036021c24190e5103a00b4037800d080a102c78d8080801b007c1ed802b0b06006c04384830fe61fb4872881d215601dc0eb806d13c2128c7d884b309ea13e40748099011a0314031901f001a0d2c3038165042900b625192971dae0264492402b8036021c241801f07b6025c01682610efa0794015402d803e0d3c037835100ee0e440f28972804f007c04b85ed0036021c003808d0c121b5434a80e3012e1a5400d808709f2007c36a85ed0afa120c1ed87c100a221243fd85cb0aca1c7a000c09102a2006c0438483003e0f6c00381e50b06052c01380b301ee00b40e481cd0002025c1a081150176023436a85f3010a210c42287a90f86209c0e38989136a003c14c92210216438414e402d8b0607941ed8a85000a00b2000c2270296007c2c181e50036021c24183db000e07240e680970682457c08a80010d1a1aec14c808d038e1b5427c87ad0f5e3b3c41387c1095a24c40078a050c7202aa017c037012500b62c181e507b62df2015c8690125009e00f834d0f5e1dec0f2801b010e120c1ed90b70071009629491ee8043018479a401f800e029a00dc01b000e029c00f80911f5e02045cd8f7b00ed007e049801b006e001c05383db069e07942c18f951531006e0378093000e029c4f08043195a01da008c1e507b6004402c401983ca0284126401581f2125c7a98bcb23863dcc17087da801f120c802400d805e445406f83d6800f)) (q (ReplayFast.packedGroup 4 0x4044850f0012001c046869718e63b04829916c80230004044800f01f243d40378009001602cc0098037000e029c268801080270d3c00080890a1e002400380a70afa164436a808d069602543e480050fba0b6c16891fb099e2c3a005c001011243d40378009000e029c2f68ed30fca002400380a7099621243d781e5010a2acc046800b00e9003e00080890a1e002400380a709961644048810d001e01bc20f83c1002602cc082827723ce023406586c30bde1b543048b59068209640fe801c8027024415f8092801f02440498037016a0022005c0010112143424b806d13c2002400380a7068603fc8b586bd03aa0c0c49682ff046a0e8c2f68ec1054602b43a580771e8a401a004c009012e000404483c5000e029c0a8850f001e0234005810b0506020400b8087021a1b540098091092e03e488e90f5215e091c36685a900de02cc2978bec802f002c085800f0002022428783c5000e005c07c911d1f7201fc7ba82df09da115446940178016042c000808913fe01dc1a881510506020489480b3005e0714048400b801e00040448007014e002c89480b3005e008a007c06d000e029c4f0800101121ae4832808f2386148405980290101002e043808d0002022428780130bd6001c05383db010a212c3be89010125002603a809713c2) (ReplayFast.packedGroup 3 0xd2000403b805f003d00060008003010e49e4037834f001211041ee8501005e007c2be83db0b221dfc006400180020222001c093000600240008005003e2784044806f11c601dc13f887900e9001600380a7000600040028089002a0242002c00909160d3c130877d00f9000e0048007014e17b404980010112020400780f921ea01bc004800b01660d3c00380a70afa0f64009800500221f044248002800b00040448081001e03e487a806f0012002c0598013000e029c26580170d1a001200bc0090002022487a806f01f2143c00380a70afa005c1a587c9000a0b6c1688b0e802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30432 : (runProg 6 (evenMask 217) (s30432,get4 s30432 0) p30432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h21 h24 h36 h38 h52 h72 h80 h85 h88 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30432 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1238 88),Z4548,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u121 Z2109 121),Z5689,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2887,(R Z7037 u71 71),Z2887,Z2887⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨(R u27 Z1404 27),Z4678,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5870,Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R Z7771 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4246,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1551,(R Z5128 u36 36),Z1551,Z1551⟩,⟨(R u108 Z2462 108),Z6362,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3270⟩,⟨⟨Z934,Z4408,Z934,Z934⟩,⟨Z1800,Z5432,Z1800,Z1800⟩,⟨(R u37 Z2714 37),(R (R Z6906 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4575 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z5740,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),Z7178,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4108,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z4712,Z1470,Z1470⟩,⟨(R u101 Z2322 101),(R (R Z6038 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3181⟩,⟨⟨(R Z776 u71 71),Z4282,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1591 91),Z5168,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R Z6624 u104 104),Z2541,Z2541⟩,Z3288⟩,⟨⟨(R u52 Z993 52),Z4448,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5468 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6929 u6 6) u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z4608,Z1355,Z1355⟩,⟨(R u108 Z2201 108),(R Z5772 u36 36),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2976 121),(R Z7267 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4151 u36 36),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1507,(R Z4981 u36 36),Z1507,Z1507⟩,⟨Z2377,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2377,Z2377⟩,Z3202⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4318,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5195,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R Z2588 u116 116),(R (R Z6742 u68 68) u71 71),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3307⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4478,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1936 101),Z5507,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R (R Z6987 u6 6) u70 70),Z2804,Z2804⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),Z4644,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z5819,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,(R Z7733 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z666,Z4190,Z666,Z666⟩,⟨Z1533,(R Z5092 u36 36),Z1533,Z1533⟩,⟨Z2409,(R (R Z6096 u6 6) u70 70),Z2409,Z2409⟩,Z3246⟩,⟨⟨(R Z907 u2 2),Z4355,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5363 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2646,(R Z6877 u68 68),Z2646,Z2646⟩,Z3331⟩,⟨⟨(R u21 Z1160 21),Z4518,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1998 101),(R Z5616 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R (R Z7008 u6 6) u70 70),Z2854,Z2854⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1242 88),(R Z4554 u36 36),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2126,(R Z5708 u36 36),Z2126,Z2126⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7131 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z501,Z4078,Z501,Z501⟩,⟨(R u91 Z1424 91),Z4686,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z5956 u6 6) u68 68) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3149 121),(R Z7806 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4256,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1558 27),Z5135,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6536,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3274⟩,⟨⟨(R u27 Z945 27),Z4419,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5443,Z1813,Z1813⟩,⟨(R u101 Z2732 101),(R (R Z6911 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,(R Z4582 u36 36),Z1318,Z1318⟩,⟨(R u108 Z2159 108),Z5750,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),Z4718,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2345,(R (R Z6047 u6 6) u70 70),Z2345,Z2345⟩,Z3187⟩,⟨⟨(R u80 Z807 80),Z4290,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1598 91),Z5176,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2553 52),(R (R (R Z6715 u6 6) u68 68) u70 70),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3293⟩,⟨⟨(R u52 Z1009 52),Z4456,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1892 101),Z5480,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R (R Z6949 u6 6) u70 70),Z2790,Z2790⟩,Z3519⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3824,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1363 27),Z4616,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,(R Z5776 u36 36),Z2211,Z2211⟩,⟨(R u121 Z2980 121),(R Z7372 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨Z1511,Z5039,Z1511,Z1511⟩,⟨Z2381,(R (R Z6080 u6 6) u70 70),Z2381,Z2381⟩,Z3206⟩,⟨⟨(R u80 Z826 80),Z4326,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u88 Z1650 88),Z5221,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2592,(R Z6759 u68 68),Z2592,Z2592⟩,Z3312⟩,⟨⟨Z1095,Z4488,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R Z5588 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R (R Z6992 u6 6) u70 70),Z2824,Z2824⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z4654,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z5847,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3094 108),(R Z7743 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z671,Z4210,Z671,Z671⟩,⟨Z1538,Z5099,Z1538,Z1538⟩,⟨Z2429,(R (R Z6140 u71 71) u104 104),Z2429,Z2429⟩,Z3257⟩,⟨⟨Z918,Z4362,Z918,Z918⟩,⟨Z1755,(R Z5377 u36 36),Z1755,Z1755⟩,⟨(R u52 Z2652 52),(R (R (R Z6887 u6 6) u70 70) u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3341⟩,⟨⟨(R u88 Z1181 88),Z4526,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5636,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2858,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2858,Z2858⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z4562 u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R Z2140 u44 44),Z5721,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2931 121),(R Z7144 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z508,Z4086,Z508,Z508⟩,⟨(R u91 Z1428 91),Z4694,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),(R Z6008 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3161,Z7835,Z3161,Z3161⟩⟩,⟨⟨Z742,Z4266,Z742,Z742⟩,⟨(R u27 Z1566 27),Z5144,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u80 Z2477 80),(R Z6570 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3278⟩,⟨⟨(R u91 Z973 91),Z4428,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1846 108),Z5450,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2753,(R (R Z6916 u6 6) u70 70),Z2753,Z2753⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R Z4587 u36 36),Z1330,Z1330⟩,⟨Z2168,(R Z5756 u36 36),Z2168,Z2168⟩,⟨(R u57 Z2951 57),Z7238,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4130,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),Z4724,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),(R (R Z6062 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3194⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4298,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1628 u24 24),Z5183,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2560,(R (R (R Z6722 u6 6) u68 68) u70 70),Z2560,Z2560⟩,Z3297⟩,⟨⟨(R u21 Z1043 21),Z4464,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1896 101),Z5488,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,(R (R Z6954 u6 6) u70 70),Z2794,Z2794⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3835,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),Z4624,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),(R Z5783 u36 36),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7526,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4176,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1515,(R Z5078 u36 36),Z1515,Z1515⟩,⟨Z2386,(R (R Z6084 u6 6) u70 70),Z2386,Z2386⟩,Z3210⟩,⟨⟨Z883,Z4334,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5258 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2600 52),(R Z6855 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3316⟩,⟨⟨Z1113,Z4504,Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z5601,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R (R Z6998 u6 6) u70 70),Z2837,Z2837⟩,Z3614⟩⟩,⟨⟨⟨Z463,Z3882,Z463,Z463⟩,⟨(R u27 Z1396 27),Z4660,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),Z5851,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3106 57),Z7754,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z690,Z4220,Z690,Z690⟩,⟨Z1543,Z5115,Z1543,Z1543⟩,⟨Z2433,Z6194,Z2433,Z2433⟩,Z3262⟩,⟨⟨Z924,Z4380,Z924,Z924⟩,⟨Z1762,Z5399,Z1762,Z1762⟩,⟨(R u52 Z2660 52),(R (R (R (R Z6893 u6 6) u70 70) u71 71) u104 104),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3359⟩,⟨⟨(R u88 Z1229 88),Z4534,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u57 Z2067 57),Z5648,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2862,(R (R Z7025 u6 6) u70 70),Z2862,Z2862⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4568 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z5734,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2938 121),(R Z7160 u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨Z1447,Z4702,Z1447,Z1447⟩,⟨(R u101 Z2313 101),(R (R (R Z6030 u6 6) u70 70) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3174⟩,⟨⟨(R u80 Z753 80),(R Z4275 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1580 91),(R Z5154 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),(R Z6606 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3282⟩,⟨⟨(R u91 Z982 91),Z4438,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5460,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R (R Z6923 u6 6) u70 70),Z2771,Z2771⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1350,Z4596,Z1350,Z1350⟩,⟨(R Z2194 u44 44),(R Z5768 u36 36),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),Z7254,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4144,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1503,Z4732,Z1503,Z1503⟩,⟨Z2368,(R (R Z6068 u6 6) u70 70),Z2368,Z2368⟩,Z3198⟩,⟨⟨(R u80 Z816 80),Z4306,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5189,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2584,(R (R (R Z6728 u6 6) u68 68) u70 70),Z2584,Z2584⟩,Z3302⟩,⟨⟨(R u21 Z1053 21),Z4470,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1901 101),Z5493,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2800,(R (R Z6982 u6 6) u70 70),Z2800,Z2800⟩,Z3564⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1381 91),Z4636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z5800,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7688,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z647,Z4183,Z647,Z647⟩,⟨Z1519,Z5085,Z1519,Z1519⟩,⟨Z2395,(R (R Z6092 u6 6) u70 70),Z2395,Z2395⟩,Z3234⟩,⟨⟨Z898,Z4346,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5309,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2641 u116 116),(R Z6869 u68 68),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3321⟩,⟨⟨(R u88 Z1136 88),Z4512,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1973 37),(R Z5610 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2849,(R (R Z7003 u6 6) u70 70),Z2849,Z2849⟩,Z3619⟩⟩,⟨⟨⟨Z475,Z3959,Z475,Z475⟩,⟨(R u27 Z1400 27),Z4668,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),Z5857,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3123 57),Z7760,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4238,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1547,Z5123,Z1547,Z1547⟩,⟨Z2438,(R Z6203 u104 104),Z2438,Z2438⟩,Z3266⟩,⟨⟨Z930,Z4390,Z930,Z930⟩,⟨(R Z1788 u36 36),Z5408,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R (R Z6899 u6 6) u70 70) u71 71),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3386⟩,⟨⟨(R u88 Z1234 88),Z4540,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u121 Z2096 121),Z5661,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2870 52),(R (R Z7030 u6 6) u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4550,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2112,Z5691,Z2112,Z2112⟩,⟨(R u88 Z2889 88),(R (R Z7045 u71 71) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,⟨(R u91 Z1421 91),Z4680,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z5871,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),Z7782,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4250,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1552,Z5129,Z1552,Z1552⟩,⟨Z2464,Z6364,Z2464,Z2464⟩,Z3271⟩,⟨⟨Z935,Z4412,Z935,Z935⟩,⟨Z1801,(R Z5433 u36 36),Z1801,Z1801⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6907 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4576 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2156 108),Z5747,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2943 121),(R Z7180 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4110,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,Z4714,Z1476,Z1476⟩,⟨Z2329,(R (R Z6040 u6 6) u70 70),Z2329,Z2329⟩,Z3182⟩,⟨⟨(R u80 Z804 80),Z4284,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1592 91),Z5172,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2544 52),Z6712,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3289⟩,⟨⟨(R u52 Z999 52),Z4450,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1889 101),(R Z5469 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2779 u38 38),(R (R Z6930 u6 6) u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z4610,Z1356,Z1356⟩,⟨(R u108 Z2203 108),(R Z5773 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),(R Z7270 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4152 u36 36),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1508,(R Z5002 u36 36),Z1508,Z1508⟩,⟨Z2378,(R (R Z6077 u6 6) u70 70),Z2378,Z2378⟩,Z3203⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4320,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u88 Z1647 88),Z5214,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2589 u116 116),(R Z6748 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3308⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4480,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1937 101),Z5568,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,(R (R Z6989 u6 6) u70 70),Z2805,Z2805⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),Z4646,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),Z5821,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u52 Z3070 52),Z7735,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z668,Z4194,Z668,Z668⟩,⟨Z1534,Z5093,Z1534,Z1534⟩,⟨Z2417,(R (R Z6098 u6 6) u70 70),Z2417,Z2417⟩,Z3247⟩,⟨⟨(R Z908 u2 2),Z4356,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z5373 u36 36),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u52 Z2648 52),(R Z6883 u68 68),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3333⟩,⟨⟨(R u21 Z1162 21),Z4520,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5621,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2855,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2855,Z2855⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z4556 u36 36),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2135,(R Z5710 u36 36),Z2135,Z2135⟩,⟨(R u57 Z2915 57),(R (R Z7137 u71 71) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z504,Z4080,Z504,Z504⟩,⟨(R u91 Z1425 91),Z4688,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),(R Z5963 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,(R Z7810 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5136,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2471 80),(R Z6538 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3275⟩,⟨⟨(R u27 Z954 27),Z4422,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,(R Z5444 u36 36),Z1814,Z1814⟩,⟨(R u101 Z2734 101),(R (R Z6912 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1324,(R Z4583 u36 36),Z1324,Z1324⟩,⟨Z2160,Z5751,Z2160,Z2160⟩,⟨(R u57 Z2948 57),Z7205,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4118,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),Z4719,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2348,(R (R Z6048 u6 6) u70 70),Z2348,Z2348⟩,Z3188⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4292,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1603,Z5177,Z1603,Z1603⟩,⟨(R u52 Z2554 52),(R (R (R Z6717 u6 6) u68 68) u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3294⟩,⟨⟨(R u88 Z1016 88),Z4458,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1893 101),Z5481,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2791,(R (R Z6950 u6 6) u70 70),Z2791,Z2791⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3825,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u27 Z1365 27),Z4618,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,(R Z5779 u36 36),Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R Z7376 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z621,Z4170,Z621,Z621⟩,⟨Z1512,Z5040,Z1512,Z1512⟩,⟨Z2382,(R (R Z6081 u6 6) u70 70),Z2382,Z2382⟩,Z3207⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4328,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5237 u36 36),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2593 u116 116),(R (R Z6840 u68 68) u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3313⟩,⟨⟨(R u21 Z1100 21),Z4498,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1960 37),Z5591,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2827,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2827,Z2827⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z4656,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2265 108),Z5848,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3097 108),(R Z7745 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z677,Z4212,Z677,Z677⟩,⟨Z1539,Z5100,Z1539,Z1539⟩,⟨Z2430,(R Z6168 u71 71),Z2430,Z2430⟩,Z3258⟩,⟨⟨Z920,Z4364,Z920,Z920⟩,⟨Z1759,(R Z5378 u36 36),Z1759,Z1759⟩,⟨(R u52 Z2654 52),(R (R (R Z6890 u6 6) u70 70) u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3351⟩,⟨⟨(R u88 Z1183 88),Z4528,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5637,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2859,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2859,Z2859⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z4563 u36 36),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R Z2141 u44 44),Z5723,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7146 u71 71) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,⟨(R u91 Z1429 91),Z4696,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),(R Z6012 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3169,Z7840,Z3169,Z3169⟩⟩,⟨⟨Z744,Z4270,Z744,Z744⟩,⟨(R u27 Z1570 27),Z5145,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6572 u104 104),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3279⟩,⟨⟨(R u91 Z977 91),(R Z4430 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5452,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2760,(R (R Z6918 u6 6) u70 70),Z2760,Z2760⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1331,(R Z4588 u36 36),Z1331,Z1331⟩,⟨Z2170,(R Z5757 u36 36),Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,Z4132,Z560,Z560⟩,⟨Z1500,Z4726,Z1500,Z1500⟩,⟨(R Z2354 u38 38),(R (R Z6063 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3195⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4300,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1629 u16 16),Z5184,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2573,(R (R (R (R Z6723 u6 6) u68 68) u70 70) u104 104),Z2573,Z2573⟩,Z3298⟩,⟨⟨(R u21 Z1044 21),Z4466,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1897 101),Z5490,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2796,(R (R Z6956 u6 6) u70 70),Z2796,Z2796⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3840,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),Z4626,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),(R Z5784 u36 36),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7528,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4178,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1516,Z5082,Z1516,Z1516⟩,⟨Z2388,(R (R Z6089 u6 6) u70 70),Z2388,Z2388⟩,Z3211⟩,⟨⟨Z887,Z4336,Z887,Z887⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5273 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2604 52),(R (R Z6857 u68 68) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3317⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z4506,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u37 Z1970 37),Z5604,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R (R Z6999 u6 6) u70 70),Z2839,Z2839⟩,Z3615⟩⟩,⟨⟨⟨Z466,Z3883,Z466,Z466⟩,⟨(R u27 Z1397 27),Z4662,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),Z5852,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3110 57),Z7756,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4222,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1544,Z5116,Z1544,Z1544⟩,⟨Z2434,Z6196,Z2434,Z2434⟩,Z3263⟩,⟨⟨Z925,(R Z4383 u36 36),Z925,Z925⟩,⟨Z1763,Z5403,Z1763,Z1763⟩,⟨(R u52 Z2662 52),(R (R (R Z6895 u6 6) u70 70) u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3382⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4536,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u57 Z2070 57),Z5649,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u52 Z2864 52),(R (R Z7026 u6 6) u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4570 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2150,Z5735,Z2150,Z2150⟩,⟨(R u121 Z2939 121),(R Z7166 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),Z4704,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2316 101),(R (R (R Z6031 u6 6) u70 70) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3175⟩,⟨⟨(R u80 Z754 80),(R Z4276 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1584 91),(R Z5155 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),(R Z6612 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3283⟩,⟨⟨Z985,Z4442,Z985,Z985⟩,⟨(R u37 Z1882 37),Z5462,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2774 u38 38),(R (R (R Z6924 u6 6) u70 70) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1351,Z4598,Z1351,Z1351⟩,⟨(R u108 Z2197 108),(R Z5769 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2973 121),(R Z7257 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4146,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z4906,Z1504,Z1504⟩,⟨Z2371,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2371,Z2371⟩,Z3199⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4308,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5190,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2585,(R (R (R Z6729 u6 6) u68 68) u70 70),Z2585,Z2585⟩,Z3303⟩,⟨⟨(R u21 Z1055 21),Z4472,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1902 101),Z5503,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2801,(R (R Z6983 u6 6) u70 70),Z2801,Z2801⟩,Z3569⟩⟩,⟨⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R u91 Z1382 91),Z4638,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),Z5812,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7691,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z650,Z4184,Z650,Z650⟩,⟨Z1520,Z5089,Z1520,Z1520⟩,⟨Z2401,(R (R Z6093 u6 6) u70 70),Z2401,Z2401⟩,Z3239⟩,⟨⟨Z901,Z4348,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5317 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2642 u116 116),(R Z6872 u68 68),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3325⟩,⟨⟨Z1139,(R Z4514 u36 36),Z1139,Z1139⟩,⟨(R u37 Z1974 37),(R Z5612 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R (R Z7004 u6 6) u70 70),Z2850,Z2850⟩,Z3620⟩⟩,⟨⟨⟨Z478,Z4050,Z478,Z478⟩,⟨(R u27 Z1401 27),Z4670,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),Z5859,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3132 121),Z7761,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z703,Z4240,Z703,Z703⟩,⟨Z1548,Z5124,Z1548,Z1548⟩,⟨Z2443,Z6209,Z2443,Z2443⟩,Z3267⟩,⟨⟨Z931,Z4394,Z931,Z931⟩,⟨Z1796,Z5409,Z1796,Z1796⟩,⟨Z2700,(R (R (R Z6900 u6 6) u70 70) u71 71),Z2700,Z2700⟩,Z3388⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4542,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u121 Z2100 121),(R Z5667 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2871 52),(R (R Z7034 u6 6) u70 70),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1240 88),Z4551,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2117,Z5703,Z2117,Z2117⟩,⟨(R u88 Z2894 88),(R (R Z7087 u71 71) u104 104),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨(R u91 Z1422 91),Z4682,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),Z5872,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3143 121),Z7785,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4252,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1553,Z5131,Z1553,Z1553⟩,⟨(R u80 Z2465 80),Z6494,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3272⟩,⟨⟨Z936,Z4414,Z936,Z936⟩,⟨Z1811,Z5436,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6908 u6 6) u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4578 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),Z5748,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2945 121),Z7182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4112,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z4715,Z1483,Z1483⟩,⟨Z2341,(R (R Z6045 u6 6) u70 70),Z2341,Z2341⟩,Z3184⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4286,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1596 91),Z5174,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,(R (R (R (R Z6713 u6 6) u68 68) u70 70) u71 71),Z2548,Z2548⟩,Z3291⟩,⟨⟨Z1003,Z4454,Z1003,Z1003⟩,⟨(R u101 Z1890 101),(R Z5472 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R (R Z6931 u6 6) u70 70),Z2781,Z2781⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3822,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1357,Z4612,Z1357,Z1357⟩,⟨(R u108 Z2205 108),(R Z5774 u36 36),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2978 121),Z7280,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4156,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1509,(R Z5014 u36 36),Z1509,Z1509⟩,⟨Z2379,(R (R Z6078 u6 6) u70 70),Z2379,Z2379⟩,Z3204⟩,⟨⟨(R u80 Z822 80),Z4322,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1648 80),Z5215,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2590 u116 116),(R Z6750 u68 68),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3310⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4482,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z5583,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R (R Z6990 u6 6) u70 70),Z2806,Z2806⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1388 91),Z4650,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z5839,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3075 u44 44),Z7739,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z669,Z4196,Z669,Z669⟩,⟨Z1535,Z5095,Z1535,Z1535⟩,⟨Z2418,(R (R Z6100 u6 6) u70 70),Z2418,Z2418⟩,Z3251⟩,⟨⟨Z911,Z4358,Z911,Z911⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z5375 u36 36),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u52 Z2649 52),(R (R (R Z6884 u6 6) u70 70) u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3337⟩,⟨⟨(R u21 Z1164 21),Z4522,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5634,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2856,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2856,Z2856⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3708,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4558 u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2137,(R Z5712 u36 36),Z2137,Z2137⟩,⟨(R u57 Z2917 57),(R Z7139 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,(R Z4082 u36 36),Z506,Z506⟩,⟨(R u91 Z1426 91),Z4690,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),(R (R Z5998 u68 68) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3158,(R Z7811 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨(R u27 Z1560 27),(R Z5138 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),Z6564,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3276⟩,⟨⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z5445,Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R (R Z6914 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1328,(R Z4584 u36 36),Z1328,Z1328⟩,⟨Z2161,Z5752,Z2161,Z2161⟩,⟨(R u57 Z2949 57),Z7209,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4124,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,Z4720,Z1496,Z1496⟩,⟨(R Z2350 u38 38),(R (R Z6058 u6 6) u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3192⟩,⟨⟨(R u80 Z809 80),Z4294,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨(R u52 Z2555 52),(R (R (R Z6720 u6 6) u68 68) u70 70),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3295⟩,⟨⟨(R u88 Z1026 88),Z4460,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1894 101),Z5484,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,(R (R (R Z6951 u6 6) u70 70) u104 104),Z2792,Z2792⟩,Z3522⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3830,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1369 27),Z4620,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2222,(R Z5780 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2982 121),Z7512,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z634,Z4174,Z634,Z634⟩,⟨Z1513,Z5053,Z1513,Z1513⟩,⟨Z2383,(R (R Z6082 u6 6) u70 70),Z2383,Z2383⟩,Z3208⟩,⟨⟨(R u65 Z859 65),(R Z4331 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1659,Z5243,Z1659,Z1659⟩,⟨Z2594,(R Z6847 u68 68),Z2594,Z2594⟩,Z3314⟩,⟨⟨(R u21 Z1102 21),Z4500,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1961 37),Z5594,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2829,(R (R Z6995 u6 6) u70 70),Z2829,Z2829⟩,Z3595⟩⟩,⟨⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1394,Z4658,Z1394,Z1394⟩,⟨(R u108 Z2266 108),Z5849,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3100 u116 116),(R Z7746 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z678,(R Z4214 u36 36),Z678,Z678⟩,⟨Z1541,Z5101,Z1541,Z1541⟩,⟨Z2431,Z6179,Z2431,Z2431⟩,Z3259⟩,⟨⟨Z922,Z4366,Z922,Z922⟩,⟨Z1760,(R Z5379 u36 36),Z1760,Z1760⟩,⟨(R u52 Z2656 52),(R (R (R Z6891 u6 6) u70 70) u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3352⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4530,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5642,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2860 52),(R (R Z7022 u6 6) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1249 88),(R Z4564 u36 36),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2144 108),Z5724,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2934 121),(R (R Z7151 u71 71) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z510,Z4090,Z510,Z510⟩,⟨(R u91 Z1430 91),Z4698,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),(R Z6028 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7842,Z3172,Z3172⟩⟩,⟨⟨(R Z747 u16 16),Z4272,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1571 27),(R Z5152 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6580,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3280⟩,⟨⟨(R u91 Z979 91),(R Z4432 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),(R Z5454 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2762,(R (R Z6921 u6 6) u70 70),Z2762,Z2762⟩,Z3449⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z1344,Z4590,Z1344,Z1344⟩,⟨Z2188,(R Z5758 u36 36),Z2188,Z2188⟩,⟨(R u57 Z2953 57),(R Z7249 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨Z1501,Z4728,Z1501,Z1501⟩,⟨Z2361,(R (R Z6064 u6 6) u70 70),Z2361,Z2361⟩,Z3196⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4302,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5187,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2574,(R (R (R Z6725 u6 6) u68 68) u70 70),Z2574,Z2574⟩,Z3300⟩,⟨⟨(R u21 Z1046 21),Z4467,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1898 101),Z5491,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,(R (R Z6957 u6 6) u70 70),Z2797,Z2797⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),Z4630,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),(R Z5785 u36 36),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4180,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1517,Z5083,Z1517,Z1517⟩,⟨Z2389,(R (R Z6090 u6 6) u70 70),Z2389,Z2389⟩,Z3219⟩,⟨⟨Z894,Z4342,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5294,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2632,(R (R Z6858 u68 68) u104 104),Z2632,Z2632⟩,Z3318⟩,⟨⟨(R u88 Z1132 88),Z4508,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1971 37),Z5606,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R (R Z7000 u6 6) u70 70),Z2841,Z2841⟩,Z3616⟩⟩,⟨⟨⟨Z471,Z3886,Z471,Z471⟩,⟨(R u27 Z1398 27),Z4664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),Z5853,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3112 57),Z7757,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4226,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1545,(R Z5117 u36 36),Z1545,Z1545⟩,⟨Z2435,(R Z6201 u104 104),Z2435,Z2435⟩,Z3264⟩,⟨⟨Z927,(R Z4384 u36 36),Z927,Z927⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨(R u52 Z2665 52),(R (R (R Z6896 u6 6) u70 70) u71 71),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3384⟩,⟨⟨(R u88 Z1232 88),Z4538,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u57 Z2076 57),Z5656,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u52 Z2865 52),(R (R Z7028 u6 6) u70 70),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4572 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2152,Z5736,Z2152,Z2152⟩,⟨(R u121 Z2940 121),(R Z7172 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4102,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1461 21),Z4708,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2317 101),(R (R (R Z6032 u6 6) u70 70) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3178⟩,⟨⟨(R u80 Z757 80),Z4278,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1586 91),Z5161,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R Z6618 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3284⟩,⟨⟨Z989,Z4444,Z989,Z989⟩,⟨(R u37 Z1883 37),(R Z5464 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2776 u38 38),(R (R Z6926 u6 6) u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1352,Z4602,Z1352,Z1352⟩,⟨(R u108 Z2198 108),(R Z5770 u36 36),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2974 121),Z7259,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4148,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1505,Z4917,Z1505,Z1505⟩,⟨Z2374,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2374,Z2374⟩,Z3200⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4310,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u88 Z1641 88),Z5191,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2586,(R (R (R Z6730 u6 6) u68 68) u70 70),Z2586,Z2586⟩,Z3304⟩,⟨⟨(R u21 Z1057 21),(R Z4474 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1903 101),Z5504,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2802,(R (R (R Z6984 u6 6) u70 70) u104 104),Z2802,Z2802⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),Z4640,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z5813,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7696,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z656,Z4186,Z656,Z656⟩,⟨Z1527,Z5090,Z1527,Z1527⟩,⟨Z2403,(R (R Z6094 u6 6) u70 70),Z2403,Z2403⟩,Z3240⟩,⟨⟨(R Z904 u2 2),Z4350,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5320,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2644 u116 116),(R Z6873 u68 68),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3326⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z4515 u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1995 101),(R Z5613 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,(R (R Z7006 u6 6) u70 70),Z2852,Z2852⟩,Z3632⟩⟩,⟨⟨⟨(R Z480 u2 2),Z4052,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1402 27),Z4672,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),Z5863,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3136 121),Z7768,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z704,Z4242,Z704,Z704⟩,⟨Z1549,Z5125,Z1549,Z1549⟩,⟨Z2449,Z6211,Z2449,Z2449⟩,Z3268⟩,⟨⟨Z932,Z4396,Z932,Z932⟩,⟨Z1797,Z5412,Z1797,Z1797⟩,⟨(R u37 Z2703 37),(R (R Z6901 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3390⟩,⟨⟨(R u88 Z1236 88),Z4544,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u121 Z2102 121),(R Z5668 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,(R (R Z7035 u6 6) u70 70),Z2873,Z2873⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4552,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2122,Z5704,Z2122,Z2122⟩,⟨(R u88 Z2900 88),(R (R Z7129 u71 71) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,⟨(R u91 Z1423 91),Z4684,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z5954 u6 6) u68 68) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),(R Z7803 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z716,Z4254,Z716,Z716⟩,⟨(R u27 Z1554 27),Z5134,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2467 108),Z6534,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3273⟩,⟨⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5441,Z1812,Z1812⟩,⟨(R u101 Z2729 101),(R (R (R Z6909 u6 6) u70 70) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z4580 u36 36),Z1307,Z1307⟩,⟨(R u108 Z2158 108),Z5749,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4114,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1489,Z4716,Z1489,Z1489⟩,⟨Z2342,(R (R Z6046 u6 6) u70 70),Z2342,Z2342⟩,Z3186⟩,⟨⟨(R u80 Z806 80),Z4288,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1597 91),Z5175,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2552 52),(R (R (R Z6714 u6 6) u68 68) u70 70),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3292⟩,⟨⟨(R u52 Z1005 52),Z4455,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1891 101),Z5473,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,(R (R Z6948 u6 6) u70 70),Z2784,Z2784⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3823,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1358,Z4614,Z1358,Z1358⟩,⟨Z2207,(R Z5775 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2979 121),Z7343,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4162,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1510,Z5038,Z1510,Z1510⟩,⟨Z2380,(R (R Z6079 u6 6) u70 70),Z2380,Z2380⟩,Z3205⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4324,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5218,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2591 u116 116),(R (R Z6756 u68 68) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3311⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4486,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1958,Z5587,Z1958,Z1958⟩,⟨Z2811,(R (R Z6991 u6 6) u70 70),Z2811,Z2811⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z4652,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z5840,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3090 108),(R Z7742 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z670,Z4204,Z670,Z670⟩,⟨Z1536,Z5098,Z1536,Z1536⟩,⟨Z2427,(R (R Z6138 u71 71) u104 104),Z2427,Z2427⟩,Z3252⟩,⟨⟨Z913,Z4360,Z913,Z913⟩,⟨Z1752,(R Z5376 u36 36),Z1752,Z1752⟩,⟨(R u52 Z2651 52),(R (R (R Z6885 u6 6) u70 70) u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3339⟩,⟨⟨(R Z1173 u24 24),Z4524,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5635,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2857,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2857,Z2857⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1245 88),(R Z4560 u36 36),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R Z2138 u44 44),(R Z5713 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7140 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z507,(R Z4084 u36 36),Z507,Z507⟩,⟨(R u91 Z1427 91),Z4692,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2296 37),(R (R Z6000 u68 68) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3160,(R Z7817 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z740,Z4264,Z740,Z740⟩,⟨(R u27 Z1565 27),Z5141,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6568,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3277⟩,⟨⟨(R u91 Z971 91),Z4426,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z5447,Z1817,Z1817⟩,⟨(R u101 Z2740 101),(R (R Z6915 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,(R Z4586 u36 36),Z1329,Z1329⟩,⟨Z2163,(R Z5754 u36 36),Z2163,Z2163⟩,⟨(R u57 Z2950 57),Z7212,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4126,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),Z4722,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z6061 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3193⟩,⟨⟨(R u80 Z810 80),Z4296,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5180,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u52 Z2557 52),(R (R (R Z6721 u6 6) u68 68) u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3296⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4462,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1895 101),Z5487,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2793,(R (R Z6953 u6 6) u70 70),Z2793,Z2793⟩,Z3524⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3833,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1372 27),Z4622,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2250 108),(R Z5782 u36 36),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2998,Z7525,Z2998,Z2998⟩⟩,⟨⟨Z637,Z4175,Z637,Z637⟩,⟨Z1514,Z5069,Z1514,Z1514⟩,⟨Z2385,(R (R Z6083 u6 6) u70 70),Z2385,Z2385⟩,Z3209⟩,⟨⟨(R u65 Z866 65),(R Z4332 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5248 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2597 52),(R Z6850 u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3315⟩,⟨⟨(R u21 Z1104 21),Z4502,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1962 37),Z5596,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2830,(R (R Z6996 u6 6) u70 70),Z2830,Z2830⟩,Z3613⟩⟩,⟨⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u27 Z1395 27),Z4659,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2267 108),Z5850,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3105,(R Z7747 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z681,(R Z4216 u36 36),Z681,Z681⟩,⟨Z1542,Z5112,Z1542,Z1542⟩,⟨Z2432,Z6191,Z2432,Z2432⟩,Z3260⟩,⟨⟨Z923,Z4368,Z923,Z923⟩,⟨Z1761,(R Z5381 u36 36),Z1761,Z1761⟩,⟨(R u52 Z2658 52),(R (R (R Z6892 u6 6) u70 70) u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3353⟩,⟨⟨(R u88 Z1228 88),Z4532,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2064,Z5647,Z2064,Z2064⟩,⟨Z2861,(R (R Z7024 u6 6) u70 70),Z2861,Z2861⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4566 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z5732,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2935 121),(R Z7158 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z511,Z4094,Z511,Z511⟩,⟨Z1446,Z4700,Z1446,Z1446⟩,⟨(R u101 Z2311 101),(R (R (R Z6029 u6 6) u70 70) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,Z7848,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z751 80),(R Z4274 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1572 27),(R Z5153 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6584,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3281⟩,⟨⟨(R u91 Z980 91),Z4436,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5457,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2766,(R (R Z6922 u6 6) u70 70),Z2766,Z2766⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1347,Z4594,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R Z5760 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2955 57),Z7251,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,⟨Z1502,Z4730,Z1502,Z1502⟩,⟨Z2367,(R (R Z6066 u6 6) u70 70),Z2367,Z2367⟩,Z3197⟩,⟨⟨(R u80 Z815 80),Z4304,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5188,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2577,(R (R (R Z6726 u6 6) u68 68) u70 70),Z2577,Z2577⟩,Z3301⟩,⟨⟨(R u21 Z1051 21),Z4468,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1899 101),Z5492,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2799,(R (R Z6958 u6 6) u70 70),Z2799,Z2799⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z4634,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),Z5798,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7552,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4182,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1518,Z5084,Z1518,Z1518⟩,⟨Z2392,(R (R Z6091 u6 6) u70 70),Z2392,Z2392⟩,Z3233⟩,⟨⟨Z896,Z4344,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5296,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,(R (R Z6862 u68 68) u104 104),Z2639,Z2639⟩,Z3319⟩,⟨⟨(R u88 Z1134 88),Z4510,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1972 37),(R Z5608 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2847,Z2847⟩,Z3617⟩⟩,⟨⟨⟨Z472,Z3891,Z472,Z472⟩,⟨(R u27 Z1399 27),Z4666,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),Z5854,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),Z7758,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4228,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1546,Z5120,Z1546,Z1546⟩,⟨Z2437,(R Z6202 u104 104),Z2437,Z2437⟩,Z3265⟩,⟨⟨Z929,Z4386,Z929,Z929⟩,⟨(R Z1787 u36 36),Z5405,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R (R Z6898 u6 6) u70 70) u71 71),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3385⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4539,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u121 Z2093 121),Z5659,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,(R (R Z7029 u6 6) u70 70),Z2867,Z2867⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4574 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),Z5737,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2941 121),Z7177,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4106,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1467 21),Z4710,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2320 101),(R (R Z6034 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3180⟩,⟨⟨(R u80 Z760 80),Z4280,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1590 91),Z5163,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R Z6622 u104 104),Z2537,Z2537⟩,Z3285⟩,⟨⟨Z992,Z4446,Z992,Z992⟩,⟨(R u37 Z1885 37),(R Z5466 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2777 u38 38),(R (R Z6927 u6 6) u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,Z4606,Z1353,Z1353⟩,⟨(R u108 Z2200 108),(R Z5771 u36 36),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2975 121),(R Z7266 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4150 u36 36),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1506,Z4965,Z1506,Z1506⟩,⟨Z2376,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2376,Z2376⟩,Z3201⟩,⟨⟨(R u80 Z819 80),Z4312,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u88 Z1643 88),Z5192,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2587,(R (R Z6731 u68 68) u71 71),Z2587,Z2587⟩,Z3305⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4476 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5505,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2803,(R (R Z6986 u6 6) u70 70),Z2803,Z2803⟩,Z3572⟩⟩,⟨⟨⟨Z429,Z3863,Z429,Z429⟩,⟨(R u91 Z1384 91),Z4642,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z5816,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7699,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z665,Z4188,Z665,Z665⟩,⟨Z1530,Z5091,Z1530,Z1530⟩,⟨Z2406,(R (R Z6095 u6 6) u70 70),Z2406,Z2406⟩,Z3245⟩,⟨⟨(R Z906 u2 2),Z4354,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1712,(R Z5342 u36 36),Z1712,Z1712⟩,⟨(R Z2645 u116 116),(R Z6876 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3327⟩,⟨⟨Z1148,(R Z4516 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R Z5615 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,(R (R Z7007 u6 6) u70 70),Z2853,Z2853⟩,Z3633⟩⟩,⟨⟨⟨Z488,Z4054,Z488,Z488⟩,⟨(R u27 Z1403 27),Z4676,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),Z5869,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3137 121),(R Z7770 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨Z1550,Z5127,Z1550,Z1550⟩,⟨(R (R Z2458 u16 16) u44 44),Z6254,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3269⟩,⟨⟨Z933,Z4406,Z933,Z933⟩,⟨Z1799,Z5431,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6903 u6 6) u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3403⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4546,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u121 Z2106 121),(R Z5670 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2876 52),(R (R Z7036 u6 6) u70 70),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30432 ok30432)
