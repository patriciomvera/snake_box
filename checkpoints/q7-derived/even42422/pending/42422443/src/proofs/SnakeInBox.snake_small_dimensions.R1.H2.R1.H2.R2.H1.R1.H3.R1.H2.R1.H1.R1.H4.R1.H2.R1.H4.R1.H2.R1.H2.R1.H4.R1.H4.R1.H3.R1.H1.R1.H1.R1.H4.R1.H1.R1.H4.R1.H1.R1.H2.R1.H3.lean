import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s28852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 774704904257503260) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 122057803939908) (lf 5302181903) (lf 5302181903)) (node (lf 16980549845) (lf 84667093516314) (lf 16980549845) (lf 16980549845))) (node (node (lf 94568470126724) (lf 963877533915988008) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 8412670153098246389800) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846151899) (lf 9932275720) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 140749300564016) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5838725143) (lf 1080990367493259366) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 9298276011418640646208) (lf 1515687) (lf 1515687)) (node (lf 129757741858980) (lf 8781316788803793485836) (lf 129757741858980) (lf 129757741858980)) (lf 3293453)) (node (node (lf 855771350710796430) (lf 1135023663994601556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671697354908) (lf 738668412200583182) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 110621361578709332567638062) (lf 130851414065166) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3211591))) (node (node (node (lf 1335443) (lf 107212988088350) (lf 1335443) (lf 1335443)) (node (lf 101166412513444) (lf 8855392004271011168284) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698586323) (lf 140749501890630) (lf 14698586323) (lf 14698586323)) (node (lf 17249018101) (lf 8781641055673546145818) (lf 17249018101) (lf 17249018101))) (node (node (lf 97316511015053) (lf 954870335063883822) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605737) (lf 783720899605282860) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441811996) (lf 999889283538255880) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841345) (lf 17180917828) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1269787) (lf 711654512695427100) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 9372063014101892137072) (lf 3825639449) (lf 3825639449)) (node (lf 7315742819) (lf 792710504929165324) (lf 7315742819) (lf 7315742819)) (lf 3195163)) (node (node (lf 1297089471254331416) (lf 8855139800492854706200) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819325087) (lf 9932529684) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202605) (lf 90169885884436) (lf 70926084202605) (lf 70926084202605)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 131954482741360) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 7084306415907579953182) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 17181335680) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816731) (lf 999889283538518052) (lf 17114816731) (lf 17114816731))) (node (node (lf 10403111059) (lf 1035935129162006586) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 1026915279752134700) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202699612319) (lf 129749620391944) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926084087873) (lf 122060555403356) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15944730714125) (lf 1144001176435408926) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 12013043720) (lf 16711622825) (lf 16711622825)) (node (lf 68727060930661) (lf 8781650055176219508748) (lf 68727060930661) (lf 68727060930661)) (lf 3408169)) (node (node (lf 29140078370853) (lf 8855220865286147522584) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 12013748250) (lf 1597507) (lf 1597507)) (node (lf 1007699) (lf 1153002877057794068) (lf 1007699) (lf 1007699)) (lf 3457381))) (node (node (node (lf 1188972293469052934) (lf 878300893853155356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304007577741) (lf 1144001175227203614) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745049) (lf 666610811518697480) (lf 1745049) (lf 1745049)) (node (lf 16980599021) (lf 130852890460196) (lf 16980599021) (lf 16980599021))) (node (node (lf 99516071190675) (lf 1135023667417153620) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1135002771931267118) (lf 1466531) (lf 1466531)) (node (lf 15504023779) (lf 1153043558988234760) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 14832345229) (lf 94567664451628) (lf 14832345229) (lf 14832345229)) (node (lf 16980074677) (lf 129754385448968) (lf 16980074677) (lf 16980074677)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573)) (lf 3473719)) (node (node (lf 8412526037914533249156) (lf 7084261378811794538524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 1153019921904435236) (lf 745551) (lf 745551)) (node (lf 9224480056518695862450) (lf 9445804903823055896596) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 7084333436405832597532) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827023) (lf 974916) (lf 1827023) (lf 1827023)) (node (lf 16443416757) (lf 1062934181703090202) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105863866925062) (lf 1116999921246863400) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12819226767) (lf 1080956277062631464) (lf 12819226767) (lf 12819226767)) (node (lf 9224371956933029675162) (lf 738675003700232200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887647) (lf 129749620408388) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 1117009263874277460) (lf 1466535) (lf 1466535)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 999903581552427150) (lf 138548129792096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 9530433550) (lf 4362592303) (lf 4362592303)) (node (lf 132507192058031) (lf 693635711039127572) (lf 132507192058031) (lf 132507192058031)) (lf 3244363))) (node (node (node (lf 1089541) (lf 107213927612460) (lf 1089541) (lf 1089541)) (node (lf 12550774947) (lf 1134992876326617116) (lf 12550774947) (lf 12550774947)) (node (lf 51132995625029) (lf 14765416540) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523849851) (lf 8781650062872800903194) (lf 8523849851) (lf 8523849851))) (node (node (lf 96766755192972) (lf 1080971124630487086) (lf 96766755192972) (lf 96766755192972)) (node (lf 11215908654132681343016) (lf 810742497369554988) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 138553297944732) (lf 1153011673150554120) (lf 138553297944732) (lf 138553297944732)) (node (lf 70927023743073) (lf 14764703814) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 85232590957988797898440714) (lf 864776900026302492) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 98415686025224) (lf 8120705081) (lf 8120705081)) (node (lf 16040960235) (lf 76970512121868) (lf 16040960235) (lf 16040960235)) (lf 3326235)) (node (node (lf 1335331) (lf 711652310450946072) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1153002877057654804) (lf 17114325151) (lf 17114325151)) (node (lf 1657395039200722992) (lf 792714902841458708) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3244381))) (node (node (node (lf 1543577607) (lf 878287699444989976) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 774706003769131038) (lf 15906250925) (lf 15906250925)) (node (lf 52232641372183) (lf 666609712007053320) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372081034554964132026) (lf 1153011673150816292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1220629) (lf 1026927930309902400) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 9150611975841031946284) (lf 106114751733905) (lf 106114751733905)) (node (lf 1144036915530088606) (lf 122052099489800) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358969585) (lf 129757136912476) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6241361941) (lf 963862688898400296) (lf 6241361941) (lf 6241361941)) (node (lf 1414197357364863026) (lf 120952453488648) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 13429788193594314408036) (lf 8781713105571002810380) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244337)) (node (node (lf 88253503491431971867082756) (lf 8855247886883911794712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 990890335318802468) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 1153002877057810452) (lf 2007267) (lf 2007267)) (lf 3424615))) (node (node (node (lf 221195) (lf 1026927927893983260) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 8412490009113151242280) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 999877188910170120) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 96761721421872) (lf 17249050869) (lf 17249050869))) (node (node (lf 117110136316053) (lf 1135024766928781398) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530148) (lf 9298239972726016966702) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1876069) (lf 1071986461069115400) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 4228112411) (lf 1144008873016803372) (lf 4228112411) (lf 4228112411)) (node (lf 12953493677) (lf 140754065293320) (lf 12953493677) (lf 12953493677)) (node (lf 1135037413930598572) (lf 90169483231246) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3440955)) (node (node (lf 3154452519) (lf 9297870667660967264284) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 990888681219186736) (lf 876635) (lf 876635)) (node (lf 8121131061) (lf 8117306067439661121562) (lf 8121131061) (lf 8121131061)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920688686960707141640) (lf 9371729701549977747484) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14966972559) (lf 130853897093188) (lf 14966972559) (lf 14966972559)) (node (lf 974935) (lf 999883785980395546) (lf 974935) (lf 974935))) (node (node (lf 96216999387271) (lf 878307491996762156) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 9150666016837537234984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725987057749) (lf 990876586591076360) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881521099734106302) (lf 14764703812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1677910025) (lf 1144052856904466556) (lf 1677910025) (lf 1677910025)) (node (lf 2023615) (lf 1135032458745249888) (lf 2023615) (lf 2023615)) (node (lf 13208400238163494748198) (lf 8781343810401557757964) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391763)) (node (node (lf 4362330137) (lf 1144046256412147824) (lf 4362330137) (lf 4362330137)) (node (lf 4228243487) (lf 738671706172063764) (lf 4228243487) (lf 4228243487)) (node (lf 140203773452463) (lf 84672327663636) (lf 140203773452463) (lf 140203773452463)) (lf 3342675))) (node (node (node (lf 4630585349) (lf 107215269789760) (lf 4630585349) (lf 4630585349)) (node (lf 128654538801314) (lf 9371981903129110954012) (lf 128654538801314) (lf 128654538801314)) (node (lf 51132995510293) (lf 14898937907) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833435) (lf 8781713113267584204826) (lf 8523833435) (lf 8523833435))) (node (node (lf 5570207763) (lf 954870335466537012) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333661736) (lf 8412553061706957799468) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 69825498701911) (lf 999895880608120840) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590881) (lf 14898937926) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 981871590655615122) (lf 1116978479159509020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 81367283171336) (lf 12953526453) (lf 12953526453)) (node (lf 16040943843) (lf 9395814412) (lf 16040943843) (lf 16040943843)) (lf 3391779)) (node (node (lf 15235063971) (lf 9371657641756916432920) (lf 15235063971) (lf 15235063971)) (node (lf 4362543153) (lf 738675009270349850) (lf 4362543153) (lf 4362543153)) (node (lf 17248952559) (lf 96766955749396) (lf 17248952559) (lf 17248952559)) (lf 3162463))) (node (node (node (lf 4764852231) (lf 107212585041944) (lf 4764852231) (lf 4764852231)) (node (lf 1417357) (lf 8855220868584682405918) (lf 1417357) (lf 1417357)) (node (lf 14967038163) (lf 76970377445384) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492573) (lf 8191345250811324891172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801155093) (lf 1135014321366990912) (lf 46732801155093) (lf 46732801155093)) (node (lf 7084346957107568115856) (lf 9298239971626505338924) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 70925010329693) (lf 999920069864292360) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 9445795936206219739228) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10537361557) (lf 1080956279210246184) (lf 10537361557) (lf 10537361557)) (node (lf 16845856923) (lf 122052099334152) (lf 16845856923) (lf 16845856923)) (node (lf 132507057873125) (lf 8191020979543525720078) (lf 132507057873125) (lf 132507057873125)) (lf 3391797)) (node (node (lf 125905692598437) (lf 1134990677303361560) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 999897534573559844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023635) (lf 9445723839029763080212) (lf 2023635) (lf 2023635)) (lf 3178861))) (node (node (node (lf 1206988891270258698) (lf 1144021518205829148) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 9371720700947792756776) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241869851) (lf 1152999578522468360) (lf 6241869851) (lf 6241869851)) (node (lf 139104664527069) (lf 1071953475719954480) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7822230220957885309074) (lf 136352529055840) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 1080966172667281466) (lf 101716973625493) (lf 101716973625493)) (node (lf 64328745918533) (lf 5682263784414951669772) (lf 64328745918533) (lf 64328745918533)) (lf 3227913)) (node (node (lf 6375596047) (lf 98965710962740) (lf 6375596047) (lf 6375596047)) (node (lf 16980123821) (lf 12013633548) (lf 16980123821) (lf 16980123821)) (node (lf 62129856897071) (lf 990869989521670158) (lf 62129856897071) (lf 62129856897071)) (lf 3547567)) (node (node (lf 11342766243) (lf 7822176177757792567324) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 11811577904) (lf 1925327) (lf 1925327)) (node (lf 7852564565) (lf 9445471640749164757018) (lf 7852564565) (lf 7852564565)) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 9150449837458353291292) (lf 101716705222821) (lf 101716705222821)) (node (lf 16107815056) (lf 573491) (lf 16107815056) (lf 16107815056)) (node (lf 2023639) (lf 1153006175592693786) (lf 2023639) (lf 2023639))) (node (node (lf 927828394321764486) (lf 1080971124496269356) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62125695688749) (lf 9372062974519473537064) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839492374438441861204) (lf 1071941381091704840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 1062971565098647620) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 864774701003046936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 1135043453861691488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 135255904018598) (lf 8117306059743079727116) (lf 135255904018598) (lf 135255904018598)) (lf 3227925)) (node (node (lf 6509797401) (lf 5829873772398985314328) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 81368558493716) (lf 12953575599) (lf 12953575599)) (node (lf 9372026984762365821102) (lf 6493992585651732906004) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 9664462915) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9298275991627431346204) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 15839158380) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 8117360116132747804708) (lf 16980599019) (lf 16980599019))) (node (node (lf 82814444134824463330082835) (lf 1116999922052169780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524493969) (lf 9298113870836938735660) (lf 97318524493969) (lf 97318524493969)) (node (lf 69825364418591) (lf 4698177544) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 15972810822) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286173) (lf 864777999537930270) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 135800021008392) (lf 12953526441) (lf 12953526441)) (node (lf 2056427) (lf 8707854071681992327180) (lf 2056427) (lf 2056427)) (lf 3227941)) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 990876586591281178) (lf 17248559295) (lf 17248559295)) (node (lf 17248952497) (lf 990873288056537108) (lf 17248952497) (lf 17248952497)) (lf 3342687))) (node (node (node (lf 22541666164743) (lf 1135014318682636312) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318390243469) (lf 1026907583170740254) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761493) (lf 9395339272) (lf 1761493) (lf 1761493)) (node (lf 141304224768237) (lf 122056797306916) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 83418980840616371656237074) (lf 1026937276360065108) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417827) (lf 864786792409727022) (lf 417827) (lf 417827)) (node (lf 1859683) (lf 1153042459476590600) (lf 1859683) (lf 1859683)) (node (lf 1157564759124410560) (lf 8781713150650979549278) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14832345243) (lf 837764098355052588) (lf 14832345243) (lf 14832345243)) (node (lf 12953542813) (lf 417800) (lf 12953542813) (lf 12953542813)) (node (lf 139104127639725) (lf 6051225688587089690638) (lf 139104127639725) (lf 139104127639725)) (lf 3522869)) (node (node (lf 125906229436549) (lf 9298275989428408090648) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 11006828580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056371) (lf 130851816718356) (lf 2056371) (lf 2056371)) (lf 3309933))) (node (node (node (lf 774704907479523460) (lf 878296496611885096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702695) (lf 8855301938875533361192) (lf 11879702695) (lf 11879702695)) (node (lf 14832853203) (lf 81368424022024) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131228) (lf 8781641067768174051376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910035) (lf 1080989267981631588) (lf 1677910035) (lf 1677910035)) (node (lf 466983) (lf 1144019866924875840) (lf 466983) (lf 466983)) (node (lf 130307497681061) (lf 666609715362562060) (lf 130307497681061) (lf 130307497681061)) (lf 3178765)) (node (node (lf 122606218076303) (lf 1116998270368809024) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980025501) (lf 1153057303689166860) (lf 16980025501) (lf 16980025501)) (node (lf 69826438291503) (lf 9445723835731228196878) (lf 69826438291503) (lf 69826438291503)) (lf 3260741)) (node (node (lf 11745419427) (lf 6420241642551826022428) (lf 11745419427) (lf 11745419427)) (node (lf 128657491869890) (lf 4698177587) (lf 128657491869890) (lf 128657491869890)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 8855211860285916020764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 135804584968260) (lf 7449862223) (lf 7449862223)) (node (lf 16980549813) (lf 990876586591420442) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 107213658783784) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 9298113868637915480104) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967070875) (lf 1062930883167813640) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711701987074490430) (lf 120952453644356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671562903) (lf 1135033563021803622) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 9372062987713613070400) (lf 1515671) (lf 1515671)) (node (lf 134155788370084) (lf 9445399575458545303564) (lf 134155788370084) (lf 134155788370084)) (lf 3326221)) (node (node (lf 999886538786652302) (lf 125353990062176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1135012671697289372) (lf 98415820701710) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 110621361578709332299202606) (lf 140747018862606) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3227975))) (node (node (node (lf 1597587) (lf 92368640737291) (lf 1597587) (lf 1597587)) (node (lf 101166882300070) (lf 1026906483659112476) (lf 101166882300070) (lf 101166882300070)) (node (lf 14698569875) (lf 140746079264838) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 9445723842328297963546) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956877) (lf 95663954616366) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672361) (lf 8855220876281263800364) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103053766813) (lf 11006148616) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023808625) (lf 1071986461069115460) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 85231410240267290920763402) (lf 756690508969213980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 9372081028500401651824) (lf 8120639541) (lf 8120639541)) (node (lf 8255283307) (lf 8117360102938608271372) (lf 8255283307) (lf 8255283307)) (lf 3244315)) (node (node (lf 1297089473536049180) (lf 6198817661073102192664) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325179) (lf 12013699092) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946225) (lf 8707601874500905631764) (lf 62129856946225) (lf 62129856946225)) (lf 3539287))) (node (node (node (lf 11074183301) (lf 136352529252472) (lf 11074183301) (lf 11074183301)) (node (lf 11879686309) (lf 756691605259616286) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269653364884) (lf 17181892736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816699) (lf 11006410788) (lf 17114816699) (lf 17114816699))) (node (node (lf 14161207443) (lf 954870336271843392) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1080958476085887020) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202699579551) (lf 130849266237448) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 8707863122861712195676) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 51129237069845) (lf 774711504548495400) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 7986511880) (lf 16711622809) (lf 16711622809)) (node (lf 62129722662957) (lf 129751768203276) (lf 62129722662957) (lf 62129722662957)) (lf 3457321)) (node (node (lf 55528357437477) (lf 9150368770466037219352) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 98417297096740) (lf 565315) (lf 565315)) (node (lf 111830139851395718072385586) (lf 990873288056553492) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539301))) (node (node (node (lf 1188972293469052932) (lf 878307490923020316) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11611185293) (lf 6420241649148895789096) (lf 11611185293) (lf 11611185293)) (node (lf 16711852185) (lf 693632409685573640) (lf 16711852185) (lf 16711852185)) (node (lf 16980599005) (lf 140748495257636) (lf 16980599005) (lf 16980599005))) (node (node (lf 86321931657349) (lf 1144030866671910996) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466515) (lf 1144009971320225838) (lf 1466515) (lf 1466515)) (node (lf 15772475619) (lf 15838576648) (lf 15772475619) (lf 15772475619)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 1026915282704957484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12550774941) (lf 135805524606984) (lf 12550774941) (lf 12550774941)) (node (lf 1135039063399416036) (lf 9445426598155821203470) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506487)) (node (node (lf 8412526040113556504708) (lf 7822131141761518780444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 1153057305299779620) (lf 876623) (lf 876623)) (node (lf 2007157) (lf 6493992588950267789338) (lf 2007157) (lf 2007157)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 783712103512260636) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958095) (lf 2023492) (lf 1958095) (lf 1958095)) (node (lf 991351) (lf 1071941381092048922) (lf 991351) (lf 991351))) (node (node (lf 9961593105864873598986) (lf 1135014319756378152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040583343) (lf 1116985074618466344) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 792718200033984520) (lf 1810525) (lf 1810525)) (node (lf 141304358887615) (lf 130849266253892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14429708439) (lf 1144046259834699888) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 9298185950421209350228) (lf 1466519) (lf 1466519)) (node (lf 61029808365639) (lf 8191048000041778364428) (lf 61029808365639) (lf 61029808365639)) (lf 3260687)) (node (node (lf 2080612377) (lf 139647641436256) (lf 2080612377) (lf 2080612377)) (node (lf 8523358271) (lf 16577052686) (lf 8523358271) (lf 8523358271)) (node (lf 140203907735759) (lf 693635711173345300) (lf 140203907735759) (lf 140203907735759)) (lf 3260747))) (node (node (node (lf 872488965) (lf 107214061830190) (lf 872488965) (lf 872488965)) (node (lf 15772115117) (lf 1144000075715575836) (lf 15772115117) (lf 15772115117)) (node (lf 51132995624981) (lf 16577691740) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 129752707727386) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126824) (lf 8855247897879028072492) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1135028616763703452) (lf 96761587040264) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023743041) (lf 1062970465587003462) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 85232590957989897410068490) (lf 954848892573876252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825541145) (lf 135799081369608) (lf 3825541145) (lf 3825541145)) (node (lf 15906726115) (lf 990868890010025996) (lf 15906726115) (lf 15906726115)) (lf 3178785)) (node (node (lf 10699552943005363372067) (lf 8486213926217247342616) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 1153002877058211860) (lf 1581121) (lf 1581121)) (node (lf 141303419363565) (lf 792714902975676436) (lf 141303419363565) (lf 141303419363565)) (lf 3277149))) (node (node (node (lf 4764803079) (lf 878294296514854936) (lf 4764803079) (lf 4764803079)) (node (lf 1417381) (lf 9371720695450234617886) (lf 1417381) (lf 1417381)) (node (lf 12618104422856248672278) (lf 693631310173929480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 999889283538534436) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074131) (lf 1035935129564659776) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607913) (lf 9298185928430976794668) (lf 132504104607913) (lf 132504104607913)) (node (lf 1144036915530023070) (lf 573448) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358969537) (lf 130856648556636) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6241361933) (lf 92368641196072) (lf 6241361933) (lf 6241361933)) (node (lf 1564859) (lf 120958292295688) (lf 1564859) (lf 1564859)) (node (lf 13429734148749317144620) (lf 9445795892225754628108) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309873)) (node (node (lf 88255274378863047984037892) (lf 864774697781821464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 990882085961695268) (lf 1859779) (lf 1859779)) (node (lf 2007251) (lf 8191345242015231868948) (lf 2007251) (lf 2007251)) (lf 3457383))) (node (node (node (lf 1155085) (lf 1080971123422527516) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 9529573384) (lf 6376104027) (lf 6376104027)) (node (lf 141304224653533) (lf 990888681219326000) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136348821) (lf 125357412614240) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716797751741530132) (lf 9298276001523035996206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 59930162520133) (lf 1153051255569743880) (lf 59930162520133) (lf 59930162520133)) (lf 3383707)) (node (node (lf 6375596059) (lf 864786795630952494) (lf 6375596059) (lf 6375596059)) (node (lf 12953493661) (lf 1112479277309526028) (lf 12953493661) (lf 12953493661)) (node (lf 1135039063399366828) (lf 8191147080333092323342) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522875)) (node (node (lf 6912548903) (lf 9371657643955939688476) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 1112510066051481648) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389566565) (lf 8191093043734633545754) (lf 8389566565) (lf 8389566565)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 8855247889082935050268) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040714383) (lf 135805658841156) (lf 16040714383) (lf 16040714383)) (node (lf 2040055) (lf 10335338522) (lf 2040055) (lf 2040055))) (node (node (lf 96217938927759) (lf 954870334929666092) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 9298239969427482083368) (lf 1450033) (lf 1450033)) (node (lf 53332555767837) (lf 999883785980035080) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445881521099733975230) (lf 1062970465587003460) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677893641) (lf 756688309945958424) (lf 1677893641) (lf 1677893641)) (node (lf 1368215) (lf 1117024657037197408) (lf 1368215) (lf 1368215)) (node (lf 135255904018658) (lf 9445426597056309575692) (lf 135255904018658) (lf 135255904018658)) (lf 3522835)) (node (node (lf 6509813785) (lf 1135043455203901560) (lf 6509813785) (lf 6509813785)) (node (lf 8523341871) (lf 806234503185203220) (lf 8523341871) (lf 8523341871)) (node (lf 9372026984762366017742) (lf 8707556838504631844884) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 116561319952468) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124076) (lf 9150666010240467468316) (lf 128655344124076) (lf 128655344124076)) (node (lf 12544308438262509879316) (lf 14899634270) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523833403) (lf 9445795899922336022554) (lf 8523833403) (lf 8523833403))) (node (node (lf 1812127763) (lf 107214464090164) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 8855301941074556616748) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332690001951) (lf 11811553288) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590849) (lf 1071978764487606342) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 981886983952629915) (lf 1134992877669023772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 98416222961672) (lf 12416622761) (lf 12416622761)) (node (lf 16846282987) (lf 1071933684510670860) (lf 16846282987) (lf 16846282987)) (lf 3457315)) (node (node (lf 1368227) (lf 6346436649659320827928) (lf 1368227) (lf 1368227)) (node (lf 8657575985) (lf 792718200235491354) (lf 8657575985) (lf 8657575985)) (node (lf 16175194289) (lf 8707655917696434176020) (lf 16175194289) (lf 16175194289)) (lf 3211615))) (node (node (node (lf 10134610055) (lf 1026927927625547800) (lf 10134610055) (lf 10134610055)) (node (lf 1941677) (lf 810734800788160542) (lf 1941677) (lf 1941677)) (node (lf 14430134423) (lf 76970511663112) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 6510338141) (lf 14764703752) (lf 6510338141) (lf 6510338141)) (node (lf 141303956250817) (lf 129757271130206) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 121506572230805) (lf 1116985076229275688) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 122057803939848) (lf 12819325083) (lf 12819325083)) (node (lf 139104396091627) (lf 81373390077966) (lf 139104396091627) (lf 139104396091627)) (lf 3424565)) (node (node (lf 125906229469349) (lf 1143997876692320280) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1112511164757819428) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 122055723565076) (lf 2023603) (lf 2023603)) (lf 3195245))) (node (node (node (lf 9887652997285959254020) (lf 878294296917508126) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61027123601455) (lf 783718700582027304) (lf 61027123601455) (lf 61027123601455)) (node (lf 8255168603) (lf 693635708220506120) (lf 8255168603) (lf 8255168603)) (node (lf 16980549869) (lf 11811733552) (lf 16980549869) (lf 16980549869))) (node (node (lf 7822230218758660702340) (lf 138551552344160) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148056213) (lf 1080969471202164800) (lf 12148056213) (lf 12148056213)) (node (lf 59930162274341) (lf 6051198665889813790732) (lf 59930162274341) (lf 59930162274341)) (lf 3260681)) (node (node (lf 52228882915343) (lf 105562780729408) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123805) (lf 16577036300) (lf 16980123805) (lf 16980123805)) (node (lf 69826572574767) (lf 9530032142) (lf 69826572574767) (lf 69826572574767)) (lf 3178821)) (node (node (lf 11745435815) (lf 756690505747988508) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 12013928496) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 792718201376342042) (lf 7852564533) (lf 7852564533)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 828759099802173604) (lf 9371810766343270563868) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 1466438) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623476) (lf 8191345245313766752282) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 927837190414786694) (lf 1116999921515298860) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416622121) (lf 9372080988917983051816) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 1153006175592333320) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841401) (lf 1071978764487606340) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10268893333) (lf 1026904287588679704) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1144050653250650208) (lf 1515577) (lf 1515577)) (node (lf 1108016365720846502) (lf 90169349013516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277077)) (node (node (lf 6510092317) (lf 6198808653873847435288) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 98416223371284) (lf 12953575583) (lf 12953575583)) (node (lf 9372026984762097385646) (lf 738671707312914452) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 13087408224) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 9372062967922403770396) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482325) (lf 15838666860) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 96768029491236) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 1135014320561684532) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 963864884700430380) (lf 132503030849705) (lf 132503030849705)) (node (lf 105784551419033653416149022) (lf 120952453627912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621089889) (lf 17180917830) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1946378261) (lf 86871083057182) (lf 1946378261) (lf 1946378261)) (node (lf 12953526425) (lf 135800692178952) (lf 12953526425) (lf 12953526425)) (node (lf 1941613) (lf 8781641047976964751372) (lf 1941613) (lf 1941613)) (lf 3309861)) (node (node (lf 29139809902627) (lf 8855211858086892765208) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953526449) (lf 1112510064575086618) (lf 12953526449) (lf 12953526449)) (node (lf 1153054011731837104) (lf 9932668948) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 1144021517937393688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 1035914782559698974) (lf 130304007577765) (lf 130304007577765)) (node (lf 2040023) (lf 1062926485121237000) (lf 2040023) (lf 2040023)) (node (lf 141304224768221) (lf 8707863092075386617892) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 83418980840616371454885892) (lf 1035944475614822484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417811) (lf 1035923578652721198) (lf 417811) (lf 417811)) (node (lf 6913040483) (lf 14898937864) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124345024) (lf 130857722298476) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10537312397) (lf 864785696119324716) (lf 10537312397) (lf 10537312397)) (node (lf 16980123835) (lf 1466376) (lf 16980123835) (lf 16980123835)) (node (lf 139104396091621) (lf 6493947546356924235790) (lf 139104396091621) (lf 139104396091621)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 9372080980121890029592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 16577232932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859795) (lf 140747421515796) (lf 1859795) (lf 1859795)) (lf 3342701))) (node (node (node (lf 85771571798148) (lf 878300894658461736) (lf 85771571798148) (lf 85771571798148)) (node (lf 12819243183) (lf 9298023796645367906344) (lf 12819243183) (lf 12819243183)) (node (lf 16846135515) (lf 81368558239752) (lf 16846135515) (lf 16846135515)) (node (lf 2089087) (lf 122057602613296) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 9150666030031676768320) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134706081079461) (lf 8117234002149041668108) (lf 134706081079461) (lf 134706081079461)) (lf 3195149)) (node (node (lf 122608365592731) (lf 1135012668878323776) (lf 122608365592731) (lf 122608365592731)) (node (lf 16979959965) (lf 693632411363393550) (lf 16979959965) (lf 16979959965)) (node (lf 110621361578709332567834702) (lf 122055320911886) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3293509)) (node (node (lf 15503515811) (lf 6641602571436743295004) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 7986528324) (lf 1695823) (lf 1695823)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389)) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9297933718055750565916) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 557107) (lf 6375989263) (lf 6375989263)) (node (lf 16443547861) (lf 999883785980379162) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961448981879698046982) (lf 1026927928699289640) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745419407) (lf 8855401018067335692328) (lf 11745419407) (lf 11745419407)) (node (lf 14698569883) (lf 1071938082556772360) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985967) (lf 122052099489860) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10268893319) (lf 1144040762276560998) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 9372081002112122585152) (lf 2023609) (lf 2023609)) (node (lf 1099008066820260004) (lf 6493947545257412608012) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162383)) (node (node (lf 999903581552459926) (lf 131951059927136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135009372759752860) (lf 9529876494) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 140203907735787) (lf 9445795893325266255886) (lf 140203907735787) (lf 140203907735787)) (lf 3162443))) (node (node (node (lf 1597603) (lf 107213659177000) (lf 1597603) (lf 1597603)) (node (lf 101166882300068) (lf 1080949679992864796) (lf 101166882300068) (lf 101166882300068)) (node (lf 8043744303020015894674) (lf 140754065293382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 122056126218266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456911) (lf 107214061436974) (lf 11879456911) (lf 11879456911)) (node (lf 62126769446957) (lf 9150368781461153497132) (lf 62126769446957) (lf 62126769446957)) (node (lf 138553297944788) (lf 1062939679260966920) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023808609) (lf 1153052355081388100) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 85232590831888008332066826) (lf 774704907478728732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 9372081032898448162936) (lf 4362543145) (lf 4362543145)) (node (lf 7449960547) (lf 8191147079233580695564) (lf 7449960547) (lf 7449960547)) (lf 3277083)) (node (node (lf 1297089473536049176) (lf 6641539518842936737816) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819226783) (lf 9933086740) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202545) (lf 8781388850795878055956) (lf 70926084202545) (lf 70926084202545)) (lf 3178845))) (node (node (node (lf 1105927) (lf 138551552508028) (lf 1105927) (lf 1105927)) (node (lf 1450157) (lf 8855193846986918133790) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1153057310265835630) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 1062939679261229092) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1135001672419639340) (lf 132504104607917) (lf 132504104607917)) (node (lf 1144036915530088654) (lf 140746078846984) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002353) (lf 8781650099156684619868) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 51129237069837) (lf 783718703803252776) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 4698038280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68727060930605) (lf 130851279847436) (lf 68727060930605) (lf 68727060930605)) (lf 3178801)) (node (node (lf 55528894308389) (lf 9371729699350954491928) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 135800692441124) (lf 581699) (lf 581699)) (node (lf 2023669) (lf 9932685332) (lf 2023669) (lf 2023669)) (lf 3359079))) (node (node (node (lf 106507) (lf 954870333855924252) (lf 106507) (lf 106507)) (node (lf 15906218149) (lf 7084324435803647606824) (lf 15906218149) (lf 15906218149)) (node (lf 2039961) (lf 792711602964119560) (lf 2039961) (lf 2039961)) (node (lf 141304224719085) (lf 9445795905419894161444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339658901) (lf 117660831187030) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 8486529190285791756334) (lf 1482805) (lf 1482805)) (node (lf 15504007331) (lf 15972810760) (lf 15504007331) (lf 15504007331)) (lf 3227907)) (node (node (lf 1302559) (lf 1116987275252531244) (lf 1302559) (lf 1302559)) (node (lf 16980074669) (lf 135805658841096) (lf 16980074669) (lf 16980074669)) (node (lf 1080994218402152620) (lf 738668408778031118) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3522871)) (node (node (lf 8412526040113757855876) (lf 711654509474201628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647179) (lf 98418102403120) (lf 647179) (lf 647179)) (node (lf 8389599349) (lf 738675005847797786) (lf 8389599349) (lf 8389599349)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 8855220867485170778140) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695887) (lf 129754385449028) (lf 1695887) (lf 1695887)) (node (lf 1040503) (lf 1153006175592677402) (lf 1040503) (lf 1040503))) (node (node (lf 81605370723245044522893318) (lf 1144021519011135528) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040452239) (lf 1134999473396383784) (lf 16040452239) (lf 16040452239)) (node (lf 68725987057755) (lf 84666958954504) (lf 68725987057755) (lf 68725987057755)) (node (lf 140203773386943) (lf 140746078863428) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7895918115861830975622) (lf 1135043458626453624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 9298276022413756923988) (lf 1564839) (lf 1564839)) (node (lf 61029808136231) (lf 84671790792716) (lf 61029808136231) (lf 61029808136231)) (lf 3293455)) (node (node (lf 4362330141) (lf 1117024658647875696) (lf 4362330141) (lf 4362330141)) (node (lf 4228341807) (lf 693635709898276884) (lf 4228341807) (lf 4228341807)) (node (lf 140203907735727) (lf 8117261028144852451348) (lf 140203907735727) (lf 140203907735727)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 107214464483380) (lf 1409359877) (lf 1409359877)) (node (lf 15772115119) (lf 9298185919634883772444) (lf 15772115119) (lf 15772115119)) (node (lf 46734814781461) (lf 1112518865097424988) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 130852219371546) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 1144021519413788718) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678124) (lf 9150395803058917769260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 138553297895580) (lf 96761721257992) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023611969) (lf 1071977664975962182) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 120409073901723) (lf 85771571429404) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 98415820259336) (lf 8120639529) (lf 8120639529)) (node (lf 16846266603) (lf 9395798028) (lf 16846266603) (lf 16846266603)) (lf 3211553)) (node (node (lf 11208532131) (lf 8855148807692109463576) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 738675004706947098) (lf 4362592305) (lf 4362592305)) (node (lf 16175194349) (lf 8117360107336654782484) (lf 16175194349) (lf 16175194349)) (lf 3293533))) (node (node (node (lf 1543626759) (lf 878300893584719896) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 7084333437505344225310) (lf 11611185293) (lf 11611185293)) (node (lf 12618104419007622332438) (lf 738667307118723080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889607261) (lf 11006427172) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 29139004497941) (lf 1080971125838446656) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 9371972904725949218860) (lf 132503030800529) (lf 132503030800529)) (node (lf 1144036915261587614) (lf 129749620408328) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358904001) (lf 140752253354076) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 51129237020685) (lf 1026913083681701928) (lf 51129237020685) (lf 51129237020685)) (node (lf 1532059) (lf 120954265763848) (lf 1532059) (lf 1532059)) (node (lf 13429788193594314407980) (lf 5682263785514463297550) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326257)) (node (node (lf 88255274414894044026257412) (lf 1080947480969609240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459212463387459588) (lf 1112510065246175268) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2007219) (lf 120956211920916) (lf 2007219) (lf 2007219)) (lf 3506535))) (node (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189316623) (lf 9150359772062875484200) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241869907) (lf 1062927584632881160) (lf 6241869907) (lf 6241869907)) (node (lf 17249050861) (lf 999895880608284720) (lf 17249050861) (lf 17249050861))) (node (node (lf 6641530511650192507012) (lf 126456924258400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 1080962874132398132) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 59930162520101) (lf 1153052355081388040) (lf 59930162520101) (lf 59930162520101)) (lf 3178761)) (node (node (lf 2080563215) (lf 95667176079406) (lf 2080563215) (lf 2080563215)) (node (lf 16980123829) (lf 98415686483980) (lf 16980123829) (lf 16980123829)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999)) (lf 3350935)) (node (node (lf 6912598055) (lf 6420223628153316507676) (lf 6912598055) (lf 6912598055)) (node (lf 1695939) (lf 999895880608145456) (lf 1695939) (lf 1695939)) (node (lf 8389566549) (lf 90170288537626) (lf 8389566549) (lf 8389566549)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 864776896805077020) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 16174932113) (lf 120952453644339) (lf 16174932113) (lf 16174932113)) (node (lf 2089207) (lf 1062934181703106586) (lf 2089207) (lf 2089207))) (node (node (lf 113810124972175) (lf 107213927219244) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189365801) (lf 9372026945722454507560) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057693) (lf 10334978056) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881518900173848766) (lf 1071977664975962180) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3825410069) (lf 774702708455473176) (lf 3825410069) (lf 3825410069)) (node (lf 2023591) (lf 1135039055815114848) (lf 2023591) (lf 2023591)) (node (lf 1108016365720846502) (lf 738667309266403340) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178773)) (node (node (lf 6510092319) (lf 1144050654458658936) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 792714901700608020) (lf 8523341855) (lf 8523341855)) (node (lf 9372026984762366017710) (lf 8781343814799604269076) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 117660831580246) (lf 2483134469) (lf 2483134469)) (node (lf 128655344107682) (lf 9298239962830412316700) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804051) (lf 16577708126) (lf 14832804051) (lf 14832804051)) (node (lf 8255266875) (lf 9445804907121590779930) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570224147) (lf 1026927929504596020) (lf 5570224147) (lf 5570224147)) (node (lf 132503030849709) (lf 954857685445673004) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701855) (lf 1062946276330831880) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889525345) (lf 1153043558988234822) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 981886983818403986) (lf 1144000076923781148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 81371846574088) (lf 12416622745) (lf 12416622745)) (node (lf 1958123) (lf 1152998479011299340) (lf 1958123) (lf 1958123)) (lf 3522851)) (node (node (lf 15235080355) (lf 756688306724732952) (lf 15235080355) (lf 15235080355)) (node (lf 11806492703664705568816) (lf 98416626008090) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248952557) (lf 8781442893991406600212) (lf 17248952557) (lf 17248952557)) (lf 3277151))) (node (node (node (lf 11208351879) (lf 1035935126880305176) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 864777996316704798) (lf 15906218125) (lf 15906218125)) (node (lf 14967038103) (lf 990868890009567240) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025499227619436) (lf 8707854084876131860516) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83417800140907063963435012) (lf 963886881576763476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 810743596881182766) (lf 434227) (lf 434227)) (node (lf 8657838175) (lf 1062970465587003400) (lf 8657838175) (lf 8657838175)) (node (lf 1157564759124410608) (lf 130856782774366) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 10537361549) (lf 1134999474738790440) (lf 10537361549) (lf 10537361549)) (node (lf 12953542837) (lf 122053777408008) (lf 12953542837) (lf 12953542837)) (node (lf 139104127639781) (lf 8707529813608332689422) (lf 139104127639781) (lf 139104127639781)) (lf 3473717)) (node (node (lf 125905424130181) (lf 9150666008041444212760) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 11006271524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056419) (lf 8707863083279293595668) (lf 2056419) (lf 2056419)) (lf 3244397))) (node (node (node (lf 95117487743109) (lf 86867861594142) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 8855220874082240544808) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376087579) (lf 738671705165299720) (lf 6376087579) (lf 6376087579)) (node (lf 16980549853) (lf 8191345257408394657840) (lf 16980549853) (lf 16980549853))) (node (node (lf 7822230220957683957892) (lf 139651063988320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16443154581) (lf 1116998268757999680) (lf 16443154581) (lf 16443154581)) (node (lf 13134604257418382426148) (lf 6493920523659648335884) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293449)) (node (node (lf 87421577519247) (lf 1026926277821235264) (lf 87421577519247) (lf 87421577519247)) (node (lf 12148121757) (lf 1152998479011143692) (lf 12148121757) (lf 12148121757)) (node (lf 69826438324327) (lf 1152999578522927118) (lf 69826438324327) (lf 69826438324327)) (lf 3195205)) (node (node (lf 11342766215) (lf 8855193845887406506012) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 11812134960) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 792718201510559770) (lf 7852433461) (lf 7852433461)) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 107212585435160) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 8412670146501176623132) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5704933395) (lf 2023494) (lf 5704933395) (lf 5704933395)) (node (lf 13872528070710259515448) (lf 120956614574106) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927837191354318991) (lf 1135014320024813612) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 62125695688745) (lf 6641611587432091074604) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861148) (lf 792723697592205320) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023841393) (lf 15838576708) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12416393365) (lf 1080947483117223960) (lf 12416393365) (lf 12416393365)) (node (lf 4362543157) (lf 1144052852273938528) (lf 4362543157) (lf 4362543157)) (node (lf 1925227) (lf 9445471633052583362572) (lf 1925227) (lf 1925227)) (lf 3424537)) (node (node (lf 6510092313) (lf 7084252369413516525592) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 81371846983700) (lf 17114341567) (lf 17114341567)) (node (lf 9372022478413690945710) (lf 738671707447132180) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 125357412974692) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 9372080982320913285148) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832803989) (lf 15972810803) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 90164651655204) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1144021519816441908) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783057) (lf 8412679162496524402732) (lf 106114751783057) (lf 106114751783057)) (node (lf 105785658228184424664121374) (lf 122052099473416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926621089857) (lf 1071986461069115462) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1946378253) (lf 1026907586123563038) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 135801497583624) (lf 16711688377) (lf 16711688377)) (node (lf 68727060930667) (lf 9445723834631716569100) (lf 68727060930667) (lf 68727060930667)) (lf 3309863)) (node (node (lf 55528088969251) (lf 6641611576436974796824) (lf 55528088969251) (lf 55528088969251)) (node (lf 17248559281) (lf 1112511164086730778) (lf 17248559281) (lf 17248559281)) (node (lf 1007733) (lf 1062930883168206868) (lf 1007733) (lf 1007733)) (lf 3375461))) (node (node (node (lf 1188963496369373188) (lf 878294296783290396) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686285) (lf 1080950779504492574) (lf 11879686285) (lf 11879686285)) (node (lf 1761433) (lf 1071933684510195720) (lf 1761433) (lf 1761433)) (node (lf 17249050875) (lf 8781650068370359042084) (lf 17249050875) (lf 17249050875))) (node (node (lf 83418980840616371656237060) (lf 1080980471888609364) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 1080959575597514798) (lf 1482931) (lf 1482931)) (node (lf 7181475939) (lf 1062971565098647560) (lf 7181475939) (lf 7181475939)) (node (lf 1157564758855909568) (lf 140753327095916) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 121506572181645) (lf 954857688666898476) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550840493) (lf 974856) (lf 12550840493) (lf 12550840493)) (node (lf 132507057823917) (lf 693632412504244238) (lf 132507057823917) (lf 132507057823917)) (lf 3408183)) (node (node (lf 8412526040113757855906) (lf 6198817663272125448220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1062947929356861476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859763) (lf 8781713109969049321492) (lf 1859763) (lf 1859763)) (lf 3162479))) (node (node (node (lf 94567664820356) (lf 878307491728326696) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879702671) (lf 9371810772940340330536) (lf 11879702671) (lf 11879702671)) (node (lf 14832853147) (lf 990873288056143880) (lf 14832853147) (lf 14832853147)) (node (lf 70927023726687) (lf 129754184122416) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 9298239982621621616704) (lf 1515699) (lf 1515699)) (node (lf 134156258156770) (lf 81373255860236) (lf 134156258156770) (lf 134156258156770)) (lf 3244301)) (node (node (lf 122606218043535) (lf 1144019868133081152) (lf 122606218043535) (lf 122606218043535)) (node (lf 864793395117523100) (lf 738668407637180430) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 110621361578709332567834670) (lf 9445732842930482954254) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342661)) (node (node (lf 11745419399) (lf 6862963500321660567580) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 120952453627955) (lf 6375989319) (lf 6375989319)) (node (lf 16712114357) (lf 8707655920994969059354) (lf 16712114357) (lf 16712114357)) (lf 3424633))))) (node (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 6641611578635998052380) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731087) (lf 1466436) (lf 7449731087) (lf 7449731087)) (node (lf 16443547829) (lf 10335322138) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593097067773902854) (lf 1080971124227833896) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040452263) (lf 1035920280117837864) (lf 16040452263) (lf 16040452263)) (node (lf 16846119067) (lf 1153002877057400840) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985951) (lf 573508) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671546515) (lf 1117024662070427760) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 1026937269984690260) (lf 1564851) (lf 1564851)) (node (lf 134156258156708) (lf 693631312992616460) (lf 134156258156708) (lf 134156258156708)) (lf 3211535)) (node (node (lf 999903581552459918) (lf 136349106503776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 132507192090799) (lf 6493947549655459119124) (lf 132507192090799) (lf 132507192090799)) (lf 3195211))) (node (node (node (lf 873787397950718084) (lf 94567664025611) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550791341) (lf 1116978477548699676) (lf 12550791341) (lf 12550791341)) (node (lf 1744981) (lf 14764703795) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8707863086577828479002) (lf 2056315) (lf 2056315))) (node (node (lf 11879456909) (lf 1035935128356700206) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446953) (lf 6862999537914772619308) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510666338460) (lf 1071946878649925640) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023808577) (lf 999920069864292422) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 85232590957989897477251082) (lf 837755302262030364) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 135800021213210) (lf 4362543129) (lf 4362543129)) (node (lf 8255299691) (lf 96766418878476) (lf 8255299691) (lf 8255299691)) (lf 3293467)) (node (node (lf 1297089473536032792) (lf 7084261376612771282968) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325167) (lf 16577101844) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186161) (lf 9445471637450629873684) (lf 70926084186161) (lf 70926084186161)) (lf 3195229))) (node (node (node (lf 1006706695) (lf 139651064135806) (lf 1006706695) (lf 1006706695)) (node (lf 11879686285) (lf 7895981169550786134046) (lf 11879686285) (lf 11879686285)) (node (lf 52232641470535) (lf 639588113840177160) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846119099) (lf 1071946878650187812) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 107215269396544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1144008871808598060) (lf 132503030833297) (lf 132503030833297)) (node (lf 1004422578034032798) (lf 120952453644296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304359002305) (lf 9445732885811436437596) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1946329101) (lf 864783497096069160) (lf 1946329101) (lf 1946329101)) (node (lf 1531963) (lf 7986528264) (lf 1531963) (lf 1531963)) (node (lf 68726792429613) (lf 140746884644876) (lf 68726792429613) (lf 68726792429613)) (lf 3211569)) (node (node (lf 55528894341157) (lf 810731502253277208) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 990882084149420068) (lf 680003) (lf 680003)) (node (lf 2056437) (lf 1071938082557181972) (lf 2056437) (lf 2056437)) (lf 3408231))) (node (node (node (lf 122891) (lf 107212853477404) (lf 122891) (lf 122891)) (node (lf 130303739076749) (lf 774711501327269928) (lf 130303739076749) (lf 130303739076749)) (node (lf 136353804877976) (lf 990869989521211400) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224719069) (lf 9445804912619148918820) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99516071190661) (lf 1080981571400237142) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363446580124630417428) (lf 9150666020136072118318) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8634112179769926238370) (lf 17180917768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3252619)) (node (node (lf 2080595983) (lf 1135001673762045996) (lf 2080595983) (lf 2080595983)) (node (lf 16980074653) (lf 140749501890568) (lf 16980074653) (lf 16980074653)) (node (lf 1135039063399415980) (lf 8117306060842591354894) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359035)) (node (node (lf 2751782947) (lf 8855148809891132719132) (lf 2751782947) (lf 2751782947)) (node (lf 745539) (lf 135801497747504) (lf 745539) (lf 745539)) (node (lf 8121131093) (lf 738675005982015514) (lf 8121131093) (lf 8121131093)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 9150368772665060474908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040845519) (lf 135805524607044) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 990876586591436826) (lf 974951) (lf 974951))) (node (node (lf 87420906365063) (lf 878300894926897196) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458745999) (lf 1144006672785342504) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725718605909) (lf 84667093172232) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445881521099734106334) (lf 999920069864292420) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 1144050657881211000) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1080981565830070358) (lf 1564823) (lf 1564823)) (node (lf 13208400242012121219110) (lf 8707556834106585333772) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326223)) (node (node (lf 6509813789) (lf 1135039057157390448) (lf 6509813789) (lf 6509813789)) (node (lf 8523341883) (lf 693635714461679636) (lf 8523341883) (lf 8523341883)) (node (lf 140203773485287) (lf 8191048004439824875540) (lf 140203773485287) (lf 140203773485287)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 107214867136570) (lf 2483101701) (lf 2483101701)) (node (lf 102266259734690) (lf 9298194926834138529820) (lf 102266259734690) (lf 102266259734690)) (node (lf 64327672045637) (lf 1153057309057876060) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 140747824168986) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 878307492533633076) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678120) (lf 9371756731943835041836) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1826911) (lf 990888681219162120) (lf 1826911) (lf 1826911)) (node (lf 70926889590897) (lf 1153042459476590662) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 837756402579759250) (lf 1080949682140479516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 135799215603720) (lf 8120639513) (lf 8120639513)) (node (lf 1941739) (lf 1152998479011282956) (lf 1941739) (lf 1941739)) (lf 3277089)) (node (node (lf 1351843) (lf 9150296712871999160344) (lf 1351843) (lf 1351843)) (node (lf 8657575999) (lf 806234503587856410) (lf 8657575999) (lf 8657575999)) (node (lf 132507192107185) (lf 8191147083631627206676) (lf 132507192107185) (lf 132507192107185)) (lf 3342685))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 783713203023888414) (lf 15906218149) (lf 15906218149)) (node (lf 12618104422856248573974) (lf 792710503452475400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019293) (lf 1153011673150832676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 46731190542357) (lf 1116999922857476160) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 9371950412022486253726) (lf 140746078863368) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 8781713149551467921500) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 86322065875085) (lf 1035920282936459304) (lf 86322065875085) (lf 86322065875085)) (node (lf 2056379) (lf 135804450734088) (lf 2056379) (lf 2056379)) (node (lf 13429788193594314358828) (lf 6051198666989325418510) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375413)) (node (node (lf 99517413531813) (lf 1116976278525444120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221259480481796) (lf 999889283538378788) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023651) (lf 8707854076080038838292) (lf 2023651) (lf 2023651)) (lf 3539303))) (node (node (node (lf 1206988890263601156) (lf 1135014318951071772) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026184060967) (lf 9297933724652820332584) (lf 61026184060967) (lf 61026184060967)) (node (lf 8255152219) (lf 1071934784021839880) (lf 8255152219) (lf 8255152219)) (node (lf 17249050845) (lf 11811717168) (lf 17249050845) (lf 17249050845))) (node (node (lf 7822122132367603810436) (lf 131954482479200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622741) (lf 9298239976024551850036) (lf 12416622741) (lf 12416622741)) (node (lf 55531981545509) (lf 78074720927756) (lf 55531981545509) (lf 55531981545509)) (lf 3211529)) (node (node (lf 4228112399) (lf 1080959577745129518) (lf 4228112399) (lf 4228112399)) (node (lf 12953428125) (lf 1112510063635562508) (lf 12953428125) (lf 12953428125)) (node (lf 69826572574823) (lf 9530015758) (lf 69826572574823) (lf 69826572574823)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 7084306414808068325404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794255) (lf 1112511165563125808) (lf 1794255) (lf 1794255)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 8855301932278463594524) (lf 97318121824421) (lf 97318121824421)) (node (lf 1974417) (lf 120954265763910) (lf 1974417) (lf 1974417)) (node (lf 2023655) (lf 1071941381092065306) (lf 2023655) (lf 2023655))) (node (node (lf 96217938911367) (lf 1026927928967725100) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 9298275998224501112872) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 1062934181702746120) (lf 68725718556701) (lf 68725718556701)) (node (lf 9408965512754617893054) (lf 14898937924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410057) (lf 810731505474502680) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 1144046255204073568) (lf 2023575) (lf 2023575)) (node (lf 135255434215590) (lf 738667309400621068) (lf 135255434215590) (lf 135255434215590)) (lf 3195157)) (node (node (lf 4362313753) (lf 1144052853481914492) (lf 4362313753) (lf 4362313753)) (node (lf 12953575611) (lf 1112485874916261908) (lf 12953575611) (lf 12953575611)) (node (lf 8855513644349823500462) (lf 9445426601454356086804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 9664462859) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124066) (lf 9372026939125384740892) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295916693) (lf 15838576691) (lf 14295916693) (lf 14295916693)) (node (lf 17114833147) (lf 792723698934480932) (lf 17114833147) (lf 17114833147))) (node (node (lf 5570256915) (lf 1080971125033140276) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 8412670155297269645356) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364451359) (lf 1071953475719790600) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889525313) (lf 15838576710) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 981886983952621714) (lf 756691608480841758) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 135799618306056) (lf 16711622837) (lf 16711622837)) (node (lf 1925347) (lf 120955675049996) (lf 1925347) (lf 1925347)) (lf 3195173)) (node (node (lf 1859747) (lf 6420241640352802766872) (lf 1859747) (lf 1859747)) (node (lf 12953575601) (lf 135800021352474) (lf 12953575601) (lf 12953575601)) (node (lf 16175177905) (lf 81368558632980) (lf 16175177905) (lf 16175177905)) (lf 3318163))) (node (node (node (lf 91269532598407) (lf 1080971123154092056) (lf 91269532598407) (lf 91269532598407)) (node (lf 11879686309) (lf 8855301933377975222302) (lf 11879686309) (lf 11879686309)) (node (lf 1108007568553951382) (lf 999876089398525960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619420) (lf 9445723847825856102436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980732527781374738436) (lf 116561319559252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 8855247898978539700270) (lf 483379) (lf 483379)) (node (lf 8657838173) (lf 1071977664975962120) (lf 8657838173) (lf 8657838173)) (node (lf 9482770506747171700928) (lf 140752387571806) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 121506572230797) (lf 1144006673993547816) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953542829) (lf 135804584968200) (lf 12953542829) (lf 12953542829)) (node (lf 130307900350637) (lf 9445399576558056931342) (lf 130307900350637) (lf 130307900350637)) (lf 3506485)) (node (node (lf 125906229502117) (lf 9298239960631389061144) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 12013830180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056403) (lf 129752305074196) (lf 2056403) (lf 2056403)) (lf 3260781))) (node (node (node (lf 95118293082253) (lf 107212987695134) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 864783493874843688) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967087323) (lf 792714901499052040) (lf 14967087323) (lf 14967087323)) (node (lf 16980484317) (lf 120958090969136) (lf 16980484317) (lf 16980484317))) (node (node (lf 7822230220957885309060) (lf 1035953271707844708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 1135012667535917120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13134604253569890156580) (lf 666609715228344332) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326217)) (node (node (lf 105014032031887) (lf 1080969473349779520) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980025517) (lf 1152998479011700748) (lf 16980025517) (lf 16980025517)) (node (lf 69826438324271) (lf 120955809267726) (lf 69826438324271) (lf 69826438324271)) (lf 3227973)) (node (node (lf 15503532199) (lf 9297915703657241051164) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1071953475719815216) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 8117360110635189665818) (lf 16980582645) (lf 16980582645)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 107212853870620) (lf 1597575) (lf 1597575)) (node (lf 96768366002340) (lf 8486457122796149047324) (lf 96768366002340) (lf 96768366002340)) (node (lf 102157552558725185994768402) (lf 130853897093190) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264583224) (lf 8707854079378573721626) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 927837191354310790) (lf 1144021519279570988) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62126769446959) (lf 7084333445201925619756) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839492372788973043740) (lf 990882084149297160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841377) (lf 15972810820) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 101165338640532) (lf 1116976280136253464) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825639465) (lf 9298276037806919712880) (lf 3825639465) (lf 3825639465)) (node (lf 7449976939) (lf 792710504794947596) (lf 7449976939) (lf 7449976939)) (lf 3162395)) (node (node (lf 1297071879068287000) (lf 702645111196188696) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819325103) (lf 990873288056397844) (lf 12819325103) (lf 12819325103)) (node (lf 1974385) (lf 8117306064141126238228) (lf 1974385) (lf 1974385)) (lf 3473751))) (node (node (node (lf 10000375941) (lf 126456924602470) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 6420223629252828135454) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416725) (lf 15973376110) (lf 16443416725) (lf 16443416725)) (node (lf 17114816747) (lf 990882084149559332) (lf 17114816747) (lf 17114816747))) (node (node (lf 14161191059) (lf 107214866743354) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 9371909854331165917228) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245099679) (lf 557064) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926620958785) (lf 1153052355081388102) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6241361947) (lf 1080950781652107294) (lf 6241361947) (lf 6241361947)) (node (lf 12416524441) (lf 4563820552) (lf 12416524441) (lf 12416524441)) (node (lf 68726792478821) (lf 122055186694156) (lf 68726792478821) (lf 68726792478821)) (lf 3375401)) (node (node (lf 55528894275619) (lf 783709904489005080) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231119024) (lf 10335182874) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1007715) (lf 1071938082557165588) (lf 1007715) (lf 1007715)) (lf 3391845))) (node (node (node (lf 1188972292462395396) (lf 878296495806578716) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906250925) (lf 1116979577060327454) (lf 15906250925) (lf 15906250925)) (node (lf 2040021) (lf 1152998479010824200) (lf 2040021) (lf 2040021)) (node (lf 139105067180253) (lf 129753378816036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86321931657363) (lf 1117009268907638868) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 1116988373153349678) (lf 1532083) (lf 1532083)) (node (lf 6778806307) (lf 1071978764487606280) (lf 6778806307) (lf 6778806307)) (lf 1157563659344281792)) (node (node (lf 14832345237) (lf 963864887921655852) (lf 14832345237) (lf 14832345237)) (node (lf 12550840477) (lf 2023432) (lf 12550840477) (lf 12550840477)) (node (lf 139104396091565) (lf 8191048001141289992206) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 6641539521041959993372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647235) (lf 1112518861339328548) (lf 647235) (lf 647235)) (node (lf 1728691) (lf 9445795896623801139220) (lf 1728691) (lf 1728691)) (lf 3211631))) (node (node (node (lf 94568470151309) (lf 954870334661230632) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040468655) (lf 954855486422417448) (lf 16040468655) (lf 16040468655)) (node (lf 14967070931) (lf 999880487445102600) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 130853695766576) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080563219) (lf 1144039662764933220) (lf 2080563219) (lf 2080563219)) (node (lf 1564857) (lf 9372026958916594040896) (lf 1564857) (lf 1564857)) (node (lf 1099008066820260004) (lf 8707529812508821061644) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260685)) (node (node (lf 122608365592719) (lf 116557897007188) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671697354924) (lf 806234502782550030) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 110620845065368920025317422) (lf 129751902421006) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162439)) (node (node (lf 15503581351) (lf 7822194192156302082076) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 120954265763908) (lf 7449731143) (lf 7449731143)) (node (lf 16980549861) (lf 8781442897289941483546) (lf 16980549861) (lf 16980549861)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p28852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77a3b2c47b0ec9415e1f784a685030a0418c47e38f6e1f8a82ac67d0b0106ee0dd80d48113014403383c50dde1c1c3c0805d00be021c04483d701fa0e440f48758a0a700dc12084f30dcd4146123807ea09f147c2c047599f82017419587589e973d2c107504d8faa152a37bc76d0ded412e29a827f04613bfe0258fc083cb0bec2e18eff0eb907760f2801703b941260ba83188ecb11e42f0472f85f61dc43b24721900a1c82379c6f30e5d411e01080f29ff714dc7fd4f6786320154142809e8f4f3d9c3d35039890605e481c50458dde1bee40286faa0870ecc328897aa0830f241fc503f814616142c6801f1dcd40f646388d30d4a233a3d5c7ab0fc21de281dc477094d40e609890378036026281ac6410d252a5e54b8a8d0d4a2a6a819cdd708623a72818c28906311a2e345828f0b3140be1468ee2a05b25f44b986a512f140ae26b849c9ff3026404e801f1ff140a614685350461409e17280f2a04b14e42f0422b84560fe2811c24d204306bc11a47c98ffe1f2280fc53504651d363b6874c8fdb1fb42e1501d817a03d2802c01d03bd3f2e146853520093e4e80a85e08de71f84379471782f23f2a031c8050e2d0186031800100c10f9601b83e507be12a42528139084e3e4c039501b8dfe3f740d3501981b61c663fb87188e3f1c7c40187728f3b1ffc3ce5017835e078280ac3cb0a6e0fe2809c5390a6e1782808c1131f3e403e0cf900d8e3e200c395500b851a3f62804c6890995401e29985310bc1401611b801d013d400e1a38236a003007411b4fff80460fe27fec10f01dd3fee0db82369ff3161c1fc4ff78b623fd634485989fbf01047ef4ff387f23fc61e585e09fdf09347a24fed835e08ba7f5c1af03b53fa6268849c9fcf0bc40794f9f87ca0f847cf4fe5802a04d27f1c24d1e693f4e02081af1fa53f860518f348e071db43814fdf849a02027eec7e10e5d3f6e40287a69fb314d42cc4fd7887a129a7eac53507f13f4e12681da9fa30a3429a8f449f8f00ac7e34fcf868e3f3629a82369f9702f424181309f9300ac0374fc787c63ee2267c6190c2a133a7e2c6190c2a13127e1c17f074e027a28ac3090bba14527e0c02b00bd3efe1a681329f7b03bc1b580f29f7704f476f80af1f311c963f087248cbb197433485e09f733ed40374fb785c60b840134fb59dd215327d9c20b03913ec6146809a8e971edc3a54f95806e3e5276fc0650066051c03647d983d63b7a266c7b70fb1132626683ef0991162e1f883f7098d16162c5858507f13d6630a83a31eb11a4e30a86929f5f0d041114fad8b621062382c70510061bb23c7c78f07d51bc63fb86f09ee3109c25248139ee2204a7d5c7070fa720143e94fa9873a1b341df4fa7829637da7d2c30305fe060240ac8151025189630983410c493e8e23a817302493e8618783be9f3f02bc0924f9d9f2201ba7cdc7070eeb20143ba4f99824a3e5e77686f89f2b01b47c9c3cd1f231c0c3b6877c9f1f0c4c0c04f8d8f061fdc3844f8b8c1e3b7a3b7c76f0ee220423a9c7ff0ea53e2606882ea8ecf20543b34f87828a36227c2c1f70a2d3e0e67b813d1b113656680813d1b293e060688dba9eff061c1754f7d8c2618927aac6131ea93dee21a85e09ef317fc2ad86789eef0e6c1df4f6d8c160c8c7b64f758c260d047aa4ef9874e165a3acc20f05f63be439f46e98dd21d62175c2d505d53dce30a86370d1d1e5640587949eb7185c7ad4f71902a1fe23a1c7e90e851ff63ff87fc90031d0c3f488009edf0cb430582d50bd207047b6c61f05d2061e3a887fa8307060c18781869ed706847b4c6fb1ecf20143964f658baa19e27b1ce1d027a34da38ec7ff0e393d863cf87cb8fd21f2a7afc4911d213d7630985f91eb60c0431247eb8c2617f419b86248dd71bac3f585c29eb7138428b475190161d427acc6430d251d6e375875b05f51f1640a87c49eaf07fc2c485189eab17dc3124f538c6e17827a8c60705ed3d3e16f86150c86178217bc2dd05ed3d3631783489e971f1440a873e8f3320543cc4f498c6e1a427a3c52f1e8b06bc1184f4381ae1c6e3bc85078fc21c6a280c5010b92141a7a0caf9162e1af458d4f3f817a04c279ec60509f93cee19f82229e7300fc03d4f3784ce3cd6020807c8fab1f543bbc7f70eed113e308844e9e6700fc0ae807a84b3096403e42258d1216641fb84c4843f087c18082249e6300d411d806f1e5f0aac37d88050e8d3cb613f85968dcf01bc37e86e70eee0f3a795c6ff1e531f843d54f27878613cc1e74f25878613cc01e83ce9e4714bc1fc4f218a520fe278fc2550ac93c762db84189e371dec39dc7b70e753c6623f85e09e2f16b429485649e2b09d47854f1389060fe239cc0350e7201be032806e9e23005c783c0a71e0d3c3e20585969e1b00f4105804b00bd3c2e03380889e1310347824f07848e01f2782c27d01353c0e2258f018b861e6c77fc80b0fd91dfe401877e9dfb168c2a54efb85f61d3c77cc8150eb53bde23584bc9deb044c0d04ef380a20222778c6f91ddf200c3824eed90061c7a775c721100a1c1a774c7d90f6e1c0239cc1cb0dfa1fdc39c4ee7881a026a772c4910bda195a1a4c2d70691038e20d844a81bf037c07180269dc7104c04f451b83fe146a770c31d05aa071c1744edf89b6143a573c2a5052e2b9a30dc60b0c35) (ReplayFast.packedGroup 6 0x12a425386010c7217828a9c00500b9454621383cca29f02bc88e43a38c860e8c348514d808e00ec82dd0fb20b6427a8a5c3a10269427e01d909ea293098403e46f38de60682887c17109a6443a8a3cf2907d5451684491090e1e1eba8a1c53907f145062bf87e30e1944fe0238f9ea27b00b402390fb0dde1bb43908eef1f3d44ee0b38fcaa273016c172820503b544de2798efd8a3e3bf289ac6fb1dbd44ce23b84a7095210ec21a8ff38cbe43647f9513182d61fda897c4771e4544b6201873c85030264140809aa257437403951298872436285fc1af217d40c61429030a24f05f40bf831885030e94140508989a64222892c6ef0df63fe2891c8070ca9448626d9118a23f0bfc0c2511d82d6446e23a8124837706ec37050af828e42bc87d4fe7823a3f9a88cc3d907b60ff4225511780a6015418c504982ee41223c3c7970f0d3d2e0f58f4b0f751e6e20d844b08661e543cd511588e2059c83b8124a22700740f05111823a046c18c510fa2120684886cfdd0e15442620291089f3f059c7cf8086a21702bc06b510982e2021a820c3cb2081441e2288424a20b01442008167027a440e0438ef100d941660d79058a20319c422084aa9e2714a478950ff808e017287ed0dd00d943ee089805c9f1b0f647c68086a1f314d478950f7846208d40f9839f052143d61188017010143ce1338041010143c612a8080a1df095403f50ed9f22414a875c5070dfd43a611d806ea1cf06dc27341bf837e036a3f9c1730fe5439686d8ef2a1c709e411850e1880a05cc04550df81da18240774fb188263ec286ecf91079d436e38386fb00dd436629690d78a56178286ac56707f2192c234849ea1a706dc28150d187b209ac2848596a19f0a3411b50cd89d20f3a865c75f0f654326102805ea18f09242b250c5a0ce1c1402d50a9880a42a2861c0bf0849430601081de81ef0f647c68ef281e303dc00a80f0a17f093c0ef50bd8476082c7e490451f8142ee2978249046142e62aa83f8a16f12142f050b5851a3d1a859c7c70f1a13d2820c5630ce2197c3b290410bc142c602181df004203ba857d04500d94256294825b212942b611d8f0d208a3f22855c14d08621ffa854c173010d429e12a807ca14b10c406b50a39de23bca850c66b0ac5427e21883cca13b1be4039509b8746190c34b509989ea1edc3b150978f961cd284ac5af0ac9424e0db8234a0cf101c83350918e4a0faa847c27d1e8d423623a878f0e520492845c47102514226235849aa10f1df4842c70300d9420e37c806ca1030f5c1e6877f0ee541be837907aa0ff00fc07a507d8d12131283dc0af02860492084c1070212009a83cceef010d41de392870b010d41d60578124a0e7181422150718ca2169c2a74f9989d63e62837c71f20a541b6123904a9e27103c789506b8ca2169c2a65069a0b60f3a833c0471e29419613f8598a0c71ec43e3506188d61e3a40dc471024d1dae3b5881aa0bf05340198072a0a710c41e850399dda11c4092800f0e794046238900b815e04a27fcc02b00d93fde23a87f29f97011c0434fc7847e3f220dfc1bf0dc13eee0238f0a9f5b0fc41184fa388d21d7a7ccc1ab0e693e5613a8ef29f0b05cc3df8f6d800a021a405c51f04ea1602404c0470df23bbc785480588263f2a401c1ab0ec51d6601587588fff01947ca47f780d23eea3fac13b20211b9e01b86e68fe700cc7cc47f188263fe23f7c23f1f8d1fb62f48f6c844b103c11247e98786414a3eec40b1f591a2e209868a8fb3103c7d647c1881e3fda3dfc0691f451eee30787d88a23183c288450f8c1e143a1e6c3c307990f461e183d0879f0f0c1e7444b8c22112a071c61101c51876305861c8c3f182c30f444d8c221132340c60d0d011a0e30686828cff183433f43dd878a0f72095c0690255048e0348122825301a4094412780d2049a1eac3c507a90f6e1e283da87b30f141ec412580d20492045c06701150b9e16a82e685d30b5417442ed85aa0bb2042c06701090236033808c810f019c04343d7878a0f5a036c06500d901c6032807080e7019403947858826402a3b8c41120711c4e3b8871281731dc405c476b8ee21daa3b6c7ff0f091cce3ff87328e531db4394470f8eda1c3a3afc8050ebd004640280108e6f201439b47a18f761e823cbc7bb0f2d06ae3f481aa8f6f1fa43e047b190161fb2388c80b0e211b8e40586e28f23202c404478d90161efa0f7c7b703dd1b963fb86e48f071fdc3c1473d90061cf2370c8030dc11e2e40187dc8f13200c3d845c38fea170a3c3c7f30b851e163f785c28ec71fc42e1441f8f22107a1f5c78b07d51d863c483ea8ebf1e1c1f5475d8f1a0faa39ec78507d50bee3b182fa8e6b1d8417d47338ebe0bea398c75d05f507be39e81ee83571ccc0d547138e6a06aa388c731035502e638980b88dc71c4405c40118dc60042372c6e500211b8637080109de710040338ef29eaf185c7c24f498c2a3d22770c6171ead1a3e30a868e8d2f185434b46918c2a1a42212c3c908491a5630a8694818f0b8c06345178c2e145a28dc6170a35144e30b85128ba717cc77045198c2e1462273c3cb09cd115e30c84568a2b174c28a4f758d9e3dd27a3c24f1e8d1f8621384a68f6b1f843da4f9980ca05040578f9900e508a60108229026941761218f44a0b71dd437750598486)) (q (ReplayFast.packedGroup 6 0x17a96dc4e921f93eb62008faca5b316cc20c52d78cda159a39fc8150e7d4b56378805aa5a719dc2b3483b9076009a968c1ff05214b3e2fc8624a59b1c3c3dc51878116461c15652cb829601c2964c2ab064a0ab291dc25124754b1e0b08fdea58b00d487452c388fa4752960c6750bc14afe23b840909953efe23e81591f7d4af618c9031069608ba95dc20b04760ac292bc4d70766495a8ebc15123ad4ae6024805aa56f12a425383f90cea198c21c8ff0a56b419c13a92b2a48f101492352b3a30e0aaa958c25100fd4abe2f0900707964702956c161255700fc954c25101014a9e0518fe29deb052477a459d8a6a1672950d2a11e15408e1a39022a54b0fd401340a1848e0282951c04d02da021a8cfd19f00b94076021843d05e64072802c01320094a8638687e30b014a7e1ff9278a53b08bc94dc02102694a662388167024d4a5e09b8021045d02160b381a30e5a1cac3908eef011602141f09295800a0492949c2f303b540262079008a523054438b528f84ca14bc93e528d89f613e42f0528b840a13a40ee528988220262288c1eb09b61442943c171247105be0b78fcaa50b0d341194fff890e0d447ff5283880247ca940c24f2041434628f852721313eb60288eef0efe434478540a1814209f403e8013002e3eb404d4259814e096293fc471027e0492904c0370799418e26d852320c63e2a8f9c77f1dde01448f98087088a482293ec1af069a08d293dc3f70aa612aa93cc04b07b149de11f806ea4eb04e43f04499879a1eac24c52738ef613342a452719df63e22937c14b210b127484287aea4db3e5c036526b80da3e5c09352698296480e9018070a4cf11dc8c952658202038a8d7c157235d498e0bc8136a4c3012c02e525f87fe0f5a92ec021002e03ca823c043208e078a92dc1af03c5496620d8432a4af044c0d35255827a44fa929c78d0ff53ffe7ff8134a227004c8895251830e0bb2927c04301e600840f0524d888a492e20091f2a493012c370524782e63f2a922c6770cea13f2921c15f01e149062f3861ca47f0ea434a523d9ad235bc2798d7ea47705840405239808e467c02f5229815e00cc91481288c1303a43045237806e01ba83fc2dd05c641fa145c28705160c6291ac66f095948ce27e824f0a0548c62798d2c9f0b3bb477784051f0948be30c861308cd48b6023805118a543f601b90fca4570b840db8764a4531c9437f80728c13182417b522788be1b7a912cd1b09e6350a911c43b0ec9488602884010119455e2f49156a43f00dc7ce83cca43b0fdc1f7921b8c2e18542c9521980a2011c6565217808e017a90ac3f70102484e00b8234a423010c07646e787861b9a907c2ad230e3bca870d0e10f7f3bac3df5079808e41e437c520d814a35a2905c23f0b461532904c165098d481e7b68124a40b05348ee92039e56126a900c05107b147fe051807aa27b04ec89e51fd827a08fc03851fb87ee04b411b51f9806e4682250cf29094147de33e84bca0a3058482851f5867e08827dacfb500e547ce02883d6a0f711c483d51f184aa47be2978234a3db1ca43d751eb88e2019481c878f0df21ca4039812704720d1c11751e98f56126a8f3c67d1455479601580471f76021c7e0805d072203ec14a81e90eb1478e17780eca3c31c04386806f0002021a8efc02104694776019814d00d9476e02583d6a3b3051489fc03700d91c56089813b015e035c38a8eef1dda44fa8ebc0bd23ab0d3409a51d38fd6076a7dbc1f3043918ee0138fb703f20c6231cc6390c760fe28e8c3930cfd473e009801d03c5473629a905ca39717a430f4f898bda0c9c7c451c98b0a1a428e3c5290acd471631b8692a387029c03f4fe988d63fa27a5c06702e611d48bf80869e4f1bf437d87771e4e3d2c1e751c188ee103c1fc51bf806a090403751bda0c6143a8ddc51d0c96159a8dcc4a7095a11a4325873d0fa2153212cc04104b146de1f891b58b1613141d486909e97012c377878100ba017c1ec832b1e954106294904107f13ff63788ffca2d3012c2359168a3671d0c3aa514ba2963cfa3a0c20f0e8213d28d8c3f70ac946be23e84a68e831e343a051ad87ee129a8d5c03f02ba020287dc02d21f546a621a843b21b1469e24191a5829e3cfa8d1c02b2343052c036507d881e41f28cfd0790dd94676238849aa1af15ac2b2863921ad466e37286fca333059c04346e38dc61cc28cbc6890991465602590af805642ba8c9c66b0949464620884c6a31f3ba4037518d88e21d7a846c0af2119462e019806ea1bf437c2f05189831a0ab28c3ceef0e89461620281710115460e2418188a30314a42cc517f8e1e1e3a7cdc03108023f2c7cd83cea19f14d4867517d823a03ba8bdc00700bd41a601890689e373c6c0e551798dee017a8bbc17d013145d600e8230a0d33c342799068a2e7001402d51438902450a3aec4cd0eb945c637b878ea2df00f427983d0a2db014420080869ffb00c41e68ffd00b945a6237846d00620f5c02e80fd22d13ff62138ffca2d71d9c1a451238dd6448a8b4c3cd079e0f5c1ec842f09b63c0a8b3c7eb08cd459623b916382ba3f5a8b0c3130311457e20785290b561a242c9515d84ea022a78ac4071e29456e218909f0f5642228acc65109ae12828abc3230c39454e3bc877d0a0e1bdc8a980d6a0b700ec025905aa2ab) (ReplayFast.packedGroup 6 0x3f94040535d82c245da9a4c14926914d6e33e8afea69f02f40a89210a69310c48444b9180d22e4299bc48326b54c8e1d08184a4f713cc11e854a94d30944534522389fa181c0ed51e9a2ee129c33a8764a2ef12a491184ac9b1b051c09e814b1b19430600a90c0a25b01148649004a1d300dc0a290471e5601ca863c05322ed411e2388145093940661fb8566850301541404283850602727b8c56b24f615a2618c43123d2427a5fbc47108d6324a5f6d09f0e3e41ea22ad323213d05f629790c6821b014c0be84550176046c0864be98cee4d9c5e7c25f25a52efe0a590889773158c1fb84a4973f0ffc8ed4b9188ea1cf25c2c2f3208e0774087820500c12c9e0ee91cf059a0aec04d4aa7822643ec00280d493f711d40b58126870b0b7416f8384924f0b8c16f8134870714bc2b1412384a6048c1c142d388fa475a091c40d170a00dc4fd84e9124e19dc5f890e9154e048c27d84f9172201b437c86fd1dda1ddc1e88427173e19dc1698b2717671d942524b9f884e0b6c16b812908d212925c8c4e90cee43a45538123027a13e427d82d3164e1d949408f23069e0f249a74123806e2eb409e812300da05ac37e8bcf0eee11dc7b883d0954f13a48748677006e11f4995842707a21df4381928f1dbe475c5c84927977e27ec2748b85173e43a45538bb3251e40644fd84e921d20b5c5c881510a5e0d3494291df0126249a553c9fb09d200dc5c28b9f21d24d9437e877707a2109c5534b9fa6762fa24fdd34913f62ee45cf933720324d745d64bb993f64d9437f8f291766052c5f64b9f806e2ee403686fd0e322f1c5a4932724b62e7a5f6d28f20322e440a88717179e11ac269849d0c964d824fec0bd02a227f25d9d28f178d2a9e09c814b18622f1c05e89fd80860bcc07a49fb97660b5c16a823b26c2309c0a589fb06ce0de455349fb85ae0b544fd836113f92ece9a48b85078601945f48bb326c647e40a581510e2e1be437f8bed1e5211ac269849d0c9615ac2b485ad0a3a44b45fb5369890e42da5dfcbbf266e309a9b3c3f709514d9694791f9178d477e29791dea6c72e5480c8be897672ecc99b8be8a6c314bc2b4535f87ee15a29aecb8d24b7010c179925a970b2e141c1526d803200940ed412385b60b5c01b813d24da048a9adc0bd026d17562e385d50a0530c60a58147173d2e16297827d046200745c282db05ae00dc09e806d0df23bb4091911d02ca027c2088c309773052c09e8bb8a6b314bc11a928121a541562019054a67b17fc281533b829643f25c2c27d250a2efa1c1c38317094cc617981dc9e3700f478d4f4b880a3d2a7cfc13b1f3d445609f9114a0df00ec837503980d240e2943c405250d1fce23a87f2a4530504914480b8b46202a993c02d26613ece0178fb2830f0c8c0c35299827e4a6238ac02d0e2942ae1e190aa81730b6c05c471385b21c4a0d5c2d903551c4616c8710883f0f1c20f50538076414a3f6c2d50fd908962d88224a5e3094c99352ed86464bc21c5c38b25d948062009200a5bb0e3c96e527d849649f28e5c3232395441e23f9106a023050c808504da09a0f3a7e1c4111f854a062979280a1cf14dc8734609866a182260cc3f10acd0e0e99d80370a5e094c1c18c270cee159c5f88c190786014499e85ad18794d462db8566a69f0b4c5d68b27251943a601b90e88707094c297934f0cee159c1c19351177d4d5e4ca897d0d66265a1c1c159069a4a1415f8382a6a30b6c16b813d26a14d560818188a6a7102478e535182ce44fc7cb8122a69f4cec613534d87660ab29a5c39905214d2629793478cee15a299ac5a30afd43a6874823b0e021cec99a53458cee4d0e2978566897711ac25d534182ca04da99ec06705b60b6499e533f8906475a2bbc08b0aee12f28efc34d23be04ba99dc3c300ce2d64023933aa3ef13448fb533d8dca1c2478a508b828a422a99dc14b2335478e08e91e2a673181c27e5337828a47647cb908b85b60b5c845519b85b60b6401b919b227d3be677c8592a03300dc16d82d523ba10c480c529380864a4a876c03721da477299ac2d905aa00d40e65019829a406437e5275a41249d489f533387861ffa998c2db05aa4cbe08980d49f670b6416a8fb2a26f08f489b532d88ee1292995c47d02b212aa8adc14922b54ca6122834b04f608ba993c52f069608ca992c4d308d64812991cf9120bd4c868228060a63f0384013531d808e442298dc46b09394c6637588070cad47fe1fc8ff187923fc2115c15708fa103405191ff00fe005400c822b0269453e09d914ea62f044c885c13b22154c567d686ec8397016c00381caa627082c4a15311878a11ac1fe873ca61f142493c530d88d6127a985c52f04613c6e78d83cea613091c8e15307880a021a8bcd1790ef94c162048418a60711ac896476b847601ca33fc40f0a25166e1c7863306921dac33f45958b360fc42ca4187a5e2061c8ab5301817a04ba8e6c27f23994bfe3178656a5fb17ac31785410ca94bee2f982eaa4cb12cc93252f983da15c47c54f4d887a12923b3c7671e994bde0f4820ea5eb17bc17452f38bde0baa978c5e905d14bbe1d38694a5db1a84975c6290d0141e683c8ff8810b04fc04252a1880e4a82974c65f25194b9e1d391c4a5cb12ac971c4e925c3109c1e852df8cde12a296ec6330d0144960158047224a))) (q (q (ReplayFast.packedGroup 6 0xd34942822f07ee4a6a05dc277014a0b4401b80bb00de1bf437886e709d215ec05280451e1115ee7e08205271509de01b80bb00de1bf437886f91dde1fa4149857b154e011c9fb90af02222e945d08dc504ee3c9a553cd53232a35ca13bc047080e05bc13b8f0a8af702ec168803700de1bf4378921f084e1b9c2748b8485a300dc05d806f0dfa1bc490f84270fd215ec6b480a504fa3b9c726801b002600740228eff00ba42bc102810f1b4203cc122822f06aa0b422bdc7e917aa2f64149803707223c9c72643bb85ba4f0213cc27f1f9902ee05d83ba818300dc9f982f3252613a401083cf24221df408786f721fd02ee11c853b006e0304052827d1dce011485780bb00da43f437e84e90de244b205dc27d027a02ec9b18d90817709f40d7822f05be417429b80ba8183473411c8293006e030403690fd0dfa13a43788719154e09e4892857b040a4fb213cd25b1aa503060d791cd047204e409e814b028e2ec45d68d911b9a2e8c6ec8ba726c60d3423e8b8f265209e409a821901812eb60238037175a081402f86ef0eea4fac1e74bb19ac235dc1698d52971f101c11c8bad028e04f409c87e9052600dc6f48b8f171a0e445d84de9806e4d8c1a6847d04d604d47dd90c1219a1c1a5d8c4070a3e1fa403283c3171e2e34a0e4bad835e4a4a1ddc2390fd22eb420680a5006e0f0c13e8ee7013a0074022805500a60594825822f046242bc16f83a10a3a2f6c7268e611b420c64a0c83ff05de0eec6f682d1027a47ac19f87ff1ca6109c9214bad84721fa414980371ad2011c8578da1175a3984205827f0a6a412ca0c8233004a37b41a38fd5027a059c234926a975b1fa428f8bad0af7147c02387e9006e01941e1919b00da43f42a1857a975b101c03283c3027a052c5d68bc7179637a48f28fa323ad2eb6203803705a62eb45d8839100ca0f0c5d68bb1283b47943ba875f08d249d22bdc7010fc60e44203857a970b095c5c24aa782262a9a9eac20527e53f6613f8fd88363010c17993f3252600840d88f3d01e92a9e03093d5154d02ee0d7804326d60bcc9ba84e91e7a13f410b821921fa171495e81390175506e91a8e62a833475c1fb9284a717090c13e905d200a4e2a866c7752199505e081811ea82b19ec81686a70d5a261a96cc41325b1504e16f82e1046d504613e8ee7003a503e1228230a81b13cc7314f91a0be3e44829518fa31e153aa05c4050e794e4e328939287d70fac24fcf29093d50261359362a80f175c33c54058bfe19e2a01c36104692d7e5af8b5b063104a60578128a803147c2d08548a33f011c8cf53ff881610629fec021002e03d28f2c6ef0e0e47929fdd273079d3c9e01b8f26a7f311dc94153938b424e4a9b7c5a126dd3c9e2008f26a7ef3f2482290fea7eb0e447e453f384ae4cc29f8c6130c2a1b729f7c24119454fb69ba8dd88723101c02386f90dfa3bbc37880871e160e4402e518f806e463a9f5c4e924b51d669b48136891f123c39e439181f60e4413bc2770eb14fa637d877524e94f9e1f68418a7cb12947bdc43b1ef54f8e0a5902aa7c304f40b59366a0571944815457b8c1a183c2bd53df88fa0564254534f85e64d3a812c2371ff64092927c4e9249d4f760a093bb21394c86105932125894f6e288838b0af94c6e269931a817702ec07a53d983e63eba9ebc15f09594f5610293d385ca077291ac15f246907961c381e4a73f02ec9cf53d1887a12b2401c2d910054f3e0a686511f69032e065805c9fcf010c7f353cd87fa2e429e5c3b3034d069626a83b303494d362d3934ca79311f409b53c783220ab29e2c5ff0a093cbe7979276a7873f4464e53c186620c629dfc4e926d541be238906ea77b12b4213916ea777100c5c853b9a76e47b483d53b788e210c40a1849aa76b3f9464553b38c32185426453b18c96109c25650d181fa038a292c52521a11b1e3638f48a607147c98153af8c9612b2807c16b201e453a8b4c3c30efe45a439e50238a3a408a094c34702514eb628f83ff0e7945ee28f83ff0ebd3c6e0188f2509e608f4105877d1e361bdc8bd4f03885e10a478153ab8f42112a8a9c0310226427c218814922a541d684f871b8e3641d29d4c20526e94e9e1ce8694a73b10dc9ce53a5887a43d2957c16100fd199e32d8667255d4e8e7ea801f0135128684f8431029212843bc53a182d611d425e539f817a06129cec0bf220d4e6e0ad92a8a73345ec0e4524f884e493a83ec45120f94e5e33384a4a72b0594093478788361e1c92c53938a3e15329c8d09f19a54e3e0f0802101e94e3607a802103c5032e06586e0a167136c859850ea7170fc404d538985e6493a9c3c4130c2a185c2cec28d0b394e1628f85a3270104ae01080ab02554e0e1ba81e0a11b01a48465381807a13cc11e904ca6ff0b7417081e0a6fb0b7417085cd0bba13f40f0537b861a06129bcc15102694dd60d79374a6ef009c05d9030a6eb092c949537382be129a9b8c24b1fa14dbe28f904ca6db00840ed536b8496496a87ac2f3248542963448784a0eb04fc0188113015e429281bc41102f240dc09b4fcf827641d2095cfcf02551c9e0b0825121e9072e089914f0e4e1c8c39d86f1039503060608318a6cf0ecc26a81a2a6c706bc9b1536588ee05842535363869a092c117509180d211d4848914e9fcb09441a68155242a) (ReplayFast.packedGroup 6 0x45c32ac0a51e39045e71d811719450e0e72986772659045e32a8e5928f251dc68d80af1b4251f437f8f291fba1bf43bb86f10df21dfc05980b7000a2f545ec8bd700ba045c7e082091fe6394c7218e4d08e20f341e78383085e398c26b83b3093a068c326816905f61cbc3d091210b850e0e33685b51c860f3c27483828cab51dc68d94790a7605ac23a947f229e27ec88e8da1000651f437e86ff0eee3f7479493671cc6454472984d3093612740d1862f0bda0eb432a916b100d45467219151246951fea3b8d1b28f21c9437f947da27e390a32fc65f095151dea3b816102b651ee7298da11c86454c6515479827204f468d9477814643baa3ac1551fbd13960fd84e50a2d50ce0b3916ca6ef06bc9bb51d9828a01941e191d90ffe50cc87e54738da63df2a38c2e92366084a176c32101a20bb2a37c4170acd28de51b8a330d4a2892a36d46d28de2bd43558b1aa8df1aa43608b02a8db1af435d86a315f1041602182f303c5040e0818105013151ae34d897aa8d350544c544e78a56139aa33c09b074a0262319c6331a6e051c6e646338292052c67e43498c660d22a32c14500d9518e0238167222a000c8cf53cb89ae4f2aa30c0a3260f103420c4951808e4c1a4a2c951128e0a7c4a2545f84d60914117545d8cf20dfaa2dc72102493fd62078ff4a8b30b8416e804303c1515e018803b16653cc61058f30a8ab14a48e05453a88a30e2a28d4491871513e0898912a89b0b8416f90ce8ea71d4c40c544b847247baa24c25323df0b8416f91eea88f024c11b495d886225724cec24d031f0c2418382e105be08bc11a85350521062e0c78193031628520c7c9cb031e26728f8c2e105be47c29e4cef1227d460e16f82e3279109e617082df04f10e160af8384924f0c1c18582df05c604bc8c18926a88b0b8416f824923dd3f361358fcca88719bc99643858cee0e12a20c15101e950fe184830705fa0c2c5af543982ae50e283fc15d20fd40de2419036a87b0564a1c543b815e4452a1cc47d124d50de0b0867704d20e129bcc13d26f11bce3798060a86b1cac0d053799dda4eec007911c86a302f41a89378a25b091489654338df217c421485250e7950c60af84aa9fe710447f953a58062012c02e810f27493fce23b8fc508ee10f49ce932d0ce23fca8dac3f108a246d28ffd1ff0df9464624181792321441e0629106977319ac5dc91a90ac550be13e8245069a08ba9fac16b229e11d49fa542d8df6468a897c411225d3fde0b58ff6a85711145cf5429817a4de2a13c471027e40aaa00c65128015096122928484bb09740aa91c2841f0cb4107512d88fa056489654238f4a4c6aa10d0d9268d507e39487b8a83b223c0e2889695532aa453381c515815066a0c8cf700723452a0cc0350066366a9fcc3c52121431e20890c6a7ef173c281533d87960fd42b3933d0ac94fd639087b309794fce2019090a7db0fa425e51ff8eee0f4270fc14b1c3d197e32f86710ab247fa9f5c67d13154f4609e81471b252fa60af8be8924b058c4924f519ea20dfa9e0c10303094e361b0836701d94e2e33b93dea58319bc9ef46638cc64b02978c147027a362a796c2f31e594b0e0a5813d19213cb60218f2ca53b19dc9e8529b808e43ea935d183026947ae1ba80f2a3cb03e437c877324e9085e10c821706313db60b38f6d24fd3cb61e783cd09d2109c9c64bb1887a48d2060d1eb1e5a47940608bb0a1ff43fc2b24bb19762496e85590af19a52ec66e6814b176147ae79680c11aa642ac6bb4f2da3ca16dc79651e5818202ec6bf80bb19c602ec6eb90af808e42ba31dc63b03fa0c62896c34d253906f61a6813682df06f40b7445388a6109287fc52f23d503e620493f8818303e42db80c0a1af097c2b5867321ad1b8e2db817c818300dc060806f0dfa1ddc89641e787ee12aa07cc0c1017600dc14980f9037230dc61d8d7f19c64fd48e68eda82df079c26f874081f3030406480bb006e0f0c0328c37187635fc72f8ce327ee3f2402386f90dfa487c77786f10eee485c1e7832b040e06f4370841d01f205bc2008eb682df44ec0b786e2a03b06cc11b4bb18b6e43fa3f0c405233d03063f085b7176243fc11c8037027204f40a591e5225a1df437b80c1192a407466951e58472479470e852f02fa47ae1a685670ce64d628f2c67702fa2f3c80c852b2202140a5d8c7e10b6e43fc0648bb08fc302ec01b8ce31afe47941029217224a1bbc09c813d02961dd47158ec9079a11f43f051e58176479489290fd038613a49f98e5ea3cb02ec09e814b1c560b4c7644e1f827a387a896c3cf09d205f286fc1b70206437a87fd2db02f943360b3927ea18309ec9784bb1827a052c5d8504b831e06648cf4fa38cb21782060c0370182081490b4f71828a3252796c52f179d3c9e29780f106c208d4010801701dd3c2633b8f709bd305c48b64bad82a23cfa5d3c41102f20262553c5351e5915ee1698dec817715ec05d853b154e0294206827d048606bc7a2809d1dce08bc29b801300aa014c1d08ba724464e2a5d3c21916bd2e3e0ac92c2970b109c9964aa78af602ec01b8aa718d64d8c64a910519952a9e13580bb18d62a9c05d803700da1be47778ef3199515ee05d803727de15ec792877d0e0601cc553c13d0296051c64a8cd305a632022bdc0bb19450b46122941884ef)) (q (ReplayFast.packedGroup 6 0x15ee9598f0a87bf0aec7db4117822e390a1c1c149221d045e08b8d1b0af636843fa8bdb1ca60e0c72c83df02d61c943858ca30fb235a2651c1171a36028c26c4725827e0e0c72c816b09a611ac08b8d1b007e1c947ee8f2924fe068424d80ab021e109c0ad80ee97b7045c9568d1a8af700ec1c18e5907be456c729857b1bda328c0898bdb1ad205c48cf4bdb822e08ac68d457b870639648a787230de2328c87d804b1c99045e08b8d69070639642bd86f91dde4c74651457b9c8615ec8fc8e5297af1be477791088af72f5c2bd4bd982e2254489a870697ab135433e893b247e262a2bdc1171ad2390c6518e4d008e045c6b483831cb244148848ded0e0e054e23e93e8822f390c08b814b1ca6051c09e857b1b41045e1e18ca3005601941c18e5907be44fc37c86fd0dfe1ddc79481171ca611ac39e83831cb211ac5ea8bd902a6126c24e85ed085218ac1e741538706134c72c411799462f6c6d0843d227e1bfc7ee86f91dda00ac1c18e5902a637b4730911d1c76045c05d8e5e9cc30e0c72c81531bda4f84a0d415388fa054c2534bdb9946465472647c1977e052c8a287af000210e638191a086a3121c1a84277827209da1fdc5372125032e01680ca87070fec1c18e3b241a020c21c8d1b070638ec0608e4288730fec1c180a71c750e0e1c18e5308ee10e468d83fb07be10240518ca31ad2011c72691f30dda43ec8b28da08cbf4a84384867b0f06493426243838872346c1c18e5f07f60f7c20480a3194635a403380470cbe3f6c3e08ded227604fc88a84710e12003c81587830ebe398c28e851f1cc216c43448593261e393232fc7070e5a197a3ffc27505591f0621c8fe51a35197e21c8d1b07f60f7c0518ca31ad244ec7e59067008e37b40b28e611e16120c8d2826b1b4214d408981490f824f2c731443999460e0c72f823f1f921be437e86f10eee390c3bf802b0706397c03284af07be2f545ec8bdb079e17c42758e4d009646548ed805d01fa1e6c8b485231e050e0e72183fb0ffe197c6f684390dfa1ddc1c18e610a5216b47d18d690146346c1e784e90aca158c11c864b0cee19b47298e6309ae43a27d1cca30cbe37b421c86f91dde0f7c89d438387f610e437c8eef0cbe37b465186fd0eee0f7c5ea8bd917b6109c89d8d690146346c81f838297b70f343ffc0311945197e726933f1b42197c68d9195194510e621c87ff1a362f5e01b8e428fff10e401487ff0102328c016815b1b411ffe3ff8e5304724b2c5eb47ff88721ffc721803717af095468d47ff8872390c01b803b1a3646ac6d047ef807e43c221cc4391a36197c38dc03f04aa056c040465fa8f60fec65180a31ad210245ed8bd708ee197c6d0871b1bda055c899465fa356057432f471b8e2a109c9b2443980da04e421c91a11ca510e62048bdb17ae44ca1fdc71b1a36390c1fd8e6107be2f545ec843908d211dc2418e5323b237b221cce4307861c6c68d8fa31bda410421384391ca605143ff4439a082109c20490151c860f0c3f7871b1a362f6c5eb8441087217843ff853902724ada820cfa31bda1c6c68d8e430fde0f7c820851d1e724dcc7294f39806e0f0c03284711e7141067d18ded08121c6c68d8e430fde0fec73083df17aa2f641fc813d103e057c729903f88e247627d1d1d70fdd3ce639e86f928c91fbe6d08ca31c9a1c6c8ca8d1a87231be4777906707211e7e297853709fd1c6e26c8da10fde3bac6f692b102c2394c721879f0e36328a775c1550ee11fbe3f787f59fca37b23f7cd690fde394c3f8c16125611fbe26c8da102ce1fbc775907a8fdf0f7c3ecc087008e328a3cfce531b42427c72146678b46461a1fdc3fb1c7616cc98244cb82f2132a1fdce4307f6394c3338d690a6a11dc5ed8bd723820f241e58e4d23ca198c9ae8d1a8ccf0fec72984771c86103c3ec84191cc616b472f86671a3640fc262845926c9199e11f93e90e8e4d3413593a289b3056c79c43fb881e1f6473183b309ae10642d68e5f0ca20fec1f2c23f25961c0437f84cd1e5241ac1f493e287bf0f7c6b484011c990f7e1ef8e5f1c9a0ff41ff8e591cc20f942cf85b10b66398c71d84d90146346c65187ef047e192c3288e53265a109c90f8e4289b339341ff8e6107ca16cc71d85b11cc60ecc2cf83fd1cb20f7c72f84d91ca611dc3f8816502f237b465187f51b423ccc68d87ef0c963d3226cce4d07ca0f7c65183ff1cc216c473184d71cbe19442d98e3b0766167c3f783fb9a3625cc4c4837106e601fa1f2ce4d07fa39641f291211a350f961f28e5307fe39841fe8e5907be397c1fd83e3083202946518e3b234608fc38084cd20d6429473143e587fe39841fe8e5907be397c1fd83e317b62f5c23b84190146029468d8ca31c7600ac11f91951b423d349ce864b0cce3ee42d38e6287bf0fec5ed8bd71c9a0ff41ff91511cb2398468d85ad22d602946518e3b07be394c23b945520824cf4721856104720f921efc02b00960ffc73085ad0a520ff472c853b07c20f7c5ed8bd70296468c37c86fd0dfe1dfc3788f29232a017477f8e431b42043c08882090ffe43f49ce8427085e10a427490b30ac60f6c88c864b088a1e7c24e84670f6e135c2fb84f51cc613647d1516b8b5a10628a8c3fd07fe396473085ad2243028c9824ff384d215a2315c4dd0a7e18ac84c4117881a) (ReplayFast.packedGroup 6 0x47c073807905e603840748a8308ca07d41aa836d100218640fec60706d20d540fe83bb07321e7a30cc6190c2a2fac5b78bcd04761ff2541c36b06da0cd425680e9023d29fe1e5850294df00dc7ce83d0945f0f242548442945b28845139231144928865108a390d6a28ca510c6bb25611e7e3cf8232943f1a6c4ab4a1d8ace14120f3c1e725a527fe1cc82bd077d27de1cc82bf077d187e196861e93e31c6c2824981943e12445174963873a1b2c1df495f944228942488a34900f36344038d09027633ea495c6411e31186e6838d2b028633da0fac1f501d2186a407c13f1f6d203609f81491b11201e0a4813f19e1186e19a811e8c132c642498b0c8bcf0b2410f44b38476045a1dcc033145907d6232836b06da0ee440081f513fe0ee422e84b3066a047c070836906d601e41db860912560d541b681fd24160eec3fe8c2d04822dba259c335023e0bcc0708369076e18241aa8bcd09650ee60fa89ff07720da419a811f01c20d541db8609185612ca1dcc2c9076e0ef41b4836b01020db41b5898106d227dc4f881c3066a047c17980e106aa0eac08783b9096707f41dd43b997c62cec9068b6a83eb0da41b5835506da0cd40fa861b13fe047c17983b913ee179c10d89f1052a0a8c25983bf0732105c56e8a0d092a2ba2259d20b06da12ca2f3c0e103f90ee630d8335023e0bcc06489ff03ea1174304892b06d20dac1aa836d07720c341df88070d9a020468c85e7043e45ac5358a6f0a823b22403c335061a1cde1df84b3882e1b521dcc36906d60db41d582e52416201c1cd83b90966020468c44b3899212cc7618ec719a239442d3820b0e6d201e90583ab05ca0eec1df8b4f185a2f3436a823d0416167c39bc7370561186e1b6835506d211741b588010c36482c3fe81f50c1224ac19a89ff00f2287468c47fd92be259c4ac896115a64bfc4b4880709622c2a30dc36d06d620040fa860912560da41aa8335061a27fc1df80790d3229fc68c896312ce259497f85eb101a1ff430d45e795962adc5588ac915822af431785e724b21ac432b8797101d07d64ff836d0c120da41b58355066a29fc08b811f01c239dc4fb8981038607d44f84a7f866a2876179811e93ff0cd4073811e9303260450e41fda54a06cc0fe822e83eb086c0fa92a493ef27fc4fb8ab9158927de24b8495156927c64fb8a7f092a12444f849f795062a3424989f695a71ac434f8ad29a33347c69c823d1a3142dea148351216d4a960d992a5046929fe53f89f29573124c55c52ff92ce25644b285e525fd4c7e1f98026818f11f423c80c6a61f051c6dd460986d60db4256860906d60db41aa84a907ee39627b1cf63261e052c686530f827e3d8a495c36d06d24d82140c31505012006400892aa5fb1ac449850eb87ea15a2516c14d23ba43ac06e4a1d945a28742488a22a5ab12d41ca92ea946315cc2b88a30a56f21a40134b11926624d434d89309617205496e4b078d621a7c51d49819302124c24a8b0a93032c1c24b8b10900304e4400898094ff29fc24b8a8ca5670e6c0c24a3d8d4a28f2514ca2714521a6c51552b18d6228d2918c6af246149fe1f984a6a4d74894696523f8c26185436a4a37946e48c435a869d145548c651c86bb1451483626b901aa41718541ce83ba940b1a6c5474a01a4d604ba4bfc497092a235a400c497092a25fa107c20f0bca200430d492b930224b4248892a930324cc4c08493131127fe5008a05092227fa8ffc0e7263d3e1694186ec8f5f059c7c29434887310e43d751f38e1e4c723f0c1710fc1436e01b90db2211479623b91e4a1bb00c486e8fc881ef014420080f6a3db02942068f1ca037468c0a5901aa3bf05c473051db8c7e1a3a784c15f1e11476623b866b24ce12a42138139266544d62799134a34b07cc1484f2188263c823a4c46920551d1e33584ac8e6f00bc3a387490e6e1bc49cc51878a5e08ca8b5c1171cee082c6695169807e3c1a8aec5b9260945560e28116a2a30c3417f821aa297053c7ef4ffd8eea3ff28a2c13d1f0a1be492a4f6b82d604f47b59254a26b09045ed4ee3a01647b49db4abf88624c923f3c43b26591f261478ee28edf1f243f343b58d6e0ed43b792fc95773b74a068ea094970b741998318948f1aac58e44b98bd23dfc8ab44b389662aec52484b9158d12ce2598a470962292a259c4b3096a2afa899c20b022d4486279811699471a9c6515119881645aa887c3c5279943a612991de9017101c4055093867a51ca2fac0bd22950bb62fa82ec86930e3c1a44089880202220dfc039037d06ee01c81baa0c713c4831508787ee455283dc63f07f1410637c913ea07f02bc0a190e08e73082c01592c50e721bf400392d4a013120c0bc90088d130144344840f01ef16642c9826b0a1203da81cc40500ce3bbc39e8009221140ae1e293ac86a70514203816720721be48d08001000644520bdc17b06a64cda810c72120f53ede0b389e49f4700bc105805e8ebb147c3ae8efc9e07164c77c90349cc7147c9054e61880e457272fc0a51dcd396612590209ca74a0c37c4e4d86de0d6411a4e43a706077a71dc58d1bdb0e9c3484da1a46234526b4c5ff1eca141268fc23b047e39523fac7f51d39346e1cf823499471a6c3528af697b700dc8ff80728feb090411f8e368fb300dc84383d08e4b3a7468f823d1a29)))) (q (q (q (ReplayFast.packedGroup 6 0x164c0ff859899a3450c7c9451789ca145c1e58026988b4b3425e4c2f9a1a4d3c67e4c2da0ce09d420391408e0b1c1490b4c2b83a23d1260cc2530acd2f3601b927683cf19dc0f34bc984ca5082540c47b0c7212aa0f3d2d31502079a5d7c021002e4e325c9cb13162a1acc5794b7f9dde147c39e80091e292dbe28c8ee104023b9a5b5d17723d210d43314b3b8a5e094c9694b27a02a198a58ec6770cde16ea58dd2771de23c520a0c14d0282387239cc23b0e712c3658d8b1d0d662be22d7c5af238d2c2e18182ff03110bae06982ea961319dc0f340efa3d603ba574c15b1fbd2b4e1fa8025072e0e6411b4acd9592159a565c35f04691996564826521d512e619184b88cb319643328ff0959319843398ff0958b06cc142930a9583082c017899c957b0c3417f822295733d1415c9374956f0d8c9b04ab59fb61d7c8dd849c9563055c9844aaf8a3e4fca3e8c23f1dfa1f443ed8eef0e063c540009276930308f410589808fdf053c3f74aad88120fe2554c7bf248d28c60f98a3104452a0ea2d87068e3f404438f9052947714e41a78e58944f102423f83f894370d3411a81b7216d28665138a1914361a9450a4a27950628ec3568a2695071a9c35f8a2a95030fdc880912894e317ac3154a6f83f20a42536d281069e06bc7a3936b25260bcc274928d03e643f405f8f3b0272484251bd467030928c617f8290944316b42cc49f184aa4c2a4cec047242e1c1478a49818b464ad24afc5290b5e2f3a4aec2411f912506788906c925f3d6411b481180ce502a404c923125e0a9c494480180864dda3fec6c323891e7e19e8f7c8e6f0e7481a46e985e6010c9c745dd81e6010c28142f78bfa0cdc17b42ed8be20bb427b87b70ea9046607e81188b8317b417587570dd21e5c40884330b82195a2cac16121dd13fe1718c06876f029c98242e385c6514c5f942e381d22fcc27f80a704b20edc8b4945705c64ffc61f42e381d2306c1e78773060e0c2c16f82e30a3e4c146198419221e0fbc2068bc1031204da27fcbf301762dc2166c51f080e1e3a123c2df05c6120c931422f9de22542110c67d27e9063e18482fd04464df2074c22117e603a411c91ef031e03a461c823d022d063e0dc80e9045e30e411f8b7101d2088411c85dd0b9a0c2417e85df0446125c0fa84ff031e028c03f84d902c22f0c1db844317262f242188a80845f512c074422181d216dc110822f16e2090461c422f8b6e03a411c822f059a125c08b422f8b7216dc2ec85cd048e19e407482390b6e16e417e85cd1efa0c1c2ec85b30d220b8418582df287a08bc15d82bf04fa125c5bf818117c22ebc0b394151281125e2ee85cd05ba13f40ee424781d208e417082df05ba0dfc15f822e8443029c2dc85b701d208e42ec85cd05c20b7c16e822f20a20afca2e40e9a8a2125c074824305fa0c241858307092e03a41108b5f16e200ac2dc8c410b2a0edc9b78c068443091c24b40e98a7617742e684fd05fa173424b85b91efa1cdc206830905ba2c9c110879f01d231023cfcac914da455455640e9892e1cdc18482fd081a0b745938221060e176407485b90d221e7c5668aaf22aa29c23cfc4970e6e0c2417e840d05ba2c9c11086a505ba2aa408b43b7876e045a3a4c8091f911cde184849705fa0c1c39b859505c20c2c16f8b8716be2dc420380471f921be4777945f1e151cde60384970b6e1cdc2ca859f007a30e428f84f320991cde24b8259022d18661358236891b1234815459581d230fa24bd449187216545b880e9092e30fc28f8bf300ca167c6148c1b180e00dc90f92771f72109c37c864b0e92129224bc0e9092e105c96586f9187e147c03282df183640ac9888471186640dc5e0460982d6173e33e84d514c1165624b8bf30146167c18482fd05c20b7c7f1821b04a2136411a807f0a3a05842e7859526262d822e7c5cd0bbe110c5c98bc312ba2f222cad38126262d021f1c02b07c601ba24bc49717e515ee7e48ee91df9125e074859f06120c1c17e830b187e2e1c5af8275080e419c023857b0e0e07d437d8fc9133a2dc224ac275080e15ea1f1d0451dfd09e6274945883fb125432b40e983fa47c461c827901d2306a1dbc4f3180d03a617e8309044607f42ee85cd17e62d6c27e8c0701d20cd6834811683fb16c42d6944d0b3e07f461c8b87287e0b8416f804716e23f1c38086f9099a3bbc19a83e31f9a3eea19aceed1dde15343258c4120d630a4a1e8bc1248e30cc23b84a902be3e7c5d141fd8b662fca0fad133287d03a6020937e81cf1c0453784cd084e4ebc2a740e189860ea408586930bae115a03cc33506da07d42328079023e039c07082f301d207f418886150e6d03a619a8079023e03a4541836b06da0eac08783bd059e0af424b83b70c12185c30a8c2f16d216540a5901b188a257c4c0856f146228421dbc49700f20b3c1db8335023e0bcc07080e7150611940fa836b06aa0db40fe8615146e052c09e8bbb014a280224bc079059e0ef419a811f05e603a4541846503ea181c1b5836d0c12173c30a89f116de2de426b84970ff9182619a879e892f1864304849716111ff6510895f2462289a30cc619163a1a8c58a46198d361abc58b407983ea0da41b68335023e0bcc30c80788f3f047c07380e105e607f40fa46198a020eee2db8c191e3901e61b4836b066a) (ReplayFast.packedGroup 6 0x6840128ce71f3e46540828dda856f0ce415b41a189e2351c1638841099e1ba411c8ea1246e1bfc79483cb16d22d9c67081a1177e33640ac8b6a8343210426786e9058e33845b38b69150a059411c8ea1246e1bfc7ee80190046109c6128cd9029610c42698c8718420682612c3cb0792198c99542c7858e08e475092370dfa1bc401b801900464654930921f021e109c0778dda899f133c7174c21821e03ba267c2391d4248dc37e8777099e109c90444cf827a3a842678c21184a0fcc25383f306f61292612c2c71ba2465466c4c2189e2122c0b188650862376a267cea1006e08e491b86fd0de20b1c00c802301de043c93083f307960f242678b6919b22d9c3319430899f3a8411c92370dfe3f7442082c7006e1bf4378810f24c2133c1f683f3027a134c6708fc50df23bb41fa8025003e046c08e8c21013e0594801881a98432d9c81844cf827a043c1f9801f07da06847b58165013e33842678b670236047481846e982f22a12163cc25184208e475092370df23bb41f983cb0792487c21382c71d5e198c99584ab265a38640af8eb5229e3722163c2c71d023a8401b8239246e1bf43bb83cf09d2487c21386f1004a0064011909f1b9203bc0878ccf00c24c841028e4f1c861ba2420cca91d750b1e16388409953360c11c8ea1246e1be47778037220a45b40b28e2f150b0fcc5424be180a2436a5d5c417106121062788d351d1a030405282b510810b1e2cf82c7014a4f9a163ce8d09e2030469a42b5803e0fb415a82c701352ea62788d468e2b0d9c11a44f189e20fd400c90a704d243c438a836728dd1c5627882691f3913c67838be10e2a3b7427883f51fbe098c7f188911cb20d9c4688545082e233238acfdf04c60dac9368339157a0efa278cea117c213c41318ae9258e3f8465444f197c206e47508fdf04c651d457492c702723f842788ccf193633646388c870c5702bc2008051222913c61e084f11b9235d47578e1908621c52278c04b1b0a355c5d48bab1b2e374403384012866059c2389463222a1c1c7cd819d016e3f6c3af84f10c5612726c2d1531c4644f46bc4be19e0e3a04750801904a248ec03e80810146056c5f08ca999d63b446c2914d1bbd2f86750801917c2333c6548f2504a23f943b9807d19363bbc051943318e12f8600c8e5727362f8272bcf1b1d412f8e3838ffd0e112f8675083cb17c22f8c6548da722a6395c0b08b6a9f3f3a046738ebb066a3b72783c0191e0d3e761fa8c0880f7006403e836f00f53d1600c92a89e5f0fd412f8acc985f08e42748f1697674484826471f8bfe13f22abc3031f41050e1c884e90aae34346968117007a34b482987791e524edc83781430a0e10c4057819301ad155e2748d2d20a61de479485570e3e4d2469f471f99de34b482987731dde094c38f455789d234b45d98d3f090610440bc85570a5e0d341fc8c09804a08d25d9d0530ef23ca49a445578aae0fe4542c02302620d8c09b471f890614bc1a69285046a09ac6988021268248821c8cd2d09d20e4467e8a851a6e4a04297927d068e1c7c6864a8589f249145b984fb16e21d9451d93e4944314a42058a208c2f096c9a845dd894a03ac254439198b234c40258d2d006213a41c88561079e1df437b81af21924a4a1c8c39109f213ec91993428aab09942b343918b6a351c1c885b70aaa349a1c8cb7316e2135426b8d3f072234da2aacd2d18b200c427483cf0ef23ca45b98b710aaa109c21e84371a6e4a341a88d0d1ec646722aacc590b6a351c2d68d450ee63bbc8338cef081a1de47ee8eed0766156c2a88b7316e213e427d8bb30aaa043c4fe8f63034d15560648b7316e213e427d82f3269e30bc2ee8f63004602ac05f83f9223a4a342408d3e89a34b3c8e944999a4e419c6a24391887a4e74974932c828319b433b8043008200a4325814116e234dc5b98cfd1a5a351c21884991e5e34fa0a0c1410cee010c00c80290aaa15842ad864b09d2334c65f8c8119ce0f3c0a684310ef212647948cdb081243520a0c677003200a42aa864b09d2050426890fd1d420e4420683f908d23d121c8cc071812301401481b90c9635bc03686ff07223ca474f8fe90c2e3a5a268d0fd1d21050633b80430aaa13446e6927d028113460a68a84893311ac26884989e5f00642aa8f2e9f0f05047c38db89f2707fc7ad85929e5f289c204863925192a160a2927d1b21185e79785550ab6185c20785928cff2a542588a848c2f185c00c84f90aaa19fc1fc863908fe4a327c1c48125193dfe6b680c11add3cbe2b091ef1e5d3d1626b90849e5f18dc30a80190aaa15842ff928d144e19b47ac93589e3b30a45d18b712156301a78cc413051a34aa24ac5a3047e125413a80011e5d3c465eb8ede83fb179431481fc90d303444344efd8756167c15389449d8f17e427e46c58d8a3d22265c4830822132a1ccc39b0732027215bc399056d0a562f781c105d246cc14a4ec38da21e7a3b7d0cb09790ade15b83be8ecf1d9c3fc45a98ae24be43b785a8852b0a5497b4e518bf2424a6c6c0fd0eb533de67b8868889f17ec3cf42fb8c220bec3d0844e9a7341ec8e44d2ba22e027a434c32125e5033e06980cf1099217642e8861038a21a2684cf83028e342268fc0a3100d34662f981c528e1342609d8d0699ef1d9c3a74cf18bd203347bf91ca83ff)) (q (ReplayFast.packedGroup 6 0xfd4012815f02b205841b18acb1b3650646f28d15231644143808d650e960ad471b86190559133e43182bf020a233426788d1057e041446686b5118d133e1fa83cb004a0f2446386a90d76234c46785f71e9e2b32176c863004a0bb400c8e43057e2324160821507e63a741ba88af03c617cc1bd84cf119e174e31285fb09490dd61bc837511a2151c44844cf919206e41e58025003222bc0f092ed1eae1d5446587b719510bb60dc8863057e08541e582ed06f60dd40e888d1115e21f42f7831f05d21d443fd84fd0bf2187c46742ed90c60afc1fa82ed099e0d7c72c44cf91a204141fa80250032076c96788cf099e1a6c46985d318550bb61fa83671cb10b0643182ed07ea0afc160864311a12b2e2a381c511220dd445743df86ea2b2a176c2ed058308540828e9d0ca23a4210ec3f505820d0410e83df20390bb61fa82ed10c6190e1bd80250e290bb617682f88a0b181c28245d387ea009471d864304690be6768810485db218c60482f906ea0bb445d85d30c4a006401185fb11c2119442c80ef1f01174e45d821509a223f444581c51c7e041426b88f289a30f2c66c42ed842a0f2c76381b9004a00643f581e1079618947ab85fb1206119447e84db11c222ec176885885f3009400c82f909a21fac0f142f990c608541e585d305f233662fc85048ba70fd40128aca85f3302447e889d042a0fd401288bb0be6174c0e387551c8a1edc2a1890904620be44818ca989b613da604c863042a0fd401285f70cf218f4566c37b046921c61e584fc90c70afc10a810510c62b34604886d10ce1ae4356886f10e230962fb86370cf1302615f8863020a1afc4334acd857e218c08283cb0792225c566886d0d4e1af4438886b0c2a29b2566c2bf10c6225c08283cb0792184c43386c110d629b60748662912f0fcc25447f58d4a241a392c3f5004a2b32255c541112d1106437886d0d62219a15fc3f5004a39343fa83f5004a110415f940e888308543fa84ab088201ec08283f5181220a43928e5924fa0d541ad8a6c981301ec1f9802306d20d5c1b8813514db00640118843108a207c34d8d09108e03b419d8fa88feb29b41ad83f50fea3022536c105095621023fac4ab020a0dc442044ab867a3d543fa836f0f3e17ec1f984ab088201ec0118357026a00643f580f50b12207a3fac79f0bf21fac220807b042a0fd4012801903c629b49f38231057e1c963fa872494db110441448b5911623f48aa88ba90bf23e42a389088ccb0f2c01280192446140230dc10507ea0094118823513fe16341ad833d0a3516267c3861a8883085474e834f08820b0c1b88e6f0b1209446964589842a3a7408283f307ca12a4748444187ea00640408d2d0882217c11f82411cde045c15e905c8883301c605930f027a052c7038e9106a230942208ff0869f0fd40128e4c842b336410a8c07181604141fa8ac904a616246ba8567069e394471d851a8b130fd401282530469146e28d858911ea1a6c47945898d4a1ac4488451b921a243c34f88f089e31804221421584a608542788665040a041444882a3119a03a46058ac921d623446548f9e85f30f2c2c4851a842b29b47374211842a0be410841c1a83a07040e188b489e329b42788e6e95a73ff448886ad11e513c60828e2309e2227e5698ed089e313c4082866505420a6c71187eb1f6e3c1c35c889e9f6f0fd41e585670ac60994620489f8fd63edc44f88b29f6f0d0c4528f7d0b8e38ea44fc7eb08be006401180f31b76235c068885089e3041433282a70542388c278889f1f6e1fac7838ffd8d721a8447a4f07913a22ec2ae826522aa23f244fc6a71e0e227a7e6c37728053ede48786a112193c1e35986a71222157c4854ba987523d22566c35b11130dc411a4665820a19945668e2317520eac19e83391e0e22244454ba9820a133c5d4888710fa1adc4454f07910e0ce44664acd980e302c5648acd04a643ac7838fa1a59e32a2783c1050cca3c1c5698f9f9d6a233a783c88b11a20d04768c90d0d7e23ca75ac6b1118d2b4e35986b911e12b363328339082e2092332cc0718162b241fa8c19159a2b4c5368e6f180e302c08283f507e60f241d98eb5077e0c341cb821d0c924a343324eb5820a395e46988d10d3e231a569ca6d15a63d1c10f4ad39c760f7c3219280959b301c605810511162b4c5668f7d0bf235d2569c10515a633642c68e57111933661fa802504a608c2569cad3020a3ad444686910b8e3df466c4eb5820a395e34f888291131abc4444e23980e302c5644ba986822ea270cc6150c6e3fc26c2c31d25e935d61fa8ac904a615a266cc8890d62220a667c49110cd2b36566888a99530f2c012801923a631062fc850289a3009400c84d098434b3c0ed4ba987ea3d547be85f90ac5173617e85cd1ef929b660585b714d92b3643e86b3111129b614984ff1e5d133e2678909120e1acc46648418dd223c447986af11dd1ba637489090d762432374c6b50d62241a278c4f10d561adc48844f192161a8448444cf899e234435788ce899f1af435b890c83431af447841059d4213c46a386e901d2133c74081051d7606846738c431dba46548568ddb14da045a374c10503420fd46208c43159a3b72267c1051dba47b40604105820a2ea405d8ea0858f05c4881410589e2351c7508e81047e14ec37384e91d76) (ReplayFast.packedGroup 6 0x150e42f85450a8623f2428c5c70d211e5e1fa85670a02187c0dc8187116d0ed61c383b48eaf211403d85b927cd1ba6230845d106620d4248926524b2208406494168d8f15c448246898ade229a312c3cb18810df623c837c8c370fdc8db4619806249822fdc3c9144d17be30a892a8ba711dc9b945cd806e0f3a2c4c69f25a9157619e89628a3717dc76144d1873a1b1a267c2e317c901ee325807a8883005c8534089805602220e5c02d03950f7e2008688871300cc9ee43818a3e418a1bec5d723690d5601993ce85f30f0c8cd42f7805a4cba176c13b201d0af61e2917a83bf01ec07088d103be0af442241df820a01ec47980e111a216cc37483f5004a00641f685971eba23f4162888b056a0b0c44e81df0386045a162c3cb1ead0ad6422807b80f6041415a88410a360bb41fa8025058a186c1d18234858b041415a80250032007c01188430d6220ea03dc2ed020a0ad428d884107e6006401182c506de105c1b48fa9088212a403d833b06ae03b415fc135100d07060e0888510f6071c43c42b588ca117c08282f7056a1fac45986b5116d0ad617282ed067a041407d82f7056a258c30981c505260b8c79783f30032008c25280f305f2235c42880d11b9a25fc328886706de0afc1ef84d11b46071c47542f98bde1ad446e8857092221a406887570f2e116c92c88e685ef0bb407d810507e600641f6802305f20b9417b88f508ca117c42d845b094a238c07980d1098a124426a8dca85ef0cf47d4839d0f3e171c17b42f985da0cf417c80fb0fd622f217cc2ed13ee0fd4012940f1f510a5618f829485ef16cc34842ed81c2041446386b517562332160c3c90bf6110a15fc8950d6a226215ac90b0d6a23d207dc1050cf6146c08280fb0569084616e8210856b0ad434e869f11dd0ad648486a911e503ee33d810507e600641f6802301f6119422f885908b623cc3f588e1094a23a426288bb01e612c406884d71b9503ee082869f057e03ec1fa83f30032008c232845f10a21fac46b84a5116603cc0688dcd12fe1944819886706de15a2108c61307ea0fcc2fe80fd9fe20d5432440fb8cf60bb408240e18422038447980e108ca067442c40e1820a1ae410880e115a60ad471d85c70c4a0b02070c21101f6041435c83cb15a62294070838911ca184417b87eb0c4a3d5c45985fb11da0b5418e88d703da119442880fd24e10bde08282c1056903ee10881050d720ad4452887701f60b0616088eb057f0afc7d042c189d2220c01280190fd607848aa88b281f70e2408286b907961fac3128f57116617ec47682d5063a235c30781ed08ca21447c480fb1df50afe2ae83c08423227c08240cf819e22c4066884e838b08440e2813905ee225c16082bf07020d343a142ed95a6395a10ac37511a61aa44664211842a084430982ec842b08442fb82f70582071409c82bf042a0fd41f686791ffe18f41be82510b110bde1608211038a04e400c802301ea118c07642eb8b9a3862160c7eb04210ad626789090d8223ca10ecfdf05ed084608282b5113e0ad40e2821d0422041210ec2b505d6087416042eb856a0be408242b5857e04144678863057e233c2e98215020a186470c8603056908760e281390032008c10e82ea8ba70afc08285d32079218e75a88d0856b071409c801900460ad4175c0f5087a071409c8019004603d430082bf042a041433c86370ba6218a15ac1c5057e0f2416088af064617a415a91cb0ff61d4417584f111850ad60828215057e186415a886391a61a94463461981d2303446685a709fd0ad630a82b4858304141e583c90d7e1af416086010886174c47786150c6e03a47bd42c18582071409c80190c32071409c83f3004647523a1c139003218669548588858307141f98139094d08761b083f5004a0ddc11a421182720fcc00c80230ba623c430a86370c3203a47f886010c06129c07a88df1172124c0698db8838b08540828211038a0f2c27e85ff113e08720e2c2c10422071410e8863020a009400c81e306f6227a30fc3cb26710f061e58ec686eb0f0436086ab11e908461088863038a08541e5802500323b1c721421186ea08421efc025003230840f141c5838a0b0643183f5004a0f7a0e2c21d020a0714160889e85f31acc17c42c1838a087408282c1034318640d088ee8c331b0435f89068583041410e81c50582174c30a83cb079229b22e9c5d311ea1a9c47845d38d7e1ab448741c586ea07121e0c90b0d5a23ba1bac61305820bb61e583c90b9a198a15ac3cb0792198a0e2c2b509d2071445a821185da0b020e2c2b5043a0b044318215020a1ae41ba8e9d0a8e22cc2f583c1038a38f46c2815f02b205843aa8d9b1bca506468a87b70e860ecc03480af00e613dc10886f909be4922267c6b90d6e23ba1bac21d020a1ae4160888305db0fcc2e942b5843a0b0410a8105056a0f2c17693c511d61afc47d42ed87960f2430984d111d61b0453688f8856b087408282b511fa1ae447542b5842a140210ec21505da140416082bf020a0f2c1e488c9099e03a410e88d1118e0ad443e8f75119e1a9446986150cc50ad615f88c9043a234410a84cf1d3a03a417682c110c60f2c1e4837b06ea198c0e08bc4843b0afc0828f9f057e08542678e9d0a8e224417682c110c60ad443e836304390ad674e8acb1c7a3a742a388910b3e))) (q (q (ReplayFast.packedGroup 6 0x61e00f841701d601e4230885911e6061c45d836b033221ba0c3c0eb00f2118442c88f305ca0664437818706de03ac1fa856701a5061e00f82c90fda06e410f40d190ca033c42480d110c1041643b88d881fb215c2a0885281a749b428082c080f30fd401280190046034c0c7811b00f2393407a40d3869e03ac06980fb83822384437849311e5034e07d80fd020a1b2c34c80eb07e612940c388e110de24340ef861f0a0222ec0dc80d30645077e075886f11fa18cc7648fdf2241061e07d80fd020a1b2c366869901d60fcc25281df10da061c2828ec8830f187c28088610372061a0efc0eb07e612947a28632838325fc6678864834339dc2d18eca828739dc76585a31d9104161ce80eb020a0e4c420855d0f3e077c42840fd81d603f400f83f5059e0b0c2b340fd81d60fd40a180fd04aa0e4c2b34143803e0fd410f826528dd03f600f841701d60fd41f980190046158c2b38369094a03f43cc80f481fb13a431990fd1a6e050c67e40fb81d60fcc07d801f07ea105c36a861308ca18847db887103420b7407e41a181d603ec1de861307ea0fcc012801903423ebc10f830903c63fc41ab86488343063c07583f507e6009400c81e1022e07041b7835710ba19240678ba31fe1063e00c80231f7903ae00f80eb082e063c16e86031c320db425a418f83420ad40e78025003216240c781e1022e0dc40e0418f803e0f2c00c83c905920ce410f8223031e0c5432e4589803e03ac20b84b50b1216a470c82fd06120b8c14982228b5319a40d04589803e105c0d093f1056a073c1e5802500320f240f081170cba0ad41718c1b187241a45ad42eb853e16a20e7c3cb0e3d0686075801f082e04140d0835b003e03ac20b810503420fd4012888881d7146c17581cf020a0e4c07541cf8c260ad41e583c90d9e1974171829306120bf41f683f30032116c23282270dd2088c262818f0b1207d4443888d039e3b542b788cb033a21522c4c8ef118e0a9c44142b5856a18542c442b58cda0ad230ec2c904450ad600f81050c3a105c15a461d820a007c20b851b01d5181e16f863d0c0d083e309820e8c0f184c2fb8ff086430c8467842eb8bee1b0c17545e587e60fb434384c48b13512456445458f2e061c2a288ba896312c448645799d623b547698e7b1af634fc11f82750ae700dc87244cf80a208fc86d42c18382045a15ac2c1121e0ad448544b583421b74082431f863e3462258c9070a8a226a1bac3f306e9075e30383cb03ae140a1c9c417003d0dd63028a2e865f45bc3ea927a842b133c32e41a18342231c46786bb119903ae10a8375118d007e00f80eb07ea190a107c3cb0792197200fc0250046006400f883b041e20c40cd881e865b231425888d2839f073c44642c185821aa435188f085831fd447742b58d461aec47a422787961ba4289420f8e4a03aa0fec1fd0d8e242a0fec5730af224020e7c83f096a21ca075c2b50eae4f9c0e780250032007c0118699104a21140fe86c90da60f0441d8847106220f419285eb041e205c3c887510c52066c075881e841f1624431838a81d7195c772848b10660b0406480eb25e620b20fec1cf104a083c9f38845072620ac0fe8831054220a411388430bca0cba0fec699108621142f281cf104a0cb430e87f9102a4f9c0128019003e008c366884710761624410883525ba20bc11388290bca0cb430e87fb0f223dbc0fe882d06d6207a1c9c699004a006400f8023053620c436686d3108e20ec4218393065a179430e87f9102a16249758863906a208241fc4af0962219c4404757a7ce16d415a420fa7ce073c3ab83cb104a211403d85b50b62144c41f81eb10f221ec0dc807b0d32083c421846510c521ee280883d1cfa44847374879839e209441f81eb108a01ec34c93e70eae1b4c421820f1cfa39bc0dc84f30a0220f241ac4af0962219c41a487791c2150446e44fd83ae13f242dc50510dd20761fa83f307960f241f68023026a3ffc1ab83290bc117a601b912a864717a4191481381ea201a3ccc36f0ecf0fd42b386648dd30fd400c801f07da008c0ff85170b251b5e03d86990dae151445b8187120d1b5e4478187113514160128019003e008c95b854110d513f61e58504865f01ec34c876710610ca630986150dad074e0e9860714fd073e9f38845039e0ca403d85b50eae01ec34c83cb1eae20fc418881d06721b4c366822309fa210c42381f3065e187431488131055073e19483ed00f61d5c1f980250032007c0118abd039e1b2422d8faf098a0c4c0f9809b0312207441d81931041073e03d83ab0b6a13f41e58f570eae087c0dc86e9105a074c0e7885a8dd301ec34c831d1b0a1d443fd8876865301ec2da8757067e119427e821f1e7606e4189811f019221e4230807b0d32009400c801f004620ec41986e910860ca492046e98ff21fec3cc87950dd121e603d869910860c8c416807910610c8e191925122ad219e1e4810b08ad204e409886689fb0f2c2f185e50bd613f447d48778c3a210a434c39f2501219e2bc91d090c7009400c801f004620c441d819d10391d9e421882f065218741c3876690bf07cc8a8829090b7038434c8845107e210c41e883110521794194854709b6187492984f481c3038403d88d081f701ec07d89108c4b0fd41e586250bf207442b384fc8957150c44e84ab1131) (ReplayFast.packedGroup 6 0x489c067c019019e23f42f888e0819f00642f685eb11b101ee00c80e10be2117c46e402381c2008c7db82c0804701e4a2880e10c26071432c8e9c8033038403c81c50032008c36186d10d9e234c46682270dd203ac46540238032038403c81c507ea01ec06980fb0d96117c10880cf06de008a07dc01911a2038403c83f308be12944618f5f118d034e0708079038a0fcc1f686d30d92231c468845f08b61294461832d098a1244747407b88ca038200cc019064a0c9c18e80d301c201ec232884a80f7038403c83f507261194312807b0ac63a72069c0e1004a11941bb884c803301e4603801900f2071410780e0804b03843038f9c803303843098079038a0fd41f9801905ba17f47f880250d92192422f84a506be0702012c01905ba038430985fd1fe2189c1d58079038a0fcc1e583c908be116c25286db0bca034c7a78513004a18447438c051d3e3a4474b84470892134c47688bf0a1a142c0f2402587e6129403c88e911aa3d7c47240238ace0f042558e9c80330eac0708079038a007c1e583c9082e188436d8f4f06fe038400f824508ca117c06780770046006407983f3094a0fd401281630152511c54240cf8046006407983f3094a01e406780fb1b71038603c81cf1d3a077c00f83f528de007c20b80e107ea077c0eb856281c3074c15a801f082e03840f08079042a07120f0c1cf00f2078474e421586de1b7a0efc2b503a7073c16040e181c2006401180d181ea118407640cf819e0342070c1cf00f2071474e8c07181619640e980e10439074e0e780791d3a301c0e28c0b0cb2007c1fa8417042a158a0e7c39303be14ec0e982c3039e140430f81b903a21b5c44e42c383be14ec0e781df0ece14ec27e8079038a0fcc36f836f0952085410ec4610381085603c83f30032008c25480ed06ea07020fec2b31cdd077e03c81c507960f240ef821d058608540fe807907ea0fb490d8c12842b087403c81c507960f242d18215077a07f403c93f10389085603c81c507960f245f38214858701e40e2866f03a61a641f98023120e22641bb837b06ca22dc4358135097203243a1421d80f207141e583c901d2302c32e41df872601e40e283f3004612ac0ef86df06de04d42548e071d2204fc42d41df80f207141ab86de83a708e40e981df043a0b041c98542858301e474e421d80f207141e583c9181607f6603865c83bf01e40e283f50a7615a4a2881de83c3007c1fa946e83a70e4c0f081cf047201e40e2869903fa074c74e8501096206e42a241fd83c208e433241e1847201e40e283f50726159c60381df981619620e0c0fb1d21061e0b092de81c30fcc25480e124fd04160a582c681fb07f445481fd0d1222b2075c56f1d3d034e03c80d30389038603c81c507921804221865b1fe1034e34286e880f703f442c407981a60e4c075807901c2007c1fa83ed058a1b7c22f845b030e07040ef807b0b2e1244082407b872601ec075807901c21a64468890911fa240c17588aa83bf0e4c03d80eb00f2038434c88d911ba230c46d82eb1141041608280eb00f203841c986df08be0fcc2528eca820b007c069839301d601e407086df03820b1422f845b030e119403d81df043a12440f080fd033a041210ec8dd11b615c445041df872603ac0ef890883c303ac03c80e107261b7c22f83f3094a0fd403d85631d91077e48185711155070615c93d8830f0f2c03c80eb0726038436d83c90dbe18847a7807b0d3223ac47788f311da235c47288bf0bd6150430784db08360b5c3179122820b0e4c03d8079119a150446440d3830e03ac03c80e107261b7c31086db07e6489c2528329038204143428ff105c630a45d1843101a50706075807901c20fcc1c99227094a0fd403d8563110e222c441888510fe15042488ec8820b0f2c289807901d60e4c07086db07921b7c3108f4f08ca01ec082890110aa232c48188f711820a9c19583b4820b061c1c980eb00f2038436f846507e6489c25283f500f6158c00f81eb020a07040ef8ec9095601dc0f0821d019d07861c9807b01d6216a0efc1eb072601ec03c80eb003e03ec2188077109e2364470889301a612ac19584db0bd6070c3a041c187ea01ec07583930ac6007c6eb8dcd095601dc07d4105830e01e4075839301c21b7c31083f3244e12941fa807b0ac60ca401280191e3a3fc43138633020a375c6e68cfd0fd203ec7218116820b0fd403d80eb0726158c08290ab0382150c764410587ea01ec07583930ac6350c69b84310209070601d860f07ea01ec07583930ac601e4070869921fa4ccc85585f109b610b47648c27070202ec0d093191f69061e1e5807901d60e4c07086db07921b7c3108f4f08ca489c011801907ea0094077823481a7237415388c280f7007c20b807b01d601e436f80e080f703ac03c80e10c4221c400f84171f6d01e600f841701d60fd403d836b00f2158c1b78019004a078c00f85e701a501e603c807b01d60dbc1fa83cb0ace3cf203dc07908c203ac00c802300f618141ba80ed07ea0f2c1b482f3143901ee1f980eb095201e40c3807b07ea00642b181c11d9230e40ef8149029604fc6eb8d431c5610fc40e808083bf0fd40758563038201e4213801926664aa46a141c181d612ac0c3850500f211841f984a90032008c1b480ed031f0944319418780f203ac0c3845f1219)) (q (ReplayFast.packedGroup 6 0x1b3225bc80b096e39823e8d13318b10bb608982ec8a232a8c14d8ab2839708f40e544bb88d6052c2699202872b4b3425d404d847e168c28f8275080e1f4424a8f1510163e5473092c90afe07ac288804d072a425a42ace6110a71c3c16648518d4a29e428d8a90907f1a6441f469d8d3a291c57b484f880e44ea1fcc67704be2f3c80c83f8909b4f847b49254909711d40b5876e90931bec8fc4847806e49ba422d1db0d1e190415a4843806e48dc89f8239027215ac80c92e4908319a40b0826923522c220f3c25f03cd20fe58b93a71ee6171c3c8483d9fca37ca41dc2530a5e43fa117c22f1f9120ce84d92ef230d1af641986bc906b097c9a148339ee61a8a374d46d0dd220cc35f86ad164120ce374946d15fe1a9457d4829928a20cc77e8828906725dc14d896e8aab14bc2aa48319e8e1ade43491a48b8f1a5434782ff0b8e3df22ccc413051e166224ec3ef1e0511be237849c870b44cc67240cf88ee033a0f3c38503cd108e16f84228d531ad4354469d8d6e1a72395c6150e55187619c861c905b5134416428186120a0217cc06505f11e1e21e93d68c2318443c3482f80ce2dfa0f3c15f03cd0e063078380905b4e1c78c482b848a2ae2166c06705990a06189828090530a744b54437886e430a211c64708461782412c33103b9208669880c11d0d207e0b8816b1ab91aae58986ab16291e665798ac305422a2235ec799103e1adc35e8992903f25e4357897a903b1fec621447f88fe3e0a360c6b50d81206e1ad9280902f00c401d80371891200654b869f0d622a623fdd02d282a51a435f89948ff31fac9678fea8feb24cc49686b912511fb697e89328fcf49f40b147e1931a264434d898e8f932c5c58a86a115e51efe00a936c8d571a6c58b46a7925224c435389348d471a8c3df86bd0d5626523dfc98d0d4e26423ccc98f131a1acc4bb46c18d761b0458047978f2e285c4fa829b14191e5e3cb829f053a27ba3cbc9ed054e28223c8cb930f222c6435e8af68f231adc35a86af15e91aa636086a916091a7634e86b515f107069ab81c128d625e23b3c955143e254a3abca97140a2a2a3a8c3a901d51d0e5148b07147a28e221fc43f01e11d065868ca316321a8457a46a392ee25e4351897c8e5b06bc12781e28e5718047a94725886e4a32374d46d1e822c4c3538af28daf052410846d5822636da1c1c113008e0e0a367c6cf14ed1b4e01f814f01011b461d491c48d9f2a343508a8e8d9b011c08246cb946e0262364c72d0e561c8477792068d8f051c6c8468989ae059c9dc41cd806a2f6c0e68427204d084682987ab0421161613585848d0b17149fb46718baa18e43498f92864b11f4192466984d24b4a326c2552689127626b864d093919961d984d7034519668eb8a1b06a2120c21f86588cb7134c25e46598b960bd424480bd2881195e05e80268c930ecc4a341e581460792321d1331a4d18ee0189179079d18e61868f5b1df118be11f8cb284af428c76f41b184ae06c2314c43521b20ad2313c4792519189694685ab84ca4d1a28bc0bd1fcd12d62d584b481f703ec28b461f8a5e094c94246078cf63bda302c3a90f9117f6541916c87bb18441ee45ed815e08722f5c4790949179e29a8ff48bcb4eac3e645998d1a16622f1c6ed0c3116a62988f7a8b1314c45b54585868e461a2b8c367156d0876028821c8a8b3f7c08b454388d20ad22a0d1cd18dd144e13293308a170d3481b450588fa0b0a27ec52f04a64d1a25cc47d05b512d629490a0896311dc16d44ab9ef64d9224dcc9509271c848a7448d8a6a0b1a230c4350876404a0f6c1ed01c63d8428744498cd648fc5dc432986020ca2216c47708220ad20c0c317062206049d943f9a35212921fac6710fcd0fce122834d252d0fb667b81cc87ab183c30883d487bf103c90e8fc48797044c3f043c988da112a1e0c4e90a5e3c7a1dac29d153d0e4e034918c86ff103c1624019803242e21bac01915010d7600c8cd0869f006469c432d80322ab2194c0190c750c9e00c91fe864b006479042eb80323c4a172c019225d0b7600c880085b700647ea42d9803243e2164c0190c710b1e00c91c0858b00648a142c380323c8a160c0190b090ad600c83f881bf006406f40278032009a114cfb9091a1be2113c01928a908763df90a883a70f340e983ce842b14d41ef42118862126a107cab50e0d08061d28f8f052107f683b881a83f708d41d28a6e83cb0a3422089f083c3114426241dfa24e34aa0ebd2c7022d074e2f890b2839f0b6416d86e0838b07145208a4d053a295a0e2c1c5147e0a7c52241c585360a9c528418b831606540c8818d133d04c623887f68213006405e803f026217d40c482290211070635086a713250376257817117a9036628f85a31859000e06e800301b103f60288401222a000c88240fb803207ec100802681d7006481a907b0d2503860c28d2a81a7053464040cf803210241fc90151f8a421a03dc13d1f4d01e62609034804b0914125825304a244cc69391331cfa045c3f48e6e804744cc73d401f846e0d741184019872600642f18079004614ec43880d3044e1ba400f88f911fe03ac47b401f81a6033c03c80250dd2089c011801f1d3e01ec07e85a303f9033e00c85e301c2008c29d887108be033a069c0190bc60384011853b10e201e40e286cb0d86) (ReplayFast.packedGroup 6 0x325242bcf111cd9162601b91050816162411f8be10972363a2c4c037220a2e5c2c48d86829b053421890ed08d6215a495c3e51d7509fe13f8aa71fb21394497458991ee05642c44911815e04ec10e490f82e24d9a1aac23f0862339c2d38354921b39ec8a28dfa8f571eac8ac490b91763502484cd471d4242ac6ed4907881616b4294867104be3c5a31ccf930c7203aa482c401078a019c39e851d1f59240e2e59406920339bc65f8e97008e3f1c37c8eef215212e470348ff9ba6491c6c848fda5060fdc7d643b78b660eda47dc6f91dde4c7247ccc2f0b9923de23e82b49183230437c48f59c42441475648f388160b6a478c5ad0a523c5c1bd856291c323846ca44e18bfe138428140778a52102c15a85ad0946446403b91c691df09848e148e58316266447289e091db3e4c31c91c48c2f102c2d685290c2e19c42b148eb86160c1c0c491828f833acc3e08eac918310142d68eef0f12022c25e826b0cf62302474c7192215239e14d894a91cb043c0ce88d891c7059c0b88e2891c3051c09d8d1091bf448474b48dd82b64aaa3d3c1670ccb04fca1387a70cc91d4e17387530d05236e49f8937054e24e246cc9a914aa065c4f242158b620852439ccc31b7e44f470547e58a0224f23efc40b04fe14d4a0784e5154d1f5e0418244894331cc2508c9a8f171f5c79494268e9b00bc0168cf28973102c25c4583827a051c6c341fb8a5e094c1a6861f03f643a2194c0bd02f60a44189832881ab051c0198275080e168c11f886b16361d3437e80050b061c6406a82d510e50e562038171072a477a3a6c7df0fca1f8c37d874d23c2462403844b78f1612da452c4091149093612688c8911737ec8d38e7a890b00ac0238fcb22061c1c09e86fb12ba3792168c26b02ca0fca122c245069a475c0a883f7124e08d400b82d0818b05645c78351018a033a1a8c88b22590b4612280bd23ae0b441a88151069a0fdc242827b14024c0411a831721bd235e70391051d0d23262428487251a46c23d6c4f32801023677692950119152620488c8858b102416241c787261c1c8cc40038292147c2d0865122b21eb43d484cd0e324e4c2a481c7000523565fe8bff10da39aa454c8a9006631e2469c51f266912de20384b690d321a40c14759a51e1d6206ec69901b904260a78108912b50e444a48d188e23b8a420d437108112761fb849c919f06cc87148c188164602140c30105010bc616982f081bb15b406e41df8822077a417cbfb17f221cc6db468f878a20bc23488c08c830b2433c45859ee61a3c32084a487e750941fb83f281ff03fc3704143a2d615b40a18585006a229c73b823b2569229e6578cd5169a2d2443645859caa38e45e58bc7114e327a046ceef1dda02342c28126918b32b46668b47168a21b2454ccab167e2d0c4368cc0901749dc38086f90fc63bbc203880b096e398433d88c511512336899899c87cf029c828401187ce0042465c02f008e082c86248c989060b0a463c5b5083123160b292be91870b8c5b6465f80a2197c779489182e2230a121c2431121230e0b38d0a917b22ec692432f8b460cba263c8bd098d23062d1851f04ea014432f8f949123405444848bf8cfa20fa45ecba9098922ee23b8409058520c641893748a4b17c429241dba5023d1c0d7835f0d6e076a45cc4e927a522de9c58e00916b020c06048b382ce440a0d8c1510361055e23e815691633f946c8421188620842250c6510941055e0ab84a8915f15249d883d0915b10ec9cb48ab9aaa09d46d948a996aa31a45a8887318fd12de77784b6914f127c7e348a589060ad2450d35f09491cb679881168b8b49540b385c48e0b3f946484631827a32522c0c52f04a64a3c17887588aff14bc7f9439f849e4a047a390bf0e5a2b141cf8a4a85330a6415187051f7514962c185250ebe16042bf863109b642622c1c60d0c1e160a0e6d1110399227e2ff90d2913b4a0408b465981823162178c659069a484a16ec0431e8e1cb417882dc8a9f44842a7489ba27a385244ccf471cb9225e89083ce8caf010c32b4895858e0dfc2988f7b235d224e09e8ff89123416499c8fea911f06dc7e64629a4ce0fd4314488d86264dea445cfbf171e09ec083c1070311191e2e48f648263059c09846458c8a191a444c1b70461221e1c98780910b19ec7ec488388d640e2440d1cd1ac921fe124918690fb09ac30f487ba4fa21e61fb91d68c8f191c15a4759a892094c297861f069a08d401081b3036e0a449a5831105fe0e943ac86731ea215a243bd1371f563982108c0af007611c409f821120a641bc0c98f42809b01346b84873893e21aa073c24101cd013675592770df23bbc38087e30e9630540268eaa90db08fc24f806e8b8b3bc4730449f8e0221b437c44438b8a1744221922e803311fc00c43e9a4e6414a1aac14d0ca2417c1aa86ff07d2127a073c4f301cd013660b804c90e344846d0404d809a3ab221fc3f720fa401a17ac2f5087d1dae01a876a90df403477a40e781ce48da436c74b0fc63bbc026486b847e462a42ac47502e62152434c5f526aa4d3a197c51f065d219e27490e690cb0f8c14e857290c704fc9d0941f13f5214e1e1885320cd218609d90e090bb0f0c42991de905f214c7ca44b7896e20ba42dd1211299216620286cc90af1be437f88111e5214fc98646cd8056))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22448d68d3f0062020c20280f701522484825893a81ef102c2d9827e80ef015c03b871b18b101de03b80cb91ba015a03bc07700ae020c06580a918ae31540b884d301ee060c49d40f78a6a315462780a918b6054493e834d189a4c0427987dd16163ddc62f83b3208635a44ba40cb881601dc1e1805700ce020c2d98c5b18ae3154202817109a611ac06587a50fae060c625813f284e4c6c62f864b077a297436d853d0cf61dba065c4050f12204425e851d0cf6419203bcc5900ae01dc20b8f3280ef015c0ae8fd70972102c64a8057087a05748d684ad20fe332c90e843d286603dc38487832496480422285090b2e3be43fe8467050e444203ac0a90831015e02b8dbb00ee032c03a82eb00ae14c203ac0571b76074c03a8057049a0e0c74b424d805a0f2c74741d380ea00b4065840b0a5223dc30b40758196015c03a8cb90a52014420082eb191a31e4a1d82c7197501d602b8c7900ea015c065840b0a52074c65e8cbb02e211ac2cd91dc83a723dc6468147197217b465e407580ae32e403a80570196102c2d685290802014407b8cbd197619ec884817108d605362698c4480eb015c065840b0a5223dc0a68c8d122232f202bc0cb00ea015c0e9840b0b5a14a412685891f5a37122c4c6f90ee623e47e4424d9b8a16b401882d90ee633f41e784e904d23c5a0e9c0cb00ae01d42d682eb0a520b1c089913d22a61624707405780ae01ac06585ad0816020c20c80c10151015e2f18dd300ae178c03a80cb0c56101401880470786093498e87070e123f6c39087750de2074c5cc8dc31b562e746c58fa3219a04fc1c983cf016e1996538931a83a71014018817124724c7438587b50e121e0c37887070eea102c2d685290a7615b407b92010cf607ac3328f0d03a519966c38dad09a64e82126c0310a5216b4205921b056a199467c8dab17364a1c105824d1b391996294840b006216b47d68773079e13a478b82690106193605491188c57101402b85e300ea032c29485ad081618ac67d931d02e2134c23587090e161e0c3da84bd0cf6164c284927919f1015e06585ad081601d420c85e30062020c32680a900ae3712326c0cb0c5633f212dc25b119118ae20585ad0a52029c13082590fba19c478b45e3819601d403b81130bc600c48a983cb1d4d178e20585ad0a52178a03bc0cb0a5216b4205921b08322104315405780ee16b42058529010603dc7d6877300ad18ae0418bcf0151185e20585ad0a520f2c94d913d262a38422cdc4d31181150e63f914518e501d603a8c80896b3c5c27091c680eb032c294807505d612d4647816717da0b1c66344b58b5a0bac205852905b21dcc84f82271922150c2fe40758196102c29480750b3612d447b8c8f228a33222cdc0750196102c2d68529028e3eb48204075819601d40a684b59992456c663414d8b5a193462940c7881616b429489070c2e23b484a4075819614a42d6840b00ea3eb43b9939080eb00ec20585ad0a52020c47b91191f5a03dc3b9814d00ee015e02b874725c612d202bc52908160ad423d85ad0d2618e424e830f061a3c5c27280c700ae01d498f414d98ae244462540cb819605346dd42d9881e23f20a6c14d0196123416c85319d223a1c3158e06876f3e1494d414d819636ec065814d1d2d0d562058354829b05341bfc02d0795032e0658dd7029a42bc1bf80cb029a350c1db8531229a3aaa298d05b1d910ede20584771f8a225444d80f90dda4a6a1bfc0cb1bae032c0a6849b1da5032e1bf80cb076e22d46e2806b23ca08546d88dcd07ca24221dbc0cb06fe14c46e283b7042a12346e68db11bb61e9c16c8d908a630dfc67e44ab8f560f321bfc14d215e032c0a6914d095e15b40f68ea91a62307460d82c706fe14c425541ed880200c4089929b233e1bbc376816d0eea3bbc3bf83cf079a3bcc925927909d607b22c4c40f0c3223f437640cb8b12374c2c480cb029a00c402384050b3604146e6459b8ada3734332846b080a36c467e84d3263a05c4383870b11621c843da859a8ccb16cc205846b080a134c98e81710e161ed42f3c885097916260a680cb0b12453476045e39f5a178a2c4c49b029914ce7f181168197053401885330196162493b86f91dde12e447f458985c6020c06085891b55032e0a685330bce032c758803111f649da2f3c5330106179c0608e7a8bcf05345ec8532819700c493b86fd0de21be43bf8eef047e011c03384010ae645b4925827104da040401883c3039e1dfc11f90ad07c6437490f83d5019608347cc45338bce37140a685330bce33f483481d68bcf102c0a685e7093630cc61a8355227a38922f3c49b1a7d06960898171263a44340d245a9815e04ec5544533829a14cc6d8894119f914ce299849b1cf514ce20585b3093634fc0538418893700c41e5414d829a32fa1aac8f7235e14cc2d4414d99c6126c0a68665199608fc2b9826b091a320466983550b62179a0a6c49b0cca320401b92770e0a0f0c66d814d19a51c1611f8cdb0fe624ba332c49b116a32ca24dcccb1902126c33287048943326c26b84a08e0b01442008cd328760b6464a4665891a126e665849b1901166e94c84bd0cca166a24dcc590936336c02891090e0e3f6c3909349229e1c1224dc051081612e416d84690936324c2fec0af0276059c2fe449ba212126c383492f8972) (ReplayFast.packedGroup 6 0x13406a808701b6045474291df0e0e1c848a788b6822b09d412b40db81aa021c13a8257009a032441788bb1d39021e043804d00663a2c75291052582382a043c0d5009a3a2c0a380330802014488280db022a1be4777808702ca03e47df8e28822b21ac74d88bb1d45036e487910d2211035606d847708120ad406a8bf3009a00cc1be8e69220a37cc0ac80ce81ab2fcc026803301aa441406d840908ee3f144568df3058a40541ae8f7b220d036e06a8051009a215a06ac04d1cd1013e1fa90d8809b22d40268e73116a01340288f111cf6479492d404d9dbe1bfc7ee86f91dde015c0a38033009a036c0278427086206f406a8ecf1d5a3b14882852f114a388206ac14700ae3b7c37c8eef0dfe3f7402680db009e109c21881bd01aa09ac0198115220a45b40b281bf1f7e38c20dfc8bb04e238a20dec171228a4d9c8b68e171d7e3af4756847d2325013e06d804d1dbe1bfc7ee86f91dde015c0a387d909d2013c0de817126ce45b475f8c1f1d7a16d422441bd809e3b7c01980db00ae013437c8eef022a44148b681651f7e38b208ac3df1d79013e76f804d0df23bbc02b804f095e05c48b687c0809f036c06a804d1dbe1be477780570066013c8b68165220a0452027cebd009e1f0208ac0571dbe1bf401981470fb209ac38c86f90efe3bbc1e180670802014495183171c5a04540df80ab037a09c630f8ed8822b09c4136826b187a019c08a80ab063e06f624181bc863f226476c41158dc2137c08a40db9dbe1bf43bb803301b60f3218bc60f07b9036e06d823f17c2015c0268ed50862036c02b804d23ca3b2a154c5210a4646f206dc057009a3ae206ac04d1dbe1be477780571de63ae2027c52f1176229470b81311d5901361498edf0df23bbc01990671e2a3e548ef85c5000a013411d804f1189013676f86f91dde398478a80050b8a477c7ca82930e021d2c026804f1d6e09d42d193c701a9013e02b8147010614bc0278e4b114a379a027cf47049e1adc18b928f1c2222ec707404d9dbe1c0426691370df23bbc7308f15009e00142e28f9504ea419c37e87190e96015c041853d1c2a05940a380331f7e013421890ed01b6035c18f8191055114f676f86f91dde17148ef8f950526015c06480830a5e14c43ac8e108a63229470941158e321b9406b81ab022a1cd2270c4d308d605c42bb8882899f09ac1f944b180ae3b5224ec3c3059910de02b8e9e881f235474a43df91763aca1eac53b0af10ef602b8e7e873f229c02b8cd68717015c6724317a27e1bf438c8033086243b445c80da85bb4f247ca42c7a02a2daa143c5a3055a0e2c827427f86c640dc0b1421580860b74029839e829b10140b8814d26390226033840523e6093203bc677108501d60b280f680af01d42d885b30b5a015c74e8077042a39bc0448e90842b01dc03a85ad00ae3a742d9848d120102261f28ea080af01d42d9805700ee16b404482871d6d022603b8057081612e4258827e80af01d42d980770b3e015c2b6821523ca0c5c17a87e917e22fd46598e771092022210ac0770b6616c402880370b5a0ef410a82c6877b16cc2d6859f09720ef401b91051c550ef62b682f512190c5e01b85ad220a4cfc71542d9a67e37ea10ac2d924ee085437c8eef07ca442476b42f580a2100401b83c300ce08fc93b921f0dce15cc37c85f109d609b43bf81cf07aa492c900841b1f160e043e38fb90e7a18b43d842d980a2100473b81051cf50b1e0288401006e096a143c08300d602a43ee8286856739ec3668cb2850f3aa44958e7284ff3ac48a28e1284b73b240828ed2842b39dc2678ec080eb1f7c03b806b0106102c03a41fda3f2334a0e9c40100a23e320d8c139084e1f62065c7d11a4d01de06580771a59031e21e85d280ef015c0418077081e031c2d6841903621c6c05441b1818e01dc20785ad07be015c9ce9169036200c414982e300ae45a42d685290106435c27483cf056a1dcc2348905104106c60418658818f015c46e80c6821707f481181c6818f031c02b808318b202a4085804703134dac9ba84e9040a18ea085d2250a02087c321894c818f015c8b480c681ef011c5f1916c818f01dc06380f70b6634c416c82150f4a09fc69b40f780ee31646a18d3100ae16cc018804705b21bb43b9805f1e4a08140d88116818f123403bc05701ee1c6c07b80770106031c05487dd081616b429481890569031e07b80c71a7e01dc98e870b0f6a10140e9889101ee257c12d8d370216134c303425b872242520e9c07701ee102c2d6852901060ad40e980a90fba062624e85091a7e101498e87090f0606220e9c0f70a52102c15a846911ee01dc2d6921b05260b8c12d80c7021619ec69f840502e24c7438587b50cb634da085c40b0b5a14a451085930566042a063c7dd018d042e78b84e10b5d03de0658d3f02162244041818300ee015c07b81d3015234dc269893a84ff34346a194271a8d09361e1906083a716cc98e870b0f6a10142058d3708d6134c2f3410b9a7e020c02b810b02a2249c03b80f7263a1c1c0e9859f0b6234dc6a187d316e6351c32882f124fa08e42a741d38106042c07b8d37263a1c2c3da87090f0605c4202840b08d6134c25e867b0b2614240c4d2791a61042e0a8892707ee2eb42fa818926aa0c5c08582f5086e401a07bc15f176210f404184b90306)) (q (ReplayFast.packedGroup 6 0x3b2c672802b220a01dc20491f90df24a0c2418e2c8267394c8fc413185ea08fc4324107806e22ca082c0ed036203ca062c3b31d41021e13a8407092a08fc2d191bf1cc6234c0f592c904261cfc143407780ee031415e8087026215b408381e700ee04c408280c5080e0b4c1598e76820f01dc0988105018a0af42038df905a60acc73a4077826201dc28f8105057a021c203810705a604cc1e18e2500ce05c498e90790e0e04e43af84691fad04ce15e8105020e0b4c21e848b010e04c403b840701060e7c5da881f176e41e42428139035e0bcc9ba80f12652046c10b4107820a0af404181070266091470d4133810e04c4203806b026605c47b19078820f021c42c82bd0266389203bc077057a041c7154133810609140824107810e01dc023802b0262101c08282d304b5041606282bd010e04c4203803300d6020c0828d871b5e02a442c817120f236b409c847d095203743378e80820b0af40198d91010e04c420381051f921be47778220820b00cc0828239010e00ac0988407063e088438386fb00da09dc13d8139010621641a683511b3e49f41fb8133020e04d2110cfbb03f70b447e541058066374c0438047020a021c15e8077044200cc0418d9310b20d446e7410597ae257203bc1fb020a01dc11082d3018a08bc1718087026215b4041885917d61602117c0c505c604c42b6808317de1602110c0c5044104160fd810500ef031415e80771bf5079e0198d8700d6020c0548859045e37da03bc0c505c60af4043802b0262101c01985b704be01dc5de8d8f03ce386c8d086f91dde3eec135852f218220d443f90bb119e44445d740778b6e021c098840702e24c7442c90790e0e1bec3ba827100ee095a138c5b717d204e412f85b7018a0b8c15e808700562eec29786e3218220d4467827083f7031415e8087006607ec7028df3176e36242db81e710b2380a0fdc087005604c420381fb00da1be4777887d1f7507ee09c80c5026215b40418299048a07ea14cc0331b5204162db883a818b0af4043802b026215b4041829320ce1c1c37d81050532381c062806c8533011c0158b1b1c12419c38386fb008e00ac58d8299181e30347e4823905e10a66023802b163600cc6de410587ba021c09890670e0e1bec023802b16360af47e492c507be0a64082887b04722f7c5ee82f190f20bc2082c131010e0a6483387070df6041214cc131010e0af4023802b163638ac0988087057a0f741ef90670e0e1bec96282930ada020c09182991062379a14cd0670e0e1bec9628fc907861c243c1870d0fc61dd4023802b163609d4203806705310f7e83387070df64b147e483c30e121e0c38687e30eea011c0158b1b04ea101c019806707be2e346c58299a496111c2e69209053214921efd0670e0e1bec89f8139008e00ac58d856d0066020c6eb829303f50f76043813120ce1c1c37d804700562c6c14982bd0ada00cc04183df07ba4b1414983f31c4e20c46f543f3a27e04e4962829310f607ec72d43df810e0af4098804700562c6c149856d01060f7c1cf8e991c0a300c600848b0b010f7e0198087057a04c4023802b16360a4c2b6808307bb363c3ac8dd4873f38141698e8e863f00cc6e942bd810e04c415e86f91dde213a15ec893010d09c6274911125c23c9a12bc0331b9908be21e815f0f0e415c58e8418844300cc6d841bd88d647da082c2930ada020c89f80c5827207ea043c22f020a031465f80370262020c8a28087037a324466a8221048a32ba110cb4b169e15b404182930b010416082803318f5031665f8037026200cc041822116662cc459a8c7f10da31dc2a18087018a31f2110c221045f04146644221826232fc29d80370106451404381bd073e091464841bda28a0b4c64a4105997e014409884070066020c01b8221037a31fc2a1810506a231f20deccdb037a00dc0288131080e019c0419105221205c45f081050e0e440c12082bd0272325423482d31e7e21a464f41bd806e06f40288131080e00cc66e8c83228a325c08282d319a9088601b81bd00a204c42038033220a088466e8c83192e0414169839e844306f4098803700a20f14203803300ce147c58d8c77196244248bf846b08ea0e7c1698c8a83fb338c5ac8cb316ba21b20dec221197e1c1c37d81bd227e07f409c929c844304c47ca8de9196216dc02884071e1609ac85d86e3106a3d1c44f41bd80663202098c057037a3b2c1c580570262088476a82d3087a020c0af8bb10f0e46b433b8183228a05c47188e35045e135411f8241127637fc4158dee84430b4c74d8e0b080a05cc1698e0b027a41e20dfc6770f0d06f61c58859096104c60198dd8810f468404386f8822b41148d040db89aa088206ac1651dde133c7dd40878f123bbc20384e0809b015c75c4033810e013406a80510802051c0198edf22061be40b28eef1de609ac1f988d681ab01347434087809a00cc064808701aa036c08a8e831cd206f48d086f90a5e3bbc45291df1d09045606d80d500ae021c02680330192020c08a840f0eb23a4a08ac0510066468437c8eef1e2a39ba06dc057009a3a7a06ac057010e00cc06a88f501aa015c0988e2c81ab013401980d5234204c437c8eef1be6419c7ca8c8e81ab021c0268e03010e013401991051d05021e02b804d01920354043811501b606f64178e8881b7) (ReplayFast.packedGroup 6 0x32d41c188aa829b042c043817108d60134203867d037a05343d987b90e421c3c7b693b48217021c0b884d3095e01342038057010609d4730870b0f6a06f4085816d011223747f281ef1b2e00240e941ef870640fc64d41d391ba377c64381b110be369c1058a4282db013420381711cc21c2c3da81bd02161c3c13a808709a611ac2578083149e228c0c18b0b1eee0b340aa947515b2282c0cb89bf282e4d5438d915119d639941058a72821701340b88e610e163f743878275010e134c23584af00ae020c46e81c704a23f940c18a4f10ea2924166810b034602140a48d9282170a845188a4281130e948b08290809b015c74f838b011201341de408980ae021c8b4914d1bb1013602b8087071607bc085843702da082c026817111c6452c72e404d871610dc0b6820904160134018840100ae30f48b681d31f36467c38387090c1e1eec26d81110eea1e0c3e387cd079a492c3c687a1085210bc27a844b055202220b6c04d08020e2c02380310c7648e402f928702da1bbc37687751dde1dfc1e68ef324f2492c214826d09b61794287410b83de0134200838b00ae021c0858e9f006248e40b28167234e38b2085c38b086e07bc0268401008e015c04383852296042c71641ef809a0e2c02b81ef20b63a7a0fdc40909060eda0f7c0571bb105167f28086824f102445284830243186c06a84c48233237404340fd814e457206ac4810c7e0ad2046d385022d021e000806701aa021c07e80470286101c28f808d1a5a34fc1e1824d1e961c3c68681fb1e1502360008d2d1a6203f408c8773000200c43768087011a416c1e7921719fa13a49ea9224823303540a1851f080e019c093812108e204641e1873c824f10240008d0d042634c208cc0d5000200246834087800234c406a80fd0002015c6968d450802015c00080670106147c0438d270e1e09d42d18853049a0f5423484090cbd035604680011a85032e2389147284d023602b808c8167000469f408d800202cc69f808d028a102404180a9083203a42da8083015200046938d4718b22dcc69684d70766453413a8031010a33f44b688cd01aa343205bc21f01962a3c2e38f73274e2a2c54686b314ed02ce0b884d308d60514203808d091600040419449038e085c7408b7916ea2ddc13a91df072a1604383870d0e16344c39087b5027e453c8668127010a1ebc25e8d03001a001405980b706920e3c1d888310ed2347438e879d0e66046422682070a1a07ba10bc17108d60514203808d000219f40de814d0f721c3c8ef8c4e838f16d40e3420f8b4a4d6a0e3c52f04a64b5a09ac5b50cda1552046c1430b6e20d433685b7106a192c124852f0dc617fca228221038e21fc11a826b036e0234010846b080e134c0b88135042e06f209ac00100ce2de49b48d35026a0f149108139041d02362358407000205c410b81bd1a2604fc0469422842f085c3dc41c78b6e20d4371848b06ce0d340418249038e060c11081710ada20cc0008d470cfa3d8c4f54221800216dc3718249106a34fc0e3c5ff0a5e15b40008083114a4d641ad83a3038e1ba46a341c79efa116c7d284c88013071c00484070442071e238851f080e071c16680050e524332110c00f2229085e387918483fb404c44485e083cf00b4089913905ed042e1e1813f02ce042a03ac0bd029e01d20edc057010606c61338f3721e601042978fef2502076c1af82b91fa505160008d448287000402b8d44820f000469840fd80023162043c001093101de0238275254100ce696800180ee000429788a5117600cc04380fd080e3a44703814502ce41e2019c087008e000403b80fd080e020c019852f114a03040838dfa806703f40a18001052600cc041856d1061050e04380fd02632b0408b4033806636ec03b8001010e03f4019813120ce1c1c37d88bb23f23732098c083006603046d84087810e32fc03b80010a5e229496190fd09d21b8c66580fd1966334c7b882dc810f000445d8076800300040438130820f04f40834131800201dc0988033028636a48f28daa828700cc04180c11b7504c600080fd080e020c1498275026208fc3a48143101600dc4544143826203f403b800108ee04ce11f8fd71e9a04e4325807180e23ba473141318066375c0008087818e01da000c0fd0002011c015808716363b2407e8001010e419ca16870681ab010c194408781aa39bc07e80d5010e04c473e851f0286101c03b8f3905b104c604380770002035499f9375040a01ec892408781aa00cc6d88001005603f402380331636375a000c0fd00ee12bc0988133000200dc78a8b43167e3304383870d093e1f4c3a587e3010d04ce06a81fd01f904c665980d581aa22d474840d581aa03f4671851f02620d4c64a4131806604c464040d58266035401580fd0262468437c8eef109e38aa099c0d50066375a06ac0d50262020c060802b23421be4777813301fa019c81584711c0d04ce07e884f1c01035609980fd080e052c8d1907901aa1be2099c0fd0a3e00cc041835301823622098d33f00ed03f602b8eb9010603f40608e9e81fb339407e813302623a7a099c07719ca00ac8828409006636d46ff8e7105a6120c0998e7881fb339401980770362079c8d186f901fa1024705821389064a0a0f3c4091b7e4e746098c111d463a5423b804f809e0ad20d8c07723ca))) (q (q (ReplayFast.packedGroup 6 0x39c466181a51d49049e01784f30786019c8dc84270a961f548b740b381660dfc01e408987864242027c03d009e022c0a18127026204d404184af11d6015c000808516f2056404441359d02020c05480dc8263101400081311a0a036c740413184ea021c00080851a25049e017803d009e050c28f8001024e04c4686800108ea04d42fe8d28826b11d442e802e826310140008d2127f23412093d2c1011502267df834d16d602247fd4087815e2182027c001009e002469b404f809e00f4000922d000244243838721229e4b046864075936226b42b789aa809f015c0008d450002351c26a867d005e16840b884af00ae020c41f80dd059e105442285cf15f2060c585941713a6065c0ac8a2a807b000467e804f007a09646d8403d809e36c408b84af007a05c46dd80a7005e14ec04184f30a02260c49e819d1616505c48d404f809e049c01e931d07661c1c3ba8075258e04c203ac02f00ae378496381610cde36fc9de8da4809f015c6428085190e049c0178c79010e217201ec0091b9a013c963811707ce36ec017805700ea36d411e803d190901d66d8802f047a01d2093c0091b9902ae23a8852810f11a40c34075805e168c3ff84b70e89013e0008cfc807b00bc02b840502e200f48348dc6807b00bc13a8666805f01d404380ab024e00bc1f884150cd100be02b8075024e029c0558087010604d45f98505005e11dc0c08629009d00be03a8135024e029c6598075010e049c09a80a7007a00bc38d8db1079639ea085c3f70a5614b42a993e4809f11dc0c0810b009d04d602b813519ca04d403a81270156021c0a2866b04aa14bca3741458156021c67388bb010a336a09ac03d158202ac04380751176095429791ab11ee015c7168dd90b523b52093c0ab00ea165404340ab815602ce0048cd28157015c093803d005e002405583cb1b9902ae0558075001245a473b40ab824e02ac0438075007a0024465808502261c6c05941278156021c03a803d00122b0473b80a726a63b02059c1c71ba1021e67180b3010e39f2059c0571db62b0401e408780ea00241f38ec880eb00046a18009010e00f40dc80750b6e000414988c302fa1a141fc408b8012021e0008d36810b477c13a808480eb015c004800100ea34ec0df938b1a02344447080af1a66087448540758012000403a8d23037e4e2c67a8d05117a101c06d81bc80eb00240008d3704ea101c00081bf271622ec448808b0e0e1c840e38b3b0b3e02cc03a8d13229e340a01ec117007a076c043410b86fa17ea07bcf7b0bd63dec94688a08187030c22940ab80123b2a043c03d00124b1c76440858b4a01d201ec001007a350a03ac70b0f6a1c343f184070cfa13540b893ed20a900f60048001007a34da026c5db0b9213e45e4403d80020e4427e4009810e002412c811700ea021c0049169007a3a74671914d1bad00f60558085010e002412c9169009a03dc01e8cbf1b763a1c89e81fb1c0d00f6043800922d2013401e8f2502161dec6ed84cd0f59042e0a48431229a12ac67340f78a3e237c6e98ed71d2e168432883e881570214043800901fa02ac66d914d1d2d02ae043800901fa45a46e9408580ea021c0049169014e013423584d3010a0e0c98e870f1bae20e4166408580ea021c0049169009a101c033808508d6320c63c851f09e60f0c01e873d0ee60f3a042c4d308d605246188cbe80eb021c00480a704c20eec0438009014e452400b88ef04c214bc38a405194ba29842b78a5a801301440858cdb00a2042c0428075009a002474b8031026a2332042c05100ea01340558f950e163f7413a810b010e3b5c26b83b30b4a02149078e2504721b4c6e98cdb0292495a028c0f700ea01340558f950e121e0c37887070eea0024043814500a2049c01883cf249618644ce88cd079a13a4222810f040a099c0ee842722cd049e02682751d42031470384d70109014607b8075009a02ac7ca87090f06014402b8127088a497a0a2c0f7001201d4026827519ce135c1d980850a92325207bc08700ea01340558f950e0e1dd400480f7197e427c38d8c8081ef01d402680f7001102ae0048075009a02ac66580f7958204d408b40ab81560024026807504ea3aec26b83b3010a14bc29840ab82163ac2004c00919c6021c75b80ab1fca38aa055c047009a101c0438167287644546eb80ab007e056c07b8e9c821300fc0a781090101002603a810b009a00240a681d3028a38920e9c04d1302021c0e99475022d074e204804d0d1e01340048e12829b01340048145192904662dd930480eb04640a680751d02135c026840703a611c409f816700121b2465a8ef51b65074e08c80871fca361c6458df520b637ca0a6c0870e36021c0a681551b6201d4740804d080e37ec344943b008e32aa0b6ccb31cde454c6d8414d810e053403a8e8109ae015c041852f21e2229400b89f10402203c6fd40d78226035a03ace6f1ce6021c085804d02da39f465991531b62002401f8dfb00ea222a0b6c5b5010e32cc8a98db10fde37ec0b383c11f35053673d810b809a101c02b8083095e11ac269817102da022c387810b059a228c0448874821705340858e7c829b042c0a681bd838e3a020b6c10b010e05c4269846b095e01340418fe5030621d40b682cd00121c3c98e8c8a82db042c0a68e81038e021c46e804d0106) (ReplayFast.packedGroup 6 0x461c148885f062217842fd8039034a075c0fd810880730ecc26b913314ed000e0a681b90486000a005c0390416044c8b9802c800700cc06d9169029a0924279800301f2084412e817c8007097400591690492061c0a48002801709240a684f302e645a40dc853b0422002c0d2878b0f59002e34c80fd029e060c2808216800745a40a68249030e044c21880030016059a0b9c4d309ae053c108816782ce03f40eb414fa2d2069407e81a0829b053406e80db0492454c5748130829b3f94124853b029e05cc0a681e70421053646e814c801742243d287a91dda002c38c911d02fa00b40c34249801205842a281b90492090c019424987ce0022122c5a100cd090e04680da845f012c31d42218c02190210ed07309e2158a007c4a706e61292005c00f00164c0a10bc16b14b1084e21c8bbe832708fc7fb403b807611c489f87f7240a1bf40c988e883f7134c8a7816b10dd0006000888083df00042a041ed80023dfa0f3c0012479076e0008b7a83af00046b141d3800231b20e5c00118dd06f60008c64837700045c141a58002355a0d0c0011aa1061e0008d4c830300046ad417d8002318a0b9c0011ab105c60008d6082cf00046af415d80022e2a0adc00118cd055e0008b2e829f00046b2414d8002353a0a2c0011701050e0008c46826b00046bc41318002354a093c0011ad504860008c68821300046be4107800235ca07cc00118c103b60008d8081bb000463540db800235ba06cc0011acd035e0008c70819f00045c440b380022cb2055c00116f9022e0008b8681130ffc3ae40878cfa100c26a93f4810b4e1ca269049105901de00d801301d901c600e90ce805b00b406b40678002360a02bc23f00e1013e0008cee808f00046bf403d800235ea019c0011ad900be2b684af09aa22fa008c0a31e6d00266bb800180020044149803d005e015c00481a10066013c0238ecb1e2a3b0428f807710a61c24204867b08d21e0c262924d1d51013e004800119a500ce0048e910003015c00080331a8a00cc0838011005e013c204868e809f00f40008d3f006700cc2048477005e013c28f80110b46019c03b867b098a11444c0808502c24b1c5e180ce80cf00cc23b84091f8a02145a08066810b00bc008804f0b46147c20392c7022e08f40b0812680cf0584163404f80ae3a7c0199165071600bc01e80571d7207b46ec4033807a015c0198cdf0066004401e802f080e147c2d18161258e328465e823d024d00ce008803d005e015c96380331cba3a6c8348eb280674b1c0b08011007a00bc28f85a320ce03644c087070a122f4c5e887d30eea39045b5803110ce22ba008c04f002200f473d4011802200cc1f3801100ce00cc204847722ca32cc1db8db08107141c0dd40679ce6013e00883e70065010609082b480670004693803d000234fc008802f0a76000423b8409020e00cc62c8031076e03e467e86ed0ee6485c7928205022e010c121401180ae00247658009000234dc7f280091c3a00240278083002209646574011909e1c1c38486f10e42018c02382630082059c004806704b202045748dad027202bc01681e71f9e06a40084083801238e464f9169227a367a027c00919a6213c38388dd009e002489e8db8809f1dd4792802e807b013c46e803c809f013c041802f006600f402b800101160b4c6a280ab1a19020e04180330106015c0008d45005e0f0c02780470a3e3d2c0418009000234dc041803d00020b4c6864083807a45a4737803d010605c402789510e1e458c234916900ae037473f4083807a45a40278047080a12bc01780570012019c0418e791cd6147c1e1931d0e0e3d2c3af8df708d20422027c085009e00f4017805722d2021c1698cb7191632ac28f83c324323d2a043c085007a45a402780091ced021600480011a6e00f4017805700020b4c6288c5d18960f0c28f922d1e95013e01e802f00ae0004027808b05a6314462e8c4b07862152027ccbf009e0e2c01783c3007a1014033851f0b4602140ae91ab087a08e48dc4085805e002442e84751921013e01e84af005e015c004808305a604242348cd710ba32ea01ec0b3007a4b04042403d810e013c059802f00ae05c4044803d191a326443b92c7191100f601e802d008e044c98e87090de2016c10580b303ae013a044c08701b637ea043c0db007a101401780570262021c65b8cab0a3e0222043c03d026a09d40434135880a00f402780b3026205cc02b8cc30276021c1e1908d04d6147439341318b5200f206ec49d005d036e05983e7009d0216059804f095e00bc29d808301b6021412c80a71562060c0b891210fc9021601780dd0a3e036c1e180b3009e00f42028171212204c40428877258e3f946f84131809e04d474084d501ba19f40b880b3095e015c041813102ae3dcc2e78a2b16163ddca0b8af9032e274a098c02f01b6101401e80dd0a3e0f0c848849b1915037606d80dd00ae00f424d8cb681bb0374059804f02c23f9406d803d095e020c0c18131005e015c7338ced1c6a13cc10581ca826305c402b81a509aa326409d89e481bb02cc963804e81b7037406d80b3009e04c49638e49010a38da06dc0dd086e036c01740dd8166013c0538ab101ba015c43940dd81ba3a8206dc0db1302021466240db809e00f42028e8101b620f209ac04f02c202ca098c03d00ae)) (q (ReplayFast.packedGroup 6 0xa24562852f048e02cc0ab8ed7009a02dc27484f909f6108c9b48765192a334c1088c7f00860bcc8888104809b037420680352502191412791ef09ae334c026867701ed055e01a824f197e14bc0ad8569016e134c0ab415b806a093c8f780dd197e4a041a3852f048e13e427d876526d2334c64a92c323f23e5c4fd40b7806a093c29780dd0ad202dc0abc67719a5050e01a856d044e09740f74121806a02cc84d928081f314b4123402f882e00ba06bc417162500d601a8116816700d408b81b10166035c5958b290a5e396417281c7251e091c65f834719a6317c64a847f0452135c9b588d11891035e13280d70b6a19b42b584e9197e476412a90fc81af22ec669814b197e0994059913f0df23bb406b8b6716d214bc72c928f048e0d1c64a846908fe402c9b58c8681af02cc66984d70a5e4b6c05bc2470ad211a40dd40b38812050c0ab80b30a5e396445d81c724fa0ad41a3815b01ae3254961847f197e135c9b588d101f100d60e381b118b2037420680350caa32ca01ac1210a5e229464a80b7006a334c0a5876b0df23bb4380874b0ada094c12b823b081a339c29783b3042e0ad2090c40d016e00d4669856d108a47b4659823b04a6336c26981a1158d00d61308cb3006a02dc131815b01ae072c12f85af0c9610e426b814b1fd2411c09082eb1929098e13091ed19650986149822719c902de06e825d19ca02dc2da8b3a816f098465980dd04ba103412b80b704a614bc11d803511ee0ad43188c9500e61c0437c874b1dda085c1d98ce6842f0ab41358216816f098406e825d0a5e06c462f81b9085a315c33e84d5016d09868f680dc84bb47b4113425b8362316212bc25719cd08a60d8804f029208a462442578b4a339212ac14b19a5089e0d88c5901ba32cc29485ad197e095c78b8563047248dc37f8fdd04aa089c3358325192a339c9f08cda84ab32cc65f85ad04ae3c5c11c92370dfe3ca429485630c96096c1b8825d114a334c0a582552636135c76b425d8c6223c467383b3142a135c669425b997e16b412b852904b319b42b14257881614a42d684e921fa18c445281c70c7109568fc86ff1e52052c98d8847024211a4123c40d056908a60d88139027e1c5c62541b1845232cc0508229037a25040d8422981ba028c29987f10452334a121c28d1f6214d412891748453004467184d901ba08f400881b9197e13cc79293850ef61334838822928c20a4c280821f0b620e145344229990e08447f284a0842f11a41fb8231046600741a39395013d083e204847708be116c26384a4840300dc0158cbe83f70ffc018908083eb0f0c37e87770df200ac03283ff091e0f320f2c5f70cf1075e31385aa8377192c423407580ea1ae43568a9a836306c400181ca836300e40e941a58c62312c09d8c48834319f4673418799b612ec669417d8b6242920b9c0a525b1059e29485ad081a0a3485a8253096a165a0b2c435202505560bf8282828700e40a140818d2205fc040414f946a2bf41b78ad0829b4b2c795931a826b41148fc408b826a022c20480e908320534123946116e20c2417e822317e60c1c1858b5f180e306c5e090ad027a465408b90fd04f22e8a0a6c293014a0b8c0dd4135826a0b8416f90cf011504d627f8c3f06120bf414980e90446177c1858457060e176434b82df186604d40a7814d0cfd053e2d19450826b0a4c18482fd044603a428a82df060e176434b8135029b07d4940824b092d04d65448a870ade2a3a084c3b3077e083a07ec1132035036614981ec814f08fc2d1851f00ca00ac1148fc680530e9c0754011805214b401c82690cc215a400885d4805300e401480a30b2902061d3809c80a32a54548869b152500a629780290b96176c01c8011014609a487790a7002e140c2b88234805300e420682b500a211a401c80a3081a1c6c87790a702720554009802909123b9c04c826b02ca12fc26091ed260a3b840408e771b6239bc5f68dfa810300e400891ed01464c142da859f02ca02048b58ea919a6012c02f86f50e960abc1d98ecc810300e40519305002247b410f85b50102029c6db8e3d19723a34089820b09ae1bca053c0a718f62fb464740a7a266454c4a584d71b9102061e28081014e44cc02591531046253c4ab89491296017c1e984d70de21d842ba8de0814f029c26b8c8717da326a053cc311901020665f91330096252c02f84d70dde37048108e0c80a3079401cc0dd007216b4294866900a2036c8a98008807300e407640518e3604c201cc03904c2029c8a488ef0b6e005c2978715106900e67f2803900a101d653e869f14f50146297825500a2002433b946e80a3037401981c70ada06c429782550b2a01fc22080d9026a43dc11a820b07660d644a340398a5e037406d803304aa15b401c8f3500fa01fc220803f21ee08d41ac8571038e13a4899864900e900e60288415058611a4019856d0362037412a821f038e1c6c06d808109d215fc07e921506e600e207ec0db01ba1c6c0e3856d0362087c01982c308d20204274857f06b600e601c8066810301d426b86d7026101d60d2821103ad01460e3871b0a5e09542b6856701024c2c11a8d1b04020d9c1d1835b25a20a441898301023e062c472807503320142040c52f04aa159c3398661038e15b40d8871b23e203740198017036606dc040836706e6) (ReplayFast.packedGroup 6 0x9cc3bb8653005601940a5805901ba107405a87310f1a0f3427b40dd88da0f1c37281ab0e261cd43e1811109ee067c2148101083d016623680050092016417d901b0922107a055c057009e01cc0068fc70df203b428f80e700ca11b48158085052608fc2d187011dda02243a580f7099a152c37e86f100563ee4329870302960eb41d880ab053603743c68711016603fc002846d05f6107c21484f681ff11b41e3802b00ca016c370819d083a49a2055c23f0b463f1c380874b0a3e13342a587e300563ee432980ab0f7a13dc214933281571f1440a80aa81ef09bc10482aa81cf03b402b80850526013c0068073047e147c2d18fc70e021be47768089099a152c37f8fdd0dfa1bc43f1874b00563ee432786530dd61db43b187b10f7a20643e580ab04e609bc401802b00ca052c06e82b109ee08341e187310222012407f819e81bb0a6c069c3b10e6202ce08892b88157168c28f8287055a0aac1ff93da8113013c16b908b0156076c125834d01522562042c00d01da015c027807301b6147c2018065049a1c0c8d14073808e041c006804b00ae013c0f68293217a465408b88310261007e1188237003e0d2c1b1803480af03b401c8003008d003600680dc806b4444078400d83623164006805719a500360a580f701124fbc65f83c30402019408280730df200d46509303001a2afc63a403581ee080404493ef00e61bf43bb8f25197d00360448cbf01ee0414059800d16a62d5c6588cdf194208fc29a828d09e61dac38083e50e7633842d8868b006a40a4867835706c6087c3cb4035804206a400b81b3039900360448cbf01ee02cc0068cb7193a055c27985e8801b11ac1008cbf01ee034c11f80730df23bb40068535051a134c01a8c95069a054405e90cf100a407400b917d02ee021201ac28d0a6a05ac4fd8f6b02560d1c08790cf0466005c077400d81ee080411f80730dfe32fc7ee86f91dda1c0439d8089194e13cc0648035040232fc269814d001a32540a88501144500360b5911b13f63dac0d1800d070e0fb2044ccbf01ee015c069810526e2334c07389fd26d62fdc2748c9519ca0f0c0328105016604846588cc9047e0222090c51f08063ce2073c0e700ae334c65f83c3040203dc032810501660484094843118ee31fc11f9303213904a6082814882434dc467240e784aa015e02b8cbf081a034c0d880e7025212b48d684a70c9619bc33a88f708d248ac096814302b632540d2812082b7103406991ad11ee02cc01a81b119d232dc6428c99032631720a1d02906ca433a096c1b1102e0414059803518ae33746588c7f192633840a3823f0b4e48a47da83470a3e433c66f4129820a336c0ac8c95027232fc0d88057102e00d4090812d26e204a462d8c49189a453c27987230eee0f3a094c129227d04b60598035036233a462e8cb703263212090c3c3006a06c40908c5b155e3122090c47502d600d4090851f0fee320a090c3c327764102073c057197e0f0c0698105016600d40d88b2b16c64e1c5b28b57167a2cdc032851f0b46100c11f91b90712056459c405781a606c402b8b2b165210340af83751fae1e1c5b591ad08f219d40db8fcd2486047408d903102860d940fe40578242057c06984ad0c960b4c64a813d197e48d40968105016632c467085a700ae039c66f93711941048665f815f01a648d41698c95095a022c33a84a7235a04f408280b302d6056c59e8e81245613547e689e52486047408d81210285056e4268ce6825b00d40d8812d18b5050e23c922b20624092094c6f91dda056a069c25b030e109c65f80d3047e487a069c25b197e080421383cd006a034c21e8c83086a10ec0e9840d16c62d8412d81870ee61df47768703028608ec8098ca5048e23dc72c8469192e051c0944143a316096a069ccbf0286339401a8ce319a6109c08280d304b605260d08cda81a706ec66981b101a6052462440d381a6334a0ddccd3030e109c19781b104aa313409f887b1895061e0a18427020a02cc01a81b11962313c65a8cb7030e334c65f814b034311ac201851f00ca0f0c01b824d26060fac381877300e6151c1e84187820a02cc6588143196e100c01a8cb50a3e06c46278427197e08041e181870c62325489a93f31722327463b8773277e0f420c3c0b3037a10345f98b3d08c223da0add14f1901050e213825b197e050c0ab8105030d055e05980350472055c0e98cb51fa208ec6524157847202cc11f8241278606f20a1d333097218c2096c105016600d465a8cdd109a33aa090c3a1025a0612082c1b118b202cc07b862f0209042609b801b1f8504160598cb3020a037407b848d19a60f940be8ce6820b02cc6598ce501ee037408287db0e0647f44358c9525223202082c0f70a3e168c2a584e9020a32049b59121197d041607b85a30a3e15343258cbf08aa487c5c28cd281ef00d467140b3806a02cc67140b7814a5042059c25b017632fa026c3ff019500d601a80dd211e071c05b80dd006a3d1c1448cb302860484059804d060a2da45b2810916ad02de01a8f471966050c09080b30b6a01341828b6916ca2d5c4fb83b309aa19f457c404d81ba103401a92810c8a093c8f7852f048e013405b81d719a502de05981b118ae317c26a814318ba19f4201803525020d1c431928f1895013601a824f23de037465f92811e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e520a2c0071b6904ce0038d868263001c6fe412d800e378a095c28f000104a61428000812f025c0004127851a0002090c007077d047e0038e6e8233001c73b410985120002083c0071ce5041600382228203001c10d40ff800e087a07cc0071b31027604e80008133026400040f79dce0002079c179000103b60bf800081cf05d4000408f811e0002049c0930001025604a800081c3001c67a40a381460002065c40d0001031e00385ba8177167400040b5a0620002059c007226639f2055c00100aa07cc77340a5800e349a050c00706020c341df402980021d44014809c80e740a4000406d8e8201b435886a50d7e2c12036c06d0d5a1ae4592406d96021a7c581404d8bba405a020c001081a11dc020400f880619f426a93a0800f001c036807301423b4c76d80ab1c56003c006802b009a015a050c00d001e001c036802b015602ec74f80b31d2e381c02bc13d00ad01b60368001014a4c12036c001000e003c05293530b72028405a80bb1db60004006800f082212bc036847727d201043c0942a80db0ffc006800f0176012c01580ab1c3e01b499982f921fa1be437e86ff0be21dfc3788f29253e2e7c18b8ec90c323b7426d841b21a211bc78040b58002001c05293530142000400780a526a63a74006804b078a16e4015806501563a7c7508e070a3e0ffc09e80cb00da3a4437e80c70de243ec6dd40a19d0e3adc05d800e80df4e1c000400f80020284000800f081a19546a1400f800202940079306809b147400080a5081a02ac13e8f05013a00740299323046d003e05a80ab0b66003c0268d2d0786351428f84030cfa343426a8069109501362dc80b51a8d003e05a8d3f000201342d985b901d2167c05a853b014a1034140800d085a431c0aa8477041e3f1428e8041069e0c6400782bb059608648fa83331cbe006c009845901e64cb43a6864b24d64fec3fd8d2e801f00042dc85b3009a0294107840d0502055407490c708ee3f1418c8001081a11dc020845d08b24cb481d800f00dd013605a8d37016a03842d980ab1a8a3434698851f00d20f1402640e18b72351a06ec0e10001036e181911e81b300042418179074604247a440d38f221b0406986b90d622bea069c6c115fa1afc58f40cf8056084a060c69d0f9102de00090491a5502d605080008167000428e80b6816304e49088632815f0cfc1a0846681570004052840d1e0a0074a1740a99a7e3ac48ca8dd28113000424380f88107351c766933b1d4101ce8f6800080df0de41a2406782fa000202cc0010146090c00080a1002201cc027800d00b244cc03740598002013c00880a328c214045b790e7043e0464863805901160034039841112962534041808522422034491825100ce01f44a180170a8e08d44aa83f70d8a078432e40859d3a454c6eb4083800210440bf8399126e06544a340739d220f0c0278ec91b9a38747548117224204ec03480af1e4a003411787730ef2044c025808280df36c473790751bf5019e000801128c2022c863841106ce0d641b1807d0026005c944809b048608b414292bd0b76091c31184c10db10166182811f0885013e9538000808f247448c82a7122500e600080a31dd500ce28580008013000423b84111f8a022c21685390a6e4f94331866f06f9001e0b98000800708fc2bd400180b2013c0018047000200e40764001800215b400340038002002403386510a76000c06d80d9006608fc2d3918f09d24dac0f3403980721932004c009038e011a027c04f000500260018009009f0a4c8b481ed009d002606d80330012013c00680031e362ba408b40098002000c006820101b61fa40198107022e052c8d0823f21fa4ccc37e83e309d2109c37882050c32043c9c440018012000402381bf00050006004807300020164001800d040201bc37e80db0de21fa408393a5022d000602c823f048203b401980c1000101ce004805900060b4c21e856d0a3e48d42e98787048a161432582011f7208fc06c81830302049c3048e8080b3000c46e804e807b23940c588d90332066c4d3400380060024006813122a6036a001c13100e6036c0068003010a016402781130116041c0ae803d0c320d54377849302e1021600680ed010a016402740858916092402340738072013c02c800c8007102423b82db000501668ca810680af4de484140038006001c00488bb008d000e0768003009e03640768003009e001c0068107001200cc8ca8477026604c2003c057009e001c0f640498efe40ac1e4925e800f03b4039851f00ae013c006802b1f8e08fc2d18fb90e021bf4329864f099a1d2c39d86f10e32152c07b80491f664aec10584ed055609cc06780590392001c7e0405980560c740a580b30eb6034c3a787b125f610ac058802c809301cc07685a300ae013c11f851f001a3f1c38084cd0a9613a437c8eed0fc60a4c0428089016a016426d8117009e00347e38701047e168c3a580f70a3e13342a584e90dfa1bc43f1802b1f72194432782930916052c05480ab04d64b24156857d075a1a0440c87330222012402e40b5809e0a4c245860d0c1e05142be826b0152052c055d36304964dac492405981da015c0428293009e0034039823f0a3e168c7e387010df23bb4044874b01ee13342a586ff1fba1bf40158fb90e060194073846d205602ac15882ad041a) (ReplayFast.packedGroup 6 0x3832043cd9b1bca391c72080871c91070e0e981c3037e36ea0e9c00d002200bc0e18b3b0b5a22ec02083ef0b6a211423e81471d423a5c08f83b305da13548f38e0a83870044017800d1676010423e81c3028e16b445d85b5227e1be477687010e960fbc42284690b3e074c0a381eb1dae38941d9900b25760d1c44e41eba29e38b4717867d09aa28aa0e9c1cd02ea05dc043817c8387070c0df815a83870034008802f1676010423e847908f603a408586770f0e189427e84ad226613a421387d9045e4bc2020cb3b01d2042c115402f801a34c459d85b5019616b42cf804b1a8e35140df8cfd21f61bb43bf8b9f088a01044228d3f09aa00bc9f541b39396273415389b4835b07cc08241a583b604820c5cddb1a8e465475d405983b60162059c50101fe02cc4a6418785563f04135804501ed06062d6819e82ff42b408b4179840a043c927417380aa04a407b4171836604c2055c0ab020905be17e8307024105a601b8eff25160f3a0b2c1f7068204120aec22b045a161c06341578cae4d3c0d6911082ab26ec4dc82a7136504fe0c186388113052c044401fa826007a01dc13f0075054e04593e4829b10241ae414982960532062c0c5023d01ee03d88448003102400041458d86309206cc0d91ee504ce0c181fe82630154101412d8196106205dc1830175035620480d4824b10247e24123824e407a083c0a300f903be05081ed034102e603983570435016619c812080af005c8f1400780ae001c26c8058814b117c23280ee80f70354000405780ae029202cc05902b5015e02c815b020e015c245811f00b2012c03d8175027a495417c933321fa1be437e85f11dda1dfc3788eff0c3203e419581110f362e7c1eb83db07c2183c0f587bb0f8e1f3c3ca872f086605a420e812480f70b4c02bc1070246046408391a30dfa1bc477f82050296001c02c80cb0172231c0e6400780ae05c403d8007020e048e08c811f23461bf437886191dfe052c87e9333084e043c10284e923461bf43bb93890465001e02b8059000d01ee02b805900f6001e003815c8113468c37f8f290df20194332931080f7041c09181710296047c0b890fd0096047c03d8171227e1be43bf8089173e0f5c1ed83fd0a1205f48af8176811301ec0b884e90b6a13fc08f9333084e44fc37e86f10c32043c917844508ce188404482588247015c08c407b80ae046403d820502e2468c37e86f11dfe041a03dc17100ae01ec0838eff0dde1bec8d1811881c314bc60c408987ee430c86c407b820e05c402b80e1029601ec04484ff02e6074c289872513f903860e6817100ae016408c80b9823e4ccc214913f0dfa1bc430c832b0dfe3ca47ee90fd0be213a437c804b024614ec0328031078611bc08884d70a26062c0b781170dc2081c27787b10b861cc405c83af02d2068a02bc10700b2047c018804b02621bbc3c0805d00be043c0888171040a0384169820501c210f49b98477040a038408f922f026613a402b921f266608e40e18139027a42c4096413388f20fdc08f84ff21fa04e407884ad111e198a02bc11f0096122c01885f102fa0ff493c83d703d649643c987c509b605d47c5818700ae149c30840f99dda17c40a940e18096047c24580a301c205240a28133043e495499990fd0df2109c27485f11dda03e423b815702a70ff488789fb07ae137431a861081f3028c070811f094e12941bd83790cee07740c087e901f105160aa811f019613fc23e88f7028a1df4381913f027212a4253860102c9051606588f70a3a11f408f80650292122c1e192090b9a49d42f886f902a61e6c25c8b9f0289054e2f8804b07fa49e41eb873d09b611cc3084131823e028c02c86fb0262038492a8153026504c63ba86fb023e00c4169817124aa44fc91b92090b9a04e411c842709d23c2479681310fd204b20b8c0a30149016602c81a5020e05c40bf80a3046905c60648179232a00e40b8417f834a05f412088bb02fd09060d2810702fa05b428e93050b3e4654052811f00623f8c5d98239255d069608381a5046b46540524233823e045c792817e834b08cc02590fb0dde1c848a781a502e908ce08c8059820e416c08f403980720162118c51f00ad08b6297822a8237100c3ae40b5823a046c05a407580ea1b3a040c0a304190006040800082cf059c000422b848e0002038c071000105b621680008287050c0004007800e05b210ac215000108a60038642844f09fc0004223800e3dda10fc0070b05086e86780008433166400042178c0a0002109c6cb000108467f08000841f4dc400041df83be000203dc00700f5083612180008047001c011420b89960002100cf67000107be817800083db001c2ab41e79a3e00020f0cd2b0001076e1cc800083af001c2ae41d3800e45aa0e6c0071d01072e8c88000839340240004103820600020ded467000106eea30800083632e9c00041ab9f620002086c10d000106a67e18000834b08ac00041a1a57a00020cfc785000106663b8800083272014000409b813600020c5c00717e9061e0038bf0813f027c00040918122000202ac0550001014e02980008307104c0004181800e36ca0bfc0071cf905f60038e7a82f3001c73a4177800e39fa0bac0071bf505ce0038bea82e3001c691415d800e36b20adc0071b61055e0038dae82ab001c5cb4149800e)) (q (ReplayFast.packedGroup 6 0xc3c18882ff034100be02680090196000411c803d00521a649478a3b0066079433c85ff0c060774063802e809b00240008239007a1a647a483b3005208440658a3b00c2058c4038929009a01641b69281280a0772030c009005228ec065869926ea4dac02c8f79259e1a8a026c36706b624a2014c009000208e40658699007a00a4083807f00220b24009803f06e6240c0f280391fca122407b869902ba1af2014c00d000e00a425980008053002469b817d001a135c07f91331295003e4008756800300a4007800d000e018404580cb0d3200041b781db014201bc02c835706e20274128911100ee01340d88157285244cc39b8766809b1a6402080091ec62c42000c029001e018434c804d00020dec3fd845f08ca03c2026c69900460106065804c8053018434c87eb06d20ddc0658699009a0702000c0cb000201ea007c00f01961a640148061001a092c02080af01961a640e080590ece02ce8998006815f1a64065809d0082008c34c80cb001e00a204ec33d0349003e004804100c209440658699001e066440387f5125a069419e87ec8083002403082510d320dc41bd809d0332201c494892d0d5a1afc49a89310082051204ec00901960b2434c806106e201ec096855f03ca0dec3538009031d00061b28637000101ee97386d10139008e011897d12f61a7c4b940238046265c35c898a80471a8435689888003008c0004071801204e415f406b868202aa030c06101961a64026c029019601ec346812d069e1634260809c8083032c88c807a807b01cc00e81aa804701c40d5400f844e00260048023009a1a6400780cb1089003e011804d0d32003c063806b0116013434c803d00820dc41ad806f07f62daa037c30506220482020c06b007a02bc096804d0d32028430e81ed037605f40208009001a4f7c3c380512566009403740af809a1a6428d844f095900f6035817d0082002402686990dd2018c22f84651eaa129c18182ff08fa061401e406b8012008c0268699001e05840ac815f00d607b41b9836f2566031c037c17d0082022c0658009009a0034096806f0d5602a626a80a880df013434c8613067a03bc4ff801d013d01ae037817d0082013403586e90c2602bc031c06301821ae43568b22815f022c06584a3164d01be04580cb0012008c0268699001e17442eb85db08f210d4061815306e605641bc837b01d201bc2128021034202bc3df80c702fa0104026800d0f3244cc54a86ad14f101be026806b08b61ba2036ca9515121ab4428406b8046013434c800f018d018e0608aff0d3e2bf2020c023009a003c020400980460022020c5a70b4a3b6a011c081001a060c02686990a6a05b404380630972010405d806d02ca01d44798469041e1e1c89980230452056c898817480c723cc23c806f0116050c0db866280c325844b486a50d5a1a7c4b2895b0a36259a026c04d0146018c08f806b016601840858dbb1a5a3a5c11f8ff72582381a085c0631d410186059806b00c20134051806305a600346968e971c0e00ac10782311d3d02ce031800f1d3901ae23b812502da022c0318ea1115a10fc004406180c6003c74e80b3001a018c08f91331f8e1bf4378806b001a044c03040b380c601340518d2c80d7018c7508bb11b75013603187f11a5a02cc169806b001e0034031812d1d3a167c08f8fc7047e1c0437c86fd0e961bc40c382051d42381c3ee804d1d3e3a5c28f93788167003403180b301f336ec8ca8e868167018c3f88d2c80d7003c00680631d3a1fc408f91330a0203fc4a68871157600ac7e38bb1208a017c030804b0da9018e006800700c601ac08581d280c702cc09d800f01f206fc09d800d000e04a405980f925821b1c03140b382760034003818b001e003402780a302162aec059413b801a001c07c92ad05a62ec40a38177027a38ba094c0f9027a04ec094406380c604a20dfd2c127a233fc09d8d0e828f003c6a58147027a377c1698e3281f303e40df81d3001a003c0e191951bad074e0078d4301461fc20dfc0f9176206fa0e1c00f1d6d06fe0078edc81f305f40df8177001a03e40be913f0dfa1bc40df843d1d763c6c30c8117021e43d20dfcbb101f105f6003800c81f3003400380f925820034085818a81f303e4094806302ef042c6a34063801a044c018810b1a1a34c430c86ef00c61c8498b914f084e510c69f412999fa042e007800d009e028c899850101fe216a07cc10b1b22376c006913f0dfa1ddc37c877f0062122c5d08dc500960f3487e80f9084e510c6e9410b801a4654709800d232a44fc37e8719047e00c47fb9317084e3aeca218eb0809b0034015816d08ee1474021800d1f921c04266854b1f7213a4325804c81d30c4c18a8301061a04a406e40878ea23d640c9404183da02e4959801d03dd00be02c86bc801f2cec2da800f0c2a184c18883051676048420b881c801f010459d847908f603a4085862503862cec2da80870b3e16b4008802f1176010423e800d094604e489f87010e961be43c480e908f611e40bb825301fe4d7c2748117001e44cc95d8739033a299a0bbc23926be4a3408b823b001f07340ba8177001e05f2043c0410386003459d85b508fa11e423d80e9021606fc008802f023e04e445d8b3b0b5a03a42cf86252266021c11d876b0e021be43a58eed05620ecc76b8dc1229e) (ReplayFast.packedGroup 6 0x3c34c80010c0600ba000c009006a007400c801b001e000434c91cf26d628ec0d7820f03ca078c00a803d00b249f49b1834d07ee024c09b403d801e1a647b981a91e9100d600480190036003c34c85ff005f28ec33c401d8032014c34c800f00360db41b880cb003a1c7c8e781dd056e027a00ec001001e0d6c1b8801b01263fb200cc01b001e206c00e801b04ca003c34c802f02821fe4007855b00321ba2017c01b04ca000411683f7082e159200cc08b0196003c34c86151ee63d2401780290032401200ec01b04ca1a642d688f30a523c5c045921d08fe04fa00dc01d007a0604007803d003605f400680ff226600fc01a837b076627ba01ac00f007a00fc004801d003600f40078699024618f41b381e51431007601e817d024e006c01e800f01fe007401a803f86e20d6c091401d807a1a6400781830582013400e8142806b1e5c1bd836702450086031806b0a21006e0048001014600f40068183001e1a6409c803f06e20d94030806d11e614a401a8421043a01bc010804d000e006c009808f01fe04bc0204021801200f4007803f06ca018403688f3006a1084294821d0ce6487404586610bc201bc2b081390d324b9c2c8810d09ce0a2c010805680df002409c80010146288404993011ec500d60048061007a01b4479921d007e003c2b086730a520d941bb80010146022c0378071144204cc09586330272022c01a4071801223cc09c8183001e1a6402692e70b220bac2f7880727fa139a037c0090272028c00d8013011e04bc409406d80120184007803f06ca0ddc09c80010146022c01e81830d32240c0298143024e067c010801d002e1cac02680f500e10186004800f007e0ddc34c80010272028c01e81830b5a08840a193fd0c6500fe0048001014600f40c1800f0d3200fc2d6806d0442180c0308122807f002400080a3011600f4007869900de240c0298123069a067c1b0872b007d01be0b3803c80db00240c1800f0d3216b4320406b854e0ed2031ca6b14c60a7c5324061869a00fe0048139100e4ff40a1403d801a03fc01f8001082e001c899803d00da003a02cc0090002028c0b188071431014e004800f0d32191a01fc00f0d3218dc1d18ded1ff600fa020c00906ee0dec2af879701a2201a01fc0090002185400786991ee63d2418381a90146001c009801b0c6e37b426880d901fe00fc1bb837b0082240c39580f5100e105c3cb40418ce615642fd85e0807f1a640078f49061a3dcc0d48615061e0c1c17f801d034100ce09a8efe801f1a64019806f0142003c19c81ed02de01ac080402f908a06a401740338196003c34c8063006603fc014820f005d00a618682ff0209003e007802900c6034a007c0090052000401f800d014601040be805304161324007845922663d8c3a1836f06d6058c949845d24b9014e34c839d019600fc029802e8083000420b80e1007e0104029c1ef003a02e2028d1a30dfa1ddc067802b085242b404483ce8083003400380090d324e9c00080a3005201442d385a51db23a8c6a48ecf109a052c0208e3102a21d0a028c699018e00340148699274e014400080a322661aac9ba80a8807f003434c8223067600a4029806100e6018c34c839b0002025402c86b50d3e1ac45908079007d016634c822306620004049807515d62c7c14e805880eb0eac35d8aef06423dbc0a740738002024c0398ae1082e01d458a40738002024c0398adf01ae01d614e800680e700043578073082e1aaa039c6af0c161a6411183310676018418d839b00020254049807900e62bb456e82d5052a07a4561836f06ae28b457880cd01d60e3497984c30e9e363458740738d320d3a030c00100c227444e786af082e2732030c39b0002025434c806113b21aec35289d713b601e41a7406180021ad4358841713a9014e34c839b0052003c03c8001012a00fe1158535005d00a600080cb0d32014c19e81d70052088c4ff8397013e064c01f40538002105c004807b00ea07bc00e807300a6064c09385350002003403080070116032c309821904020d0c19b834d06c61e5c03b81e680f701d403080cb0d32018c01983a308b60b14017858b1bda40040d4407580c200040768075082e032c34c802f006501d6030800d000e14d4006832d041e44cc260807480c3032c34c8061010e000420b819e80c31a64000806100521a5420b803280c3018c030406b835e092c0d04063882e0002030c69900c6067c03040639eb20ea40c985c680c30184019c03300c5018608482ff01961a64111803f013d016600484d70231013610b8079013d01066ee8ed91d462afc6a4403f8002003400386990f3e1fac2fc9113226600f420b8a9515261a7c544403d8002003400380a30b4a045c74f8d45215a3ae2019c59f0d520302017c0eb01aa1a42014c33d0241008e0048107007e00e2000c02900021a64020800d000e03fc89987670d32010401480cb013a008a000c02f000208e401480cb0d3200cc02081c1034a01644124033805e000411c869900d61fac0ee402f80521a64020802301961a64017805901961a6400082391fd60cc40d2402f8d32010400681d50012000411c8211008600bc19d833d03b20054003803d00521a643b382a30fc202c406385510fce2c42017c0cb0d320692014c08b000208e40b98029035e00cc017817c8067))) (q (q (ReplayFast.packedGroup 6 0xbc01a8e9d1d6e350c01881150c3100d600680351a5a351469883c30a3e4cfc30c83ff1a1a0e4c3774035801a00ac8d086fd0de200d474f86191d7100d637e86f1001a00ac00184e926d644cc890805b00963a1a017cd3f1daa3b4c00184e926d6237a016c417002d00a67548bcd208a1862010c46b0a3e100c032802b23421be4381902b049a3a1a00fc0091d3a30ec7648c371d6e01446a140198032067400b841712da02ac4734019821e00141d5862300320bbc1a240198c460ccc00b8005033a032420b8020802f001400680c90756001c00b811d0c461b7c00f829f00520064199802d033a2b7c01e8ad4805b270c01e89bc805300140068007003e0a9c15283ab002e188c36f811d27e20324014802d0336065401a802f13360dec0aa402f866600f40174035935e024c48f402f934a024c48b402d8052001408e82ff019200bc4e78333007a271a014c2ff000a03240ce8191005e0ccc010809314be00f45294021930e00f44b8401f800a005c08e801f004206740c880368043273448e8195012626b200fc3ab002e188c36f8005023a003400380c900320104199819d139200f44ea4017800a003400383ab27e2022c0658017004206b401a86dd02ca00a408280ff00aa0c4c0f8865701ba12bc016801f052e119401f819d032e2b0c1bd8a24807f00fc4e6819b134100fe06f837b1375007e56e819b033a007a016c1b9075a0ec406482a5053e011c0cd819d009200b401f80df136d00b614f81b9075a0ec4064837703a20134173802d01be26f2026c0010e9e1d5440a87b70d061a042d1856f0b7e16f427a8ae48093284406f89c4808f00045718aa115b60ddc2b7875315a900d60028021035a005c006800701921b0c01a8047054a0a7c0248adf154200f41bb8ad480930014064819d06f62a944db803d01ca2a72023c005019200d4020819d06f6011c14b8ae7138200f40728ad6808f032456789bb007a0394555404196262b7401e829715da0ddc5614035806a0ddc01f804103362b7414b8ac28083283414b8a02807f0a9414f89f903362a8201ac035053e00b401e8adf0336283a01ac035007a2bb40cd8a12807b000419181b901fd00d6519819b162500b656a819b140d008600b8005001a001c1d593f10116008436e8019074e00bc0cd8195033a00b401e8093012e00d4023403d83360654016800501160eac46d803f012200d606f81f9222100b61d588090126279c15389dc8033003400383ab0031008600b800d000e0eac01a8019805a066c3cb837b00420a8400c4035801a001c1d58041007a06740c880348083003400383ab27e20104084802e8083024c002800d000e0eac9f8808b016a00fe0ce81950081005e0068007002e06b41d586db074e1b7c9f8800501160ec4017819b032a067401e8091012600fc020c9ad054e268a01fc0010192444423181f9064e037c4f189df13d212442e0403d88ca011a017c02f006b00d41538037930a024c52e40359486024c4a5402f800a022c1d58191031a06cc888805503f2037c4f982a71449005e1d586db001a001c00b83a9005207140ca802d805a0a9c14f8a72805b2b7414d8a88802f003400383ab27e2001404580cb03c2005c14b82a1054a25bc00c8add011e04140cd819d03e2007e50680df1381005e065808b07564fc40f086df0c421b6c0028017020a03fc02a81f10cae2234260800501fe010c01380bf0116053200bc02d07561b7c31086db27e200140458017273a1a1c0ef85e1036a04c200bc3ab005a032c04593f1002e05c405b40178196022c1d593f103c200149cf800d000e008436f888d030a007c00b80a4803f0eac36f862127e200140459227003e0fdc0619012805b032c04583ab27e2078400680070dbe1b6c002816509ca20a40478035273e00b407d831301ce010c28c91330b1e00640178020806b0eac36f816509ca188436d93f1000a022c9ce868701e6178427181fd005f00340dd8009000e0eac11b83631ec61e5a016c3ab27e2022c06581e109ca001406e91fb23ad006614b82a514e90016002800d003203e469640058012006400680050c6600b40178009006a37348ca8ea8806b16d48a990fd1b8a13a433680330ad60994059402f80120064319800d005a44fc37e87770de21be43bf8065006200bc0ad8dcd174a2e846eb83b1075a00746e28619009600cc08882090e5e1f3c3d183cf079a038c02484eb0a1e0f6a017c009001a00b48ca91531d5100b60048019001a33f48a98d36803b2afc5d28ba100a2371200dc0091d210066004800d0196028c01c8007009e05cc1288fe5020e004c0de809901b64f040809133122606744a54005801a00240008005018a0f0c0e680191a063744051803904a2013c0088ed71b4e377c106846b047a13cc6f08827023500660048001000a031400c80391a7a416c69a4019800207340028113019600540518251009e01f47f281730026084c181810302022454150944e802b00046a34005800203140e683ad076200dc00a814b23f21bf43788719001a0014005c0011bb500162188113000a00b41509172800b00040e691f90dfa1c64378814b006e4c9c2188f9102264654005802d0772001405685f300b60ba4104874f18461d6a00ac0090002374466991951d5d003e75080018036092c00480190036) (ReplayFast.packedGroup 5 0x5e00380011f8e1bf43bb803100360f3c00b8ed4804b001c0008011004a012c0139385022e013c82d818919f9009e0128d45000e00040278334804b3ae400380011a62013c0464009800e00040048fc70dfa1ddc0128031112e0002012c0670012009400380011f8e1bf43bb86f1002200b400380011f8e1c043a5823f1d72168c9d48046804b001c00080091f8e1c043a5823f0022009475c8dc50b4610c401d80492812384a012c0112156006c6ec4009804a23740044025800e00040088f1b22a633f4086802b004a010c0e481cb01e605ec05e8b73088a01740d780270a2e01142138d3103f63512015c007000244cc890822f1a2d00960008025088a083c015851f1a8900ae1e180111a62351468683ff110e2e7a012c025232e089404987dc804b010c01883c3000200446988d451a1a012c28f83ff00d211c43c786f700be0bcc10280251fd5005e00380011f8e1be411f8065002e004200dc00700023f1c38084cd0022147c0fa8e62802300f400d800700023c6c008802f022e08fc8ca805305e60062008c04f022d000601581c7001e004400a805b002200ac00f90ad009a01ac08b800109d2018a008c01100550006000818a8013002401c4005800a03f2035c0010012020a031c08b04290186065821280bb032c045820080b700040e640598196040a02bc0052575015600281a280a700246e64051800a069a026c0011885012600282ac808f00141584041800234d201fc0011c9d00f60048ea8806f000468e4035800234ba017c0091a6d00ae004802b1d6e001c74e804b217a045c764919523f2375c37e86f10eee00b6179802c805700247648d43014613640424029800a03fc8998946803348dc37e87770de200ac30c83e3079a05e486e4017829214fc9884005800a005c46e80150002001400b801905e60034015802923421bf43788777003e3a84016c02b00660f3c30c8179079900a60048001002e3b3200cc001002e3a8408b80010032003400b81cd215a3aea00fc0011d7500660008005002e23746a34017800a005c2da801f003223746a140198012005c2da801f1d923a74002800d000e0064135859f23f21bf437887770e5a0034179824b02d23ada00fc01904d600140068017000e167c00f823f1f8e1c043a582ab275244ca00fc005002e105c006800709b234b46988f1b0096062408b40198012001400680170b6216d400380cb003200b404d804509b200a400f802f1a5a34dc6a283c30062134c235851f0806017441b9170805f00240158fc70dfa1bc402d829b12da134c00d86191d5100a6004800d000e00bc69b8e9100523b22017c00d000e)) (q (ReplayFast.packedGroup 3 0x164a278dba8007000c0048d2c8007001c0008fc70e021d2c00480111d0e005c74f85a30006029c02b84e9000a045c9b58dba802f019c00380011f8e1be43bf8065001200447438e97078a012c1fe930326223a7c28e85b1024e3c3c28483d88013002400b8081003634c4000800720d2083c08b401b8062001c000801100ca3f1c37c86fd0de21ddc00d90ad215600cc1e783cd022e0824214801d005a374a00ec3c30062012c0e7877f000200441fe9311070249e200dc00700023f1c37f8fdd002214ec758814b003a134c0288055021e05ac709934f02a214048908a22802f00240088001004a005c75880211d71) (q (ReplayFast.packedGroup 2 0x140bf4009800a000c0038001001200dc01a9069008100260028003000e028c1288fe50046041c009806103da00a2002c005002a002400180112156002a00ac003001d002617980070002001411f8003003e00640074005809e0054001c003009e03fc0039133014600241288fe511ba008c083801300c2) (ReplayFast.packedGroup 0 0x1a000c00780010012001400180070fd200fa003c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28852 : (runProg 6 (evenMask 217) (s28852,get4 s28852 0) p28852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h100 h102 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z5095 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),(R Z6550 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2978 121),(R (R Z7353 u98 98) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4284,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1180,Z5384,Z1180,Z1180⟩,⟨(R u101 Z2316 101),(R (R (R Z6760 u52 52) u68 68) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,(R (R Z7684 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u27 Z531 27),Z4696,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z5750,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6915,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3378⟩,⟨⟨(R Z771 u80 80),(R Z4874 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1549 94),Z6115,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2830,(R (R Z7168 u52 52) u116 116),Z2830,Z2830⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z5161,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u121 Z2096 121),(R Z6598 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u108 Z3090 108),Z7386,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z382,Z4388,Z382,Z382⟩,⟨Z1212,(R Z5424 u112 112),Z1212,Z1212⟩,⟨(R Z2355 u38 38),(R Z6801 u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3268,(R (R (R Z7765 u52 52) u98 98) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z618,(R Z4751 u8 8),Z618,Z618⟩,⟨(R u27 Z1397 27),Z5870,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2706 37),(R Z6973 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3443⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4917,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1591 91),(R (R Z6217 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2861,(R (R Z7211 u52 52) u116 116),Z2861,Z2861⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4036 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨Z2162,(R (R Z6698 u52 52) u116 116),Z2162,Z2162⟩,⟨(R u121 Z3143 121),(R Z7526 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4496,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1240,(R Z5488 u112 112),Z1240,Z1240⟩,⟨Z2424,(R (R Z6845 u68 68) u98 98),Z2424,Z2424⟩,⟨Z3284,(R (R Z7833 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨Z676,(R Z4783 u8 8),Z676,Z676⟩,⟨(R u91 Z1429 91),(R (R Z5990 u68 68) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2764,Z7029,Z2764,Z2764⟩,Z3509⟩,⟨⟨Z894,Z4975,Z894,Z894⟩,⟨Z1659,(R (R Z6278 u52 52) u116 116),Z1659,Z1659⟩,⟨(R u57 Z2924 57),(R Z7256 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4140,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1137,(R Z5297 u112 112),Z1137,Z1137⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z6731 u68 68),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,⟨(R u94 Z3193 94),(R (R Z7562 u52 52) u116 116),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z488,Z4616,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5570 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2516 121),(R Z6877 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨(R u94 Z717 94),(R (R Z4806 u8 8) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1533 94),(R Z6018 u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2797,(R (R Z7064 u52 52) u116 116),Z2797,Z2797⟩,Z3577⟩,⟨⟨Z933,Z5062,Z933,Z933⟩,⟨(R u37 Z1879 37),Z6398,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2945 121),Z7292,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z995,Z5104,Z995,Z995⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6555 u52 52) u98 98) u116 116),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2982 121),(R Z7359 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4304,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1188 85),(R Z5399 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2325,(R Z6765 u68 68),Z2325,Z2325⟩,⟨Z3245,(R (R Z7738 u98 98) u99 99),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z555 91),Z4716,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z5799 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2594,Z6926,Z2594,Z2594⟩,Z3385⟩,⟨⟨(R Z775 u80 80),(R (R Z4887 u8 8) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1558 27),(R (R Z6155 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2839,(R Z7178 u98 98),Z2839,Z2839⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z3992 u8 8),Z35,Z35⟩,⟨(R u85 Z1073 85),(R Z5176 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2122,(R (R Z6658 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z3106 57),Z7390,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4408,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R Z1222 u8 8),(R Z5436 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6805 u68 68),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3272,(R (R (R Z7783 u52 52) u99 99) u116 116),Z3272,Z3272⟩⟩,⟨⟨Z643,(R Z4757 u8 8),Z643,Z643⟩,⟨(R u27 Z1401 27),(R Z5954 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2729 101),(R (R Z6992 u98 98) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3449⟩,⟨⟨Z830,(R Z4930 u112 112),Z830,Z830⟩,⟨(R u91 Z1598 91),Z6229,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7228 u98 98),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1125 85),(R Z5215 u112 112),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2188,(R Z6714 u68 68),Z2188,Z2188⟩,⟨Z3155,(R Z7530 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨Z1244,Z5496,Z1244,Z1244⟩,⟨(R Z2431 u112 112),(R (R Z6851 u68 68) u99 99),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3295,(R (R Z7837 u52 52) u116 116),Z3295,Z3295⟩⟩,⟨⟨(R u16 Z684 16),(R Z4791 u8 8),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6005 u68 68),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2774 u38 38),Z7034,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3547⟩,⟨⟨Z904,Z4987,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6378,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2932 121),(R Z7264 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4168,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 Z1141 94),Z5321,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2276,(R Z6743 u68 68),Z2276,Z2276⟩,⟨(R u94 Z3197 94),(R (R Z7643 u98 98) u99 99),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z501,Z4644,Z501,Z501⟩,⟨(R Z1329 u30 30),Z5582,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2541,(R Z6881 u68 68),Z2541,Z2541⟩,Z3339⟩,⟨⟨(R u16 Z727 16),(R Z4812 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1537 94),(R Z6028 u68 68),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2804 u102 102),(R (R Z7091 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3593⟩,⟨⟨(R u27 Z941 27),Z5071,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6469,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2950 57),Z7314,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1012 u52 52),Z5114,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1999 101),(R Z6562 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7365 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z332,Z4328,Z332,Z332⟩,⟨Z1199,Z5412,Z1199,Z1199⟩,⟨Z2341,(R Z6773 u68 68),Z2341,Z2341⟩,⟨Z3259,(R (R (R Z7755 u52 52) u98 98) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z570 16),Z4732,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1389 91),(R Z5841 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2618 u52 52),Z6930,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3403⟩,⟨⟨(R u16 Z783 16),(R Z4900 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1570 27),Z6177,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2850,(R (R Z7184 u52 52) u116 116),Z2850,Z2850⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5186,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2135,(R (R Z6673 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z3117 57),Z7395,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u1 Z415 1),Z4436,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1227 u8 8),Z5448,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2388,(R Z6824 u68 68),Z2388,Z2388⟩,⟨Z3276,(R (R (R Z7787 u52 52) u99 99) u116 116),Z3276,Z3276⟩⟩,⟨⟨(R Z666 u69 69),(R Z4765 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5961 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2738 101),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3479⟩,⟨⟨(R u65 Z866 65),Z4936,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1623 16),Z6239,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u104 Z2893 104),(R (R Z7234 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4096 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5231,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u108 Z2197 108),(R (R Z6721 u68 68) u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3172,Z7552,Z3172,Z3172⟩⟩,⟨⟨Z475,Z4548,Z475,Z475⟩,⟨Z1248,Z5504,Z1248,Z1248⟩,⟨Z2438,(R Z6869 u68 68),Z2438,Z2438⟩,⟨Z3303,Z7841,Z3303,Z3303⟩⟩,⟨⟨(R u94 Z703 94),(R Z4795 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1483 94),(R Z6009 u68 68),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2780,Z7048,Z2780,Z2780⟩,Z3564⟩,⟨⟨Z922,(R Z5040 u112 112),Z922,Z922⟩,⟨(R Z1737 u38 38),Z6382,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2937 121),Z7282,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4188,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,Z5326,Z1156,Z1156⟩,⟨(R u37 Z2285 37),(R Z6747 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3201,(R Z7650 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z508,(R Z4664 u112 112),Z508,Z508⟩,⟨Z1347,(R Z5689 u112 112),Z1347,Z1347⟩,⟨Z2558,Z6901,Z2558,Z2558⟩,Z3353⟩,⟨⟨(R u16 Z733 16),(R (R Z4831 u8 8) u112 112),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u94 Z1541 94),(R (R Z6086 u52 52) u116 116),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2813,(R Z7139 u99 99),Z2813,Z2813⟩,Z3620⟩,⟨⟨(R u91 Z964 91),Z5079,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),(R (R Z6477 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2954 57),Z7319,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z5145,Z1026,Z1026⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R (R Z6585 u52 52) u99 99) u116 116),(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7369 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4356,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1205,Z5416,Z1205,Z1205⟩,⟨(R Z2350 u38 38),(R Z6777 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3264,(R Z7760 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z589 u44 44),(R Z4740 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1393 91),(R Z5850 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6953,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3415⟩,⟨⟨(R u16 Z790 16),Z4904,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1584 91),(R Z6197 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2856,Z7203,Z2856,Z2856⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4023 u8 8) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5190,Z1095,Z1095⟩,⟨Z2150,(R (R Z6690 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u121 Z3136 121),Z7506,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z429,Z4460,Z429,Z429⟩,⟨Z1233,Z5479,Z1233,Z1233⟩,⟨Z2401,(R (R (R Z6839 u68 68) u98 98) u99 99),Z2401,Z2401⟩,⟨Z3280,(R (R (R Z7792 u52 52) u99 99) u116 116),Z3280,Z3280⟩⟩,⟨⟨Z671,(R Z4773 u8 8),Z671,Z671⟩,⟨(R u91 Z1425 91),(R Z5968 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7024,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3491⟩,⟨⟨Z883,Z4955,Z883,Z883⟩,⟨(R u94 Z1636 94),Z6269,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u104 Z2905 104),(R Z7251 u98 98),(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3757⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,⟨Z1133,(R Z5292 u112 112),Z1133,Z1133⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R (R Z6727 u52 52) u68 68) u116 116),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,⟨Z3186,(R (R Z7557 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z482,Z4600,Z482,Z482⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5535 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2488,(R Z6873 u68 68),Z2488,Z2488⟩,⟨(R Z3313 u112 112),Z7846,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4801 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1529 94),(R (R (R Z6013 u52 52) u68 68) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2788,Z7054,Z2788,Z2788⟩,Z3570⟩,⟨⟨Z929,Z5054,Z929,Z929⟩,⟨(R Z1788 u36 36),(R (R Z6387 u52 52) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2941 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3816⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4256,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1175 85),Z5369,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2307 101),(R (R Z6754 u68 68) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3205,Z7676,Z3205,Z3205⟩⟩,⟨⟨(R u27 Z515 27),Z4680,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1364 27),(R Z5737 u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2574,(R Z6908 u99 99),Z2574,Z2574⟩,Z3372⟩,⟨⟨Z765,(R Z4856 u8 8),Z765,Z765⟩,⟨(R u94 Z1545 94),Z6100,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2824,Z7162,Z2824,Z2824⟩,Z3637⟩,⟨⟨(R u91 Z973 91),Z5088,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6533 u98 98) u99 99),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2974 121),Z7338,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z5098,Z985,Z985⟩,⟨(R u37 Z1972 37),(R Z6552 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2979 121),(R Z7356 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z300,(R Z4288 u112 112),Z300,Z300⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨(R u101 Z2317 101),(R Z6761 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3236,(R (R Z7735 u98 98) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z544 91),Z4704,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z5751,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6916,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3380⟩,⟨⟨(R Z772 u80 80),(R (R Z4883 u8 8) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1550 94),(R Z6130 u98 98),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2831,(R (R Z7169 u52 52) u116 116),Z2831,Z2831⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3985 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z5172 u112 112),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u121 Z2109 121),(R Z6599 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u108 Z3097 108),Z7387,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4395 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1214,Z5427,Z1214,Z1214⟩,⟨Z2365,(R (R (R Z6802 u52 52) u68 68) u116 116),Z2365,Z2365⟩,⟨Z3269,(R Z7766 u98 98),Z3269,Z3269⟩⟩,⟨⟨Z639,(R Z4752 u8 8),Z639,Z639⟩,⟨(R u27 Z1398 27),Z5871,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2708 37),Z6976,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3445⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4921,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1592 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2863,Z7212,Z2863,Z2863⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4040 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1122 85),(R Z5201 u112 112),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2168 u98 98),(R (R Z6700 u52 52) u116 116),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3144 121),(R (R (R Z7527 u52 52) u98 98) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,(R Z5490 u112 112),Z1241,Z1241⟩,⟨Z2427,(R (R Z6846 u68 68) u98 98),Z2427,Z2427⟩,⟨Z3291,Z7834,Z3291,Z3291⟩⟩,⟨⟨Z678,(R Z4784 u8 8),Z678,Z678⟩,⟨(R u91 Z1430 91),(R (R Z5991 u68 68) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2766,(R (R Z7031 u52 52) u116 116),Z2766,Z2766⟩,Z3512⟩,⟨⟨Z896,Z4976,Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6362 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2929 57),(R Z7259 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4148,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u94 Z1138 94),Z5313,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2265 108),(R Z6732 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u94 Z3194 94),(R (R Z7563 u52 52) u116 116),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z496,Z4620,Z496,Z496⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5571 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2525 121),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3319⟩,⟨⟨(R Z719 u80 80),(R Z4807 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u94 Z1534 94),(R Z6020 u68 68),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2800 u102 102),Z7067,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3578⟩,⟨⟨Z934,Z5064,Z934,Z934⟩,⟨(R u37 Z1880 37),Z6400,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2946,Z7308,Z2946,Z2946⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1001,(R Z5108 u112 112),Z1001,Z1001⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z6556 u52 52) u98 98) u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7360 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4308,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1189 85),(R Z5400 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2329,(R Z6767 u68 68),Z2329,Z2329⟩,⟨Z3246,(R (R Z7739 u98 98) u99 99),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z557 91),Z4720,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5805,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2606,Z6927,Z2606,Z2606⟩,Z3386⟩,⟨⟨(R u16 Z778 16),(R (R Z4888 u8 8) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1560 27),(R (R Z6156 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2840,(R Z7179 u99 99),Z2840,Z2840⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1077 85),(R Z5177 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2124,(R (R Z6660 u52 52) u116 116),Z2124,Z2124⟩,⟨(R u57 Z3110 57),(R (R Z7392 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z406,Z4416,Z406,Z406⟩,⟨(R Z1224 u8 8),Z5439,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2380 u102 102),(R (R Z6819 u68 68) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3273,(R Z7784 u99 99),Z3273,Z3273⟩⟩,⟨⟨Z644,(R Z4759 u8 8),Z644,Z644⟩,⟨(R u27 Z1402 27),(R Z5956 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2732 101),(R Z6995 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3469⟩,⟨⟨(R Z852 u21 21),Z4932,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,Z6231,Z1606,Z1606⟩,⟨Z2887,(R Z7229 u99 99),Z2887,Z2887⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5221,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R Z2193 u44 44),(R Z6715 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,(R Z7534 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z463,Z4536,Z463,Z463⟩,⟨Z1245,Z5497,Z1245,Z1245⟩,⟨(R Z2432 u112 112),(R (R (R (R Z6852 u52 52) u68 68) u99 99) u116 116),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3297,(R (R Z7838 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4792 u8 8) u112 112),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6006 u68 68),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2776 u38 38),Z7035,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3550⟩,⟨⟨Z906,(R Z5005 u112 112),Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6379,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2933 121),Z7278,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3789⟩⟩,⟨⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1148,Z5323,Z1148,Z1148⟩,⟨(R u37 Z2278 37),(R (R (R Z6744 u52 52) u68 68) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3198,(R Z7646 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z504,(R Z4652 u112 112),Z504,Z504⟩,⟨(R Z1330 u30 30),Z5584,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2547,(R Z6882 u68 68),Z2547,Z2547⟩,Z3341⟩,⟨⟨(R u16 Z728 16),(R Z4815 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1538 94),Z6048,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2805 u102 102),Z7113,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3596⟩,⟨⟨(R u27 Z945 27),Z5072,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6472,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2951 57),Z7315,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1013 u52 52),Z5123,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z2000 101),(R Z6564 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨Z1201,Z5413,Z1201,Z1201⟩,⟨Z2342,(R Z6774 u68 68),Z2342,Z2342⟩,⟨Z3260,(R Z7756 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z576 16),(R Z4735 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1390 91),(R Z5847 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6931,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3410⟩,⟨⟨(R u16 Z784 16),(R Z4901 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1571 27),Z6178,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2853,Z7185,Z2853,Z2853⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4016 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5187,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2140 u44 44),(R (R Z6674 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3118 57),Z7396,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4444 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1230,Z5460,Z1230,Z1230⟩,⟨Z2389,(R (R (R Z6825 u52 52) u68 68) u116 116),Z2389,Z2389⟩,⟨Z3277,(R Z7789 u99 99),Z3277,Z3277⟩⟩,⟨⟨(R Z668 u69 69),(R Z4766 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5962 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2740 101),(R Z7007 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3483⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4937,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u16 Z1626 16),Z6245,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u104 Z2895 104),Z7235,(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5240 u112 112),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u108 Z2200 108),(R (R Z6722 u68 68) u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3175,(R (R Z7553 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨Z1254,Z5507,Z1254,Z1254⟩,⟨(R u16 Z2439 16),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3308,(R (R Z7843 u52 52) u116 116),Z3308,Z3308⟩⟩,⟨⟨Z704,(R Z4796 u8 8),Z704,Z704⟩,⟨(R u85 Z1487 85),(R Z6010 u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2781,(R (R Z7049 u52 52) u116 116),Z2781,Z2781⟩,Z3566⟩,⟨⟨Z924,(R Z5041 u112 112),Z924,Z924⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨(R u121 Z2938 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3811⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4192,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1157,(R Z5333 u112 112),Z1157,Z1157⟩,⟨(R u37 Z2290 37),(R Z6748 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u94 Z3202 94),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z509,(R Z4668 u112 112),Z509,Z509⟩,⟨(R u94 Z1350 94),(R Z5734 u112 112),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2560,Z6903,Z2560,Z2560⟩,Z3355⟩,⟨⟨Z739,(R (R Z4852 u8 8) u112 112),Z739,Z739⟩,⟨(R u94 Z1542 94),(R (R Z6088 u52 52) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2815,(R (R (R Z7141 u52 52) u99 99) u116 116),Z2815,Z2815⟩,Z3632⟩,⟨⟨(R u91 Z967 91),(R Z5081 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R (R Z6478 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),(R Z7333 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u68 68),Z5147,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u57 Z2067 57),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7383,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z349 u69 69),Z4360,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1206,Z5417,Z1206,Z1206⟩,⟨(R Z2351 u38 38),(R Z6778 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3265,(R Z7761 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u108 Z595 108),(R Z4745 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,(R Z5851 u112 112),Z1394,Z1394⟩,⟨(R Z2646 u99 99),(R (R Z6955 u52 52) u116 116),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3417⟩,⟨⟨(R u16 Z793 16),Z4905,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1585 91),(R Z6198 u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2857,(R Z7205 u98 98),Z2857,Z2857⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u8 8) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5191,Z1107,Z1107⟩,⟨(R u108 Z2155 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3137 121),(R (R Z7508 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1234,(R Z5481 u112 112),Z1234,Z1234⟩,⟨Z2404,(R (R Z6842 u68 68) u98 98),Z2404,Z2404⟩,⟨Z3281,(R (R (R Z7793 u52 52) u99 99) u116 116),Z3281,Z3281⟩⟩,⟨⟨(R u16 Z672 16),(R (R Z4777 u8 8) u112 112),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1426 91),(R Z5976 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2753,Z7025,Z2753,Z2753⟩,Z3495⟩,⟨⟨Z885,Z4962,Z885,Z885⟩,⟨(R u94 Z1643 94),Z6272,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2907 u116 116),(R (R (R Z7253 u52 52) u98 98) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4120,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1134,(R Z5293 u112 112),Z1134,Z1134⟩,⟨(R u108 (R u100 Z2257 100) 108),(R Z6728 u68 68),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,⟨Z3187,Z7558,Z3187,Z3187⟩⟩,⟨⟨Z484,Z4604,Z484,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5567 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2490 57),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3314 u112 112),(R (R Z7849 u52 52) u116 116),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4802 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1530 94),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2790,Z7056,Z2790,Z2790⟩,Z3572⟩,⟨⟨Z930,Z5056,Z930,Z930⟩,⟨(R Z1789 u36 36),(R (R Z6388 u52 52) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2942 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4264,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1176 85),Z5371,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2310 101),(R (R Z6755 u68 68) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3211,(R (R Z7678 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5747,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2585,Z6911,Z2585,Z2585⟩,Z3373⟩,⟨⟨Z766,(R Z4857 u8 8),Z766,Z766⟩,⟨(R u94 Z1546 94),Z6105,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2827,(R (R Z7163 u52 52) u116 116),Z2827,Z2827⟩,Z3639⟩,⟨⟨(R u91 Z977 91),Z5089,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,(R (R Z6535 u98 98) u99 99),Z1958,Z1958⟩,⟨(R u121 Z2975 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5100,Z989,Z989⟩,⟨(R u37 Z1973 37),(R (R (R Z6553 u52 52) u98 98) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2980 121),(R Z7357 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4292,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1186 85),Z5393,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2320 101),(R Z6762 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3239,(R (R Z7736 u98 98) u99 99),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z546 91),Z4708,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),Z5752,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2592 u98 98),Z6920,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3382⟩,⟨⟨(R Z773 u80 80),(R (R Z4885 u8 8) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1551 94),(R (R Z6153 u52 52) u116 116),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2834,Z7171,Z2834,Z2834⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z5174 u112 112),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z2112,(R Z6600 u99 99),Z2112,Z2112⟩,⟨(R Z3100 u116 116),(R (R Z7388 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4396 u112 112),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1216,Z5428,Z1216,Z1216⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z6803 u68 68),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3270,(R Z7768 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z640,(R Z4753 u8 8),Z640,Z640⟩,⟨(R u27 Z1399 27),Z5872,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2712 37),Z6977,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3446⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4924,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1596 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2868,Z7213,Z2868,Z2868⟩,Z3742⟩⟩,⟨⟨⟨Z88,(R Z4044 u8 8),Z88,Z88⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5204,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2170,Z6712,Z2170,Z2170⟩,⟨(R u121 Z3149 121),(R Z7528 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,(R Z5492 u112 112),Z1242,Z1242⟩,⟨(R Z2429 u112 112),(R (R Z6847 u68 68) u98 98),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3292,Z7835,Z3292,Z3292⟩⟩,⟨⟨Z680,(R Z4785 u8 8),Z680,Z680⟩,⟨Z1446,(R (R Z5993 u68 68) u99 99),Z1446,Z1446⟩,⟨Z2768,(R (R Z7032 u52 52) u116 116),Z2768,Z2768⟩,Z3545⟩,⟨⟨Z898,Z4978,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6364 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2930 121),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4156,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u94 Z1139 94),Z5316,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R Z6736 u68 68),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,⟨Z3195,Z7565,Z3195,Z3195⟩⟩,⟨⟨Z497,(R Z4624 u112 112),Z497,Z497⟩,⟨Z1307,Z5572,Z1307,Z1307⟩,⟨(R u121 Z2529 121),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3321⟩,⟨⟨Z724,(R Z4810 u8 8),Z724,Z724⟩,⟨(R u94 Z1535 94),(R Z6024 u68 68),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2802 u102 102),(R Z7085 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3579⟩,⟨⟨Z935,(R Z5066 u112 112),Z935,Z935⟩,⟨(R u37 Z1881 37),(R Z6454 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2947 57),(R Z7310 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z5111,Z1006,Z1006⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6558 u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7361 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z326,Z4312,Z326,Z326⟩,⟨(R u85 Z1190 85),(R Z5401 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2332,(R (R Z6769 u68 68) u98 98),Z2332,Z2332⟩,⟨Z3257,(R (R Z7740 u98 98) u99 99),Z3257,Z3257⟩⟩,⟨⟨Z560,Z4724,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5814,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2613,(R (R Z6928 u52 52) u116 116),Z2613,Z2613⟩,Z3388⟩,⟨⟨(R u16 Z780 16),(R Z4898 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1564 27),Z6169,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2841,Z7182,Z2841,Z2841⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4000 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1083 85),Z5181,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2126,Z6664,Z2126,Z2126⟩,⟨(R u57 Z3111 57),(R (R Z7393 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4420,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1225 u8 8),Z5440,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6820 u68 68) u99 99),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3274,(R Z7785 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z660,(R (R Z4761 u8 8) u112 112),Z660,Z660⟩,⟨(R u27 Z1403 27),(R Z5958 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2734 101),(R (R (R Z6997 u52 52) u98 98) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3470⟩,⟨⟨(R u65 Z859 65),Z4933,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1614 16),Z6237,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u104 Z2888 104),Z7232,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4072,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1127 85),Z5224,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2194 u44 44),(R Z6717 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3161,(R (R (R Z7535 u52 52) u99 99) u116 116),Z3161,Z3161⟩⟩,⟨⟨Z471,Z4540,Z471,Z471⟩,⟨Z1246,Z5498,Z1246,Z1246⟩,⟨(R Z2433 u112 112),(R (R Z6853 u68 68) u99 99),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3299,(R (R Z7839 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨Z689,(R Z4793 u8 8),Z689,Z689⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6007 u68 68),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2777 u38 38),Z7037,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3551⟩,⟨⟨Z908,(R Z5038 u112 112),Z908,Z908⟩,⟨(R (R Z1734 u36 36) u38 38),Z6380,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7279 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3791⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4180,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1154,Z5324,Z1154,Z1154⟩,⟨(R u37 Z2281 37),(R Z6745 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u94 Z3199 94),(R Z7647 u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z506,(R Z4656 u112 112),Z506,Z506⟩,⟨Z1331,(R Z5634 u112 112),Z1331,Z1331⟩,⟨Z2548,(R Z6883 u68 68),Z2548,Z2548⟩,Z3351⟩,⟨⟨(R u16 Z729 16),(R (R Z4819 u8 8) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u94 Z1539 94),(R Z6062 u98 98),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2806,(R (R Z7114 u52 52) u116 116),Z2806,Z2806⟩,Z3613⟩,⟨⟨(R u27 Z954 27),Z5074,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1894 101),Z6473,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2952 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u52 52),(R Z5141 u112 112),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u104 Z2047 104),(R Z6577 u99 99),(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7367 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z335,(R Z4344 u112 112),Z335,Z335⟩,⟨Z1202,Z5414,Z1202,Z1202⟩,⟨Z2345,(R (R (R Z6775 u52 52) u68 68) u116 116),Z2345,Z2345⟩,⟨Z3262,(R Z7757 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z577 16),(R Z4736 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1391 91),(R Z5848 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2642 u116 116),(R Z6949 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3412⟩,⟨⟨(R u16 Z787 16),(R Z4902 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1572 27),Z6185,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2854,Z7186,Z2854,Z2854⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4020 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5188,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2144 108),(R (R Z6676 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3123 57),Z7397,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z421 1),Z4448,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1231,(R Z5474 u112 112),Z1231,Z1231⟩,⟨Z2392,(R Z6826 u68 68),Z2392,Z2392⟩,⟨Z3278,(R Z7790 u99 99),Z3278,Z3278⟩⟩,⟨⟨(R Z669 u69 69),(R Z4767 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5963 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7008 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3486⟩,⟨⟨(R u65 Z872 65),(R Z4945 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1628 u30 30),(R Z6254 u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u104 Z2899 104),Z7236,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1131 85),(R Z5261 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2203 108),(R Z6725 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3180 u30 30),Z7554,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z480,Z4592,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5514 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u16 Z2445 16),(R Z6871 u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R Z3311 u112 112),(R (R Z7844 u52 52) u116 116),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4797 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1527 94),(R Z6011 u68 68),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2784,Z7050,Z2784,Z2784⟩,Z3568⟩,⟨⟨Z925,Z5051,Z925,Z925⟩,⟨(R Z1786 u36 36),(R (R Z6385 u52 52) u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2939 121),Z7284,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3813⟩⟩,⟨⟨⟨Z285,(R Z4227 u112 112),Z285,Z285⟩,⟨Z1158,Z5336,Z1158,Z1158⟩,⟨(R u37 Z2291 37),(R Z6750 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u94 Z3203 94),Z7673,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z510,(R Z4672 u112 112),Z510,Z510⟩,⟨(R u94 Z1352 94),(R Z5735 u112 112),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2563 u52 52),Z6905,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3357⟩,⟨⟨Z761,(R Z4853 u8 8),Z761,Z761⟩,⟨(R u94 Z1543 94),Z6097,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2817,(R Z7144 u99 99),Z2817,Z2817⟩,Z3633⟩,⟨⟨(R u91 Z970 91),Z5084,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R (R Z6479 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R Z7334 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u116 116),Z5159,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u57 Z2074 57),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z3074 u52 52),(R (R Z7384 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z350 u69 69),Z4364,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1208,Z5418,Z1208,Z1208⟩,⟨(R Z2353 u38 38),(R Z6794 u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3266,(R (R (R Z7763 u52 52) u98 98) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R u108 Z607 108),(R Z4747 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1395 27),(R Z5852 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2700,Z6958,Z2700,Z2700⟩,Z3434⟩,⟨⟨(R u16 Z796 16),Z4910,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1586 91),(R Z6199 u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2858,(R Z7206 u99 99),Z2858,Z2858⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u108 Z2156 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3138 121),(R (R Z7522 u98 98) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨Z2406,(R (R Z6843 u68 68) u98 98),Z2406,Z2406⟩,⟨Z3282,(R Z7794 u99 99),Z3282,Z3282⟩⟩,⟨⟨(R u16 Z673 16),(R Z4778 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1427 91),(R Z5984 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2755,Z7026,Z2755,Z2755⟩,Z3505⟩,⟨⟨Z887,Z4966,Z887,Z887⟩,⟨(R u94 Z1647 94),Z6276,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u57 Z2915 57),(R Z7254 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4128,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u94 Z1135 94),(R Z5294 u112 112),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z6729 u68 68),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,⟨(R u94 Z3188 94),Z7559,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z485,Z4608,Z485,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5568 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2493 57),(R Z6875 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3315 u112 112),(R (R Z7850 u52 52) u116 116),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z715,(R Z4804 u8 8),Z715,Z715⟩,⟨(R u94 Z1531 94),(R (R (R Z6015 u52 52) u68 68) u116 116),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2792,(R Z7058 u98 98),Z2792,Z2792⟩,Z3574⟩,⟨⟨Z931,Z5057,Z931,Z931⟩,⟨Z1791,Z6390,Z1791,Z1791⟩,⟨(R u121 Z2943 121),Z7290,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4272,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1177 85),Z5372,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2311 101),(R Z6758 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3219,(R (R Z7682 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z5748,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6913 u52 52) u116 116),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3375⟩,⟨⟨Z768,(R Z4858 u8 8),Z768,Z768⟩,⟨(R u94 Z1547 94),Z6113,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2828,Z7166,Z2828,Z2828⟩,Z3641⟩,⟨⟨(R u91 Z979 91),Z5090,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),(R Z6545 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2976 121),Z7340,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z5102,Z992,Z992⟩,⟨(R u37 Z1974 37),(R (R (R Z6554 u52 52) u98 98) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2981 121),(R (R (R Z7358 u52 52) u98 98) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4300,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1187 85),(R Z5398 u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2322 101),(R Z6763 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3240,(R (R (R (R Z7737 u52 52) u98 98) u99 99) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z550 91),Z4712,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z5796 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6922 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3384⟩,⟨⟨(R Z774 u80 80),(R (R Z4886 u8 8) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2836,Z7176,Z2836,Z2836⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3989 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1070 85),(R Z5175 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2117,(R (R Z6657 u52 52) u116 116),Z2117,Z2117⟩,⟨Z3105,Z7389,Z3105,Z3105⟩⟩,⟨⟨(R u104 Z395 104),Z4404,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1219,Z5431,Z1219,Z1219⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z6804 u68 68),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3271,(R Z7782 u99 99),Z3271,Z3271⟩⟩,⟨⟨Z642,(R Z4756 u8 8),Z642,Z642⟩,⟨(R u27 Z1400 27),Z5890,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2714 37),(R (R Z6978 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3447⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4926,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1597 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2874,Z7214,Z2874,Z2874⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1124 85),Z5214,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2181,(R Z6713 u68 68),Z2181,Z2181⟩,⟨(R u121 Z3150 121),(R Z7529 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z455,(R Z4528 u112 112),Z455,Z455⟩,⟨Z1243,(R Z5493 u112 112),Z1243,Z1243⟩,⟨(R Z2430 u112 112),(R (R Z6850 u68 68) u99 99),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3294,Z7836,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z682 16),(R Z4788 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1447,(R (R Z5995 u68 68) u99 99),Z1447,Z1447⟩,⟨Z2771,(R (R Z7033 u52 52) u116 116),Z2771,Z2771⟩,Z3546⟩,⟨⟨Z901,(R Z4984 u112 112),Z901,Z901⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6377,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2931 121),(R Z7263 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4164 u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1140,(R Z5320 u112 112),Z1140,Z1140⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6742 u68 68),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3196,Z7566,Z3196,Z3196⟩⟩,⟨⟨Z499,Z4636,Z499,Z499⟩,⟨(R Z1328 u30 30),Z5581,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2537,(R (R (R Z6880 u52 52) u68 68) u116 116),Z2537,Z2537⟩,Z3322⟩,⟨⟨(R u16 Z726 16),(R Z4811 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 Z1536 94),(R Z6026 u68 68),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2803 u102 102),Z7089,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3589⟩,⟨⟨(R u27 Z938 27),Z5069,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1882 37),(R Z6456 u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2949 57),(R Z7311 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1011 u52 52),Z5112,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1998 101),(R Z6560 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7364 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z331,Z4320,Z331,Z331⟩,⟨Z1194,(R Z5402 u112 112),Z1194,Z1194⟩,⟨Z2335,(R (R Z6770 u68 68) u99 99),Z2335,Z2335⟩,⟨Z3258,(R Z7754 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z565,Z4728,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z5819 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2616 u52 52),Z6929,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3390⟩,⟨⟨(R u16 Z781 16),(R Z4899 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1566 27),Z6171,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2843,Z7183,Z2843,Z2843⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4004 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5185,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2134,Z6672,Z2134,Z2134⟩,⟨(R u57 Z3112 57),(R (R Z7394 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4428,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1226 u8 8),Z5442,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2382,(R Z6823 u68 68),Z2382,Z2382⟩,⟨Z3275,(R Z7786 u99 99),Z3275,Z3275⟩⟩,⟨⟨(R Z665 u69 69),(R Z4764 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5960 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7000 u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3472⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4934,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u16 Z1616 16),Z6238,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2889,Z7233,Z2889,Z2889⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1128 85),(R Z5228 u112 112),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2195 u44 44),(R Z6719 u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3166,(R Z7538 u99 99),Z3166,Z3166⟩⟩,⟨⟨Z472,Z4544,Z472,Z472⟩,⟨Z1247,Z5503,Z1247,Z1247⟩,⟨Z2434,(R (R Z6855 u68 68) u99 99),Z2434,Z2434⟩,⟨Z3301,Z7840,Z3301,Z3301⟩⟩,⟨⟨Z702,(R Z4794 u8 8),Z702,Z702⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6008 u68 68),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2779 u38 38),Z7039,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3563⟩,⟨⟨Z920,(R Z5039 u112 112),Z920,Z920⟩,⟨(R (R Z1735 u36 36) u38 38),Z6381,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2936 121),Z7280,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4184,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1155,Z5325,Z1155,Z1155⟩,⟨(R u37 Z2284 37),(R Z6746 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u94 Z3200 94),(R (R (R Z7648 u52 52) u98 98) u116 116),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z507,(R Z4660 u112 112),Z507,Z507⟩,⟨(R u94 Z1345 94),Z5648,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2551,(R (R Z6897 u52 52) u116 116),Z2551,Z2551⟩,Z3352⟩,⟨⟨(R u16 Z732 16),(R Z4822 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1540 94),Z6080,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2811,(R (R (R Z7133 u52 52) u98 98) u116 116),Z2811,Z2811⟩,Z3619⟩,⟨⟨Z959,Z5077,Z959,Z959⟩,⟨(R u101 Z1895 101),Z6476,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2953 57),Z7318,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z5144,Z1016,Z1016⟩,⟨(R u104 (R u100 Z2056 100) 104),(R Z6579 u99 99),(R u104 (R u100 Z2056 100) 104),(R u104 (R u100 Z2056 100) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7368 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z343,Z4348,Z343,Z343⟩,⟨Z1203,Z5415,Z1203,Z1203⟩,⟨Z2348,(R Z6776 u68 68),Z2348,Z2348⟩,⟨Z3263,(R (R (R Z7759 u52 52) u98 98) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z582 16),(R Z4738 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1392 91),(R Z5849 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6950 u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3413⟩,⟨⟨(R u16 Z789 16),(R Z4903 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1580 91),Z6188,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2855,Z7187,Z2855,Z2855⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4021 u8 8) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5189,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2147 108),(R (R Z6689 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3132 121),(R Z7502 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4456,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1232,Z5475,Z1232,Z1232⟩,⟨Z2398,(R Z6827 u68 68),Z2398,Z2398⟩,⟨Z3279,(R (R (R Z7791 u52 52) u99 99) u116 116),Z3279,Z3279⟩⟩,⟨⟨(R Z670 u69 69),(R Z4768 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5964 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7023 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3489⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4952,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1634 94),(R Z6256 u98 98),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u104 Z2901 104),(R (R Z7248 u98 98) u99 99),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4108,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u94 Z1132 94),Z5264,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2222 u99 99),(R Z6726 u68 68),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R Z3181 u30 30),Z7556,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z481,(R Z4596 u112 112),Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5517,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u16 Z2451 16),(R Z6872 u68 68),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3312,(R (R Z7845 u52 52) u116 116),Z3312,Z3312⟩⟩,⟨⟨Z706,(R Z4798 u8 8),Z706,Z706⟩,⟨(R u94 Z1528 94),(R Z6012 u68 68),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2786,Z7052,Z2786,Z2786⟩,Z3569⟩,⟨⟨Z927,Z5052,Z927,Z927⟩,⟨(R Z1787 u36 36),(R (R Z6386 u52 52) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2940 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3814⟩⟩,⟨⟨⟨Z287,(R Z4228 u112 112),Z287,Z287⟩,⟨Z1167,(R Z5366 u112 112),Z1167,Z1167⟩,⟨(R u101 Z2304 101),(R Z6752 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3204 94),(R (R Z7674 u52 52) u116 116),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z511,Z4676,Z511,Z511⟩,⟨Z1357,(R Z5736 u112 112),Z1357,Z1357⟩,⟨(R Z2565 u52 52),(R Z6907 u98 98),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3359⟩,⟨⟨Z764,(R Z4855 u8 8),Z764,Z764⟩,⟨(R u94 Z1544 94),Z6099,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2821,(R (R Z7159 u52 52) u116 116),Z2821,Z2821⟩,Z3635⟩,⟨⟨(R u91 Z971 91),Z5086,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z6485,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),Z7337,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3980 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5160,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z2086,(R Z6594 u99 99),Z2086,Z2086⟩,⟨(R (R Z3076 u44 44) u52 52),Z7385,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z352 u69 69),Z4368,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1210,Z5420,Z1210,Z1210⟩,⟨(R Z2354 u38 38),(R Z6800 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3267,(R (R (R Z7764 u52 52) u98 98) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4748 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1396 27),Z5869,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2703 37),(R Z6972 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3441⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4914 u112 112),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1590 91),Z6209,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2859,Z7209,Z2859,Z2859⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z5194,Z1111,Z1111⟩,⟨(R u108 Z2159 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3142 121),(R Z7525 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4488 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1236,Z5487,Z1236,Z1236⟩,⟨Z2421,(R (R (R (R Z6844 u52 52) u68 68) u98 98) u116 116),Z2421,Z2421⟩,⟨Z3283,(R Z7796 u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z675 16),(R Z4780 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1428 91),(R (R Z5989 u68 68) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2758,(R (R Z7027 u52 52) u116 116),Z2758,Z2758⟩,Z3508⟩,⟨⟨Z892,(R Z4972 u112 112),Z892,Z892⟩,⟨(R Z1657 u80 80),(R (R Z6277 u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2923 57),(R Z7255 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4132,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u94 Z1136 94),(R Z5295 u112 112),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z6730 u68 68),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,⟨Z3192,(R (R Z7561 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z486,Z4612,Z486,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5569 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2497 57),(R Z6876 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u94 Z716 94),(R Z4805 u8 8),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1532 94),(R (R (R Z6016 u52 52) u68 68) u116 116),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2794,Z7063,Z2794,Z2794⟩,Z3575⟩,⟨⟨Z932,Z5060,Z932,Z932⟩,⟨(R u37 Z1878 37),Z6392,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2944 121),Z7291,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4280,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1178 85),(R Z5383 u112 112),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2313 101),(R Z6759 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,(R (R Z7683 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u27 Z524 27),Z4692,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1379 91),Z5749,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2589 u116 116),Z6914,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3376⟩,⟨⟨Z770,(R (R Z4869 u8 8) u112 112),Z770,Z770⟩,⟨(R u94 Z1548 94),Z6114,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2829,(R (R Z7167 u52 52) u116 116),Z2829,Z2829⟩,Z3642⟩,⟨⟨(R u91 Z980 91),Z5093,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R Z6547 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2977 121),Z7341,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28852 ok28852)
