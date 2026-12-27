import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s41191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1008913530592428078) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 135805658841139) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 8781587004781436207116) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288457229) (lf 3506473) (lf 3288457229) (lf 3288457229)) (node (lf 7449485359) (lf 1117019164512288870) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1112503466699915278) (lf 14430134419) (lf 14430134419)) (node (lf 1117020815994978472) (lf 7674638249566820237332) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805780631) (lf 3539297) (lf 10805780631) (lf 10805780631)) (node (lf 319511) (lf 9298185919634883772444) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (node (lf 13577380158383141290032) (lf 7305793455477668479024) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 4362346521) (lf 878288799225069596) (lf 4362346521) (lf 4362346521)) (node (lf 11658900732827557789724) (lf 9372062976718496792620) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 70925010329693) (lf 127556637229126) (lf 70925010329693) (lf 70925010329693)) (node (lf 8523849851) (lf 9445795937305731367006) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597575) (lf 1157564759124410592) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 1144021519816441908) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035271) (lf 16577232932) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029808365639) (lf 6051252710184853962766) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1237139) (lf 3424567) (lf 1237139) (lf 1237139)) (node (lf 1071961176731410574) (lf 9297870667660967264284) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443482325) (lf 1071944679626792992) (lf 16443482325) (lf 16443482325)) (node (lf 7315693613) (lf 9445732846229017837588) (lf 7315693613) (lf 7315693613))) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 8412553059507934543912) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555817045) (lf 114359142055956) (lf 53332555817045) (lf 53332555817045)) (node (lf 1859795) (lf 8781713125362212110384) (lf 1859795) (lf 1859795))) (node (node (lf 1008911880453079192) (lf 1144021518205829148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 9150593965840568942644) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 129757271130206) (lf 123710025212065) (lf 123710025212065)) (lf 8658067565))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1035935129564659776) (lf 1417261) (lf 1417261)) (node (lf 7315529805) (lf 14899634270) (lf 7315529805) (lf 7315529805)) (node (lf 1908841) (lf 8781442890692871716878) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3293509) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 9371720694350722990108) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 936857586157355078) (lf 14967038151) (lf 14967038151)) (node (lf 110621361574202983892762670) (lf 9445615759235775758368) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14832345229) (lf 3449251) (lf 14832345229) (lf 14832345229)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 130852622024736) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114405) (lf 9445777908613570691140) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894341157) (lf 878300894658461736) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695649) (lf 7822320312737077985344) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 7674512144379207122956) (lf 141302345375905) (lf 141302345375905)) (lf 1139548161054703836))) (node (node (node (lf 94568470126724) (lf 3408153) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 1112485874379390988) (lf 6375989263) (lf 6375989263)) (node (lf 7047028777) (lf 8781695092272004923406) (lf 7047028777) (lf 7047028777))) (node (node (lf 14429659287) (lf 3424599) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 9371810766343270563868) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 78074720927756) (lf 15101239497) (lf 15101239497)) (node (lf 8657952817) (lf 7674638258362913259556) (lf 8657952817) (lf 8657952817))) (node (node (lf 122606352326799) (lf 878288798956634136) (lf 122606352326799) (lf 122606352326799)) (node (lf 3959857181) (lf 9371783753541599313964) (lf 3959857181) (lf 3959857181)) (node (lf 105785658228184424664186958) (lf 122057602613296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2039929) (lf 8781641085360360095824) (lf 2039929) (lf 2039929))) (node (node (lf 125906229436549) (lf 878307491996762156) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 64328477483045) (lf 7231916387398939181068) (lf 64328477483045) (lf 64328477483045)) (lf 9445881521099734106302)))) (node (node (node (node (lf 155655) (lf 8658034753) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135014320159031342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 9396215820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134706081079493) (lf 9445723834631716569100) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5436219407) (lf 3244331) (lf 5436219407) (lf 5436219407)) (node (lf 7449468943) (lf 1144050657881211000) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 891794094777851924) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255299691) (lf 8560172037099036901396) (lf 8255299691) (lf 8255299691))) (node (node (lf 12416458905) (lf 3457381) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 9150341752166807830558) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 114358739402766) (lf 6376087635) (lf 6376087635)) (node (lf 1007667) (lf 8707746005082144538672) (lf 1007667) (lf 1007667))) (node (node (lf 106113677910173) (lf 810733699330375708) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 9298167915131978907694) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 120960238452816) (lf 70925010329633) (lf 70925010329633)) (lf 16980599019))) (node (node (node (lf 873787397950718084) (lf 1157564758855778496) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173604) (lf 963877535123947578) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15638012101) (lf 13154803780) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777123) (lf 8191075022739054264334) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 7822176177757792567324) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206597) (lf 882803945067020336) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127639781) (lf 7674584212968361459744) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214830093) (lf 3482023) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 7379562412976084877352) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 129752305074196) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007157) (lf 8191291225207982391364) (lf 2007157) (lf 2007157))) (node (node (lf 6644080675) (lf 878300893987373086) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 8265096210403906191418) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 130857453863016) (lf 141302345490641) (lf 141302345490641)) (lf 114852675792889672658419804))) (node (node (node (lf 4764852231) (lf 3326221) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 954873085252239432) (lf 7315267629) (lf 7315267629)) (node (lf 5167947789) (lf 15839158380) (lf 5167947789) (lf 5167947789)) (node (lf 8121032807) (lf 8781532962685419290638) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230220957885309074) (lf 3227975) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318457409704) (lf 6862999529118679597084) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976533143) (lf 1044949474772582480) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407344877742) (lf 8560226086891635212320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 121506572181645) (lf 3187075) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622825) (lf 9298185926231953539112) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520916) (lf 108862657576996) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549813) (lf 8560226107782356140102) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414894044026257412) (lf 954870334661230632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 9150593972437638709312) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106993846205060452603936802) (lf 9445399575458545303564) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 115457138711704186634747966))) (node (node (node (lf 1171471) (lf 3522841) (lf 1171471) (lf 1171471)) (node (lf 7315234829) (lf 1117010368419266646) (lf 7315234829) (lf 7315234829)) (node (lf 663625) (lf 1112503466565697548) (lf 663625) (lf 663625)) (node (lf 128108608659625) (lf 7231844334202947633172) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429642887) (lf 3178845) (lf 14429642887) (lf 14429642887)) (node (lf 93091568007182266614972436) (lf 8265096193911231774748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295834777) (lf 96766418878476) (lf 14295834777) (lf 14295834777)) (node (lf 7315726385) (lf 7674728330355460833316) (lf 7315726385) (lf 7315726385))) (node (node (lf 12819095695) (lf 878300893584719896) (lf 12819095695) (lf 12819095695)) (node (lf 8389091357) (lf 7822320301741961707564) (lf 8389091357) (lf 8389091357)) (node (lf 140202833862871) (lf 140749300564016) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543863466164280) (lf 8781650092559614853200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 9298276022413756923988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328208785445) (lf 8707655913298387664908) (lf 64328208785445) (lf 64328208785445)) (lf 2105473)))) (node (node (node (node (lf 548899) (lf 141304359002337) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582308) (lf 900827139937992756) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259987013) (lf 9530433550) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229124) (lf 8781695091172493295628) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219425) (lf 3359023) (lf 5436219425) (lf 5436219425)) (node (lf 105015240155279) (lf 9150395792063801491480) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879364) (lf 792721498770374688) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16040960235) (lf 8191291198819703324692) (lf 16040960235) (lf 16040960235))) (node (node (lf 14698143901) (lf 3457383) (lf 14698143901) (lf 14698143901)) (node (lf 1466535) (lf 7379472340983537303592) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 129751902421006) (lf 16846135515) (lf 16846135515)) (node (lf 2007267) (lf 8191291214212866113584) (lf 2007267) (lf 2007267))) (node (node (lf 106113677893785) (lf 900827138327379996) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 7379562419573154644020) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 130855843250256) (lf 70925010214945) (lf 70925010214945)) (lf 17114816731))) (node (node (node (lf 4630618117) (lf 3227907) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432255142) (lf 1116999922454822970) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876635) (lf 13959299123) (lf 876635) (lf 876635)) (node (lf 128108608413863) (lf 7674584203072756809742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3440961) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 8486258964412544385052) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 1112503468981616688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 130307833233580) (lf 7674638256163890004000) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 51129237020685) (lf 3424627) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 8265042157312772997160) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715726983244) (lf 96767761055776) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8121131061) (lf 9445669822222513602628) (lf 8121131061) (lf 8121131061))) (node (node (lf 15235063971) (lf 1008913529518686238) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 9298113878533520130106) (lf 8657575969) (lf 8657575969)) (node (lf 17248821469) (lf 140753461313646) (lf 17248821469) (lf 17248821469)) (lf 141304224719085))) (node (node (node (lf 11208351879) (lf 3326223) (lf 11208351879) (lf 11208351879)) (node (lf 368653) (lf 1117002671837872200) (lf 368653) (lf 368653)) (node (lf 5436465223) (lf 16577839214) (lf 5436465223) (lf 5436465223)) (node (lf 8121032805) (lf 8117504219226196017166) (lf 8121032805) (lf 8121032805))) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9297969746852769595420) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 1071971072536854608) (lf 16711868629) (lf 16711868629)) (node (lf 7449976937) (lf 8191345248612301635616) (lf 7449976937) (lf 7449976937))) (node (node (lf 10551960982613844549654) (lf 3416479) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 516155) (lf 7379508371979579588652) (lf 516155) (lf 516155)) (node (lf 1135030266232471708) (lf 127554355527716) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 991351) (lf 8560280150977884684358) (lf 991351) (lf 991351))) (node (node (lf 125906229436579) (lf 1035935127954047016) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 9298276011418640646208) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8560009903114404757516) (lf 15504007331) (lf 15504007331)) (lf 141304358985919))) (node (node (node (lf 9961593105864873598982) (lf 3227941) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130303739076749) (lf 1035951072684589152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712328) (lf 1071955127001006092) (lf 1712328) (lf 1712328)) (node (lf 136904835899593) (lf 8707583860102396117012) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 31338296188949) (lf 3293533) (lf 31338296188949) (lf 31338296188949)) (node (lf 1098979476296319140) (lf 8265105201110486532124) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950489) (lf 120955675049996) (lf 16711950489) (lf 16711950489)) (node (lf 8657903697) (lf 8707800041680603316260) (lf 8657903697) (lf 8657903697))) (node (node (lf 122608365592719) (lf 954870333587488792) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362444829) (lf 9371846803936382615596) (lf 4362444829) (lf 4362444829)) (node (lf 140202699579551) (lf 122058944790596) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114409) (lf 9445777915210640457808) (lf 16712114409) (lf 16712114409))) (node (node (lf 3154452519) (lf 1135014320024813612) (lf 3154452519) (lf 3154452519)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132963) (lf 8560172032700990390284) (lf 130307766132963) (lf 130307766132963)) (lf 8658083961)))) (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848227364) (lf 1026927929504596020) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114912455614661) (lf 12013797408) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074083391570215076) (lf 7674512145478718750734) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10109185075051545919507) (lf 3391797) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 131404458745999) (lf 7895918118056491204636) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 936836691409895456) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846282987) (lf 8560280123490093989908) (lf 16846282987) (lf 16846282987))) (node (node (lf 119857371906194) (lf 3244397) (lf 119857371906194) (lf 119857371906194)) (node (lf 2023615) (lf 7379508369780556333096) (lf 2023615) (lf 2023615)) (node (lf 1827035) (lf 90169885884436) (lf 1827035) (lf 1827035)) (node (lf 2023651) (lf 8560280138883256778800) (lf 2023651) (lf 2023651))) (node (node (lf 864779649745649816) (lf 1035935127148740636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 7822320306140008218676) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976316379168) (lf 129757136912476) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9372081034554964132026))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880981538) (lf 954870336271843392) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 14764703795) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266394278) (lf 8117360104038119899150) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477609) (lf 6862963500321660567580) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248672278) (lf 1112503470323793988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523735147) (lf 7305793446681575456800) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805813389) (lf 3252619) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 9298059825442386935848) (lf 12953526453) (lf 12953526453)) (node (lf 105181121517887267174711324) (lf 120957017227296) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 7852564565) (lf 8560289157077627813956) (lf 7852564565) (lf 7852564565))) (node (node (lf 29140078370853) (lf 1135014319085289502) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 9371954898024021098554) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474209) (lf 8117206980551277395980) (lf 141302345474209) (lf 141302345474209)) (lf 9445872513900345131228))) (node (node (node (lf 891803995751956615) (lf 3227925) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1112467182681440268) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738601) (lf 9445669792535699652622) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838725143) (lf 3342667) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 9297996768450533867548) (lf 417811) (lf 417811)) (node (lf 15101255833) (lf 1112518865902731368) (lf 15101255833) (lf 15101255833)) (node (lf 8657952873) (lf 8707863089876363362336) (lf 8657952873) (lf 8657952873))) (node (node (lf 14966595743) (lf 3473791) (lf 14966595743) (lf 14966595743)) (node (lf 4362559533) (lf 9371756731943835041836) (lf 4362559533) (lf 4362559533)) (node (lf 69825498701855) (lf 107763951239216) (lf 69825498701855) (lf 69825498701855)) (node (lf 2040055) (lf 8781695123058330501190) (lf 2040055) (lf 2040055))) (node (node (lf 125906229469349) (lf 878297596391964716) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 9150539933640156676168) (lf 1614019) (lf 1614019)) (node (lf 59930162520133) (lf 7231862344203410636812) (lf 59930162520133) (lf 59930162520133)) (lf 140204578824415))) (node (node (node (lf 11678113926) (lf 3375401) (lf 11678113926) (lf 11678113926)) (node (lf 129753983254668) (lf 1035953271707844708) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107603027) (lf 806241099852414990) (lf 6107603027) (lf 6107603027)) (node (lf 1117020816129425608) (lf 7674584206371291693076) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1261038684137005078) (lf 3244383) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466967) (lf 9298167905236374257692) (lf 466967) (lf 466967)) (node (lf 1117015867253227672) (lf 130851279847436) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13577380159482921549904) (lf 8707863092075386617892) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 4362346527) (lf 1035935126880305176) (lf 4362346527) (lf 4362346527)) (node (lf 8389042205) (lf 9371954890327439704108) (lf 8389042205) (lf 8389042205)) (node (lf 1144037465621446814) (lf 140750642741316) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249018041) (lf 9445777921807710224476) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745435815) (lf 878307492130979886) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 9372081032898448162936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497681061) (lf 9445624755439914237964) (lf 130307497681061) (lf 130307497681061)) (lf 8658083905))))) (node (node (node (node (node (lf 155653) (lf 8658067553) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 1026927929101942830) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 140754065293363) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705812644037) (lf 9445669791436188024844) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5435940877) (lf 3522857) (lf 5435940877) (lf 5435940877)) (node (lf 7449468967) (lf 1135033563021803622) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 1153057303823384590) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1925227) (lf 8117360107336654782484) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3342691) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 9150620974244193681436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 96766553096206) (lf 6376104027) (lf 6376104027)) (node (lf 1007733) (lf 7674728336952530599984) (lf 1007733) (lf 1007733))) (node (node (lf 6509830169) (lf 878294296783290396) (lf 6509830169) (lf 6509830169)) (node (lf 11658900736126092673052) (lf 9372080991117006307372) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 53332690051105) (lf 129755660517446) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389615723) (lf 8781713156148537688168) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335443) (lf 1157564759124410560) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 878307492936286266) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012103) (lf 11811577904) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 6493974567954688507918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1728659) (lf 3473719) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715618958) (lf 9371657643955939688476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832803989) (lf 882803944261713956) (lf 14832803989) (lf 14832803989)) (node (lf 8389500973) (lf 8781695095570539806740) (lf 8389500973) (lf 8389500973))) (node (node (lf 18143888187405) (lf 3309935) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 8486340035802906968104) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 120956211920916) (lf 68725718605909) (lf 68725718605909)) (node (lf 1859763) (lf 8560181070686570725444) (lf 1859763) (lf 1859763))) (node (node (lf 1008911880453062808) (lf 878294296917508126) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 9371954894725486215220) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 130856782774366) (lf 15101321425) (lf 15101321425)) (lf 8658067549))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 1116999922857476160) (lf 3288703013) (lf 3288703013)) (node (lf 5436448781) (lf 16577708126) (lf 5436448781) (lf 5436448781)) (node (lf 7047274597) (lf 7674728318260832927758) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136348821) (lf 3342661) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 8412499009715336232988) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 990906273405468723) (lf 14967038103) (lf 14967038103)) (node (lf 131407411994799) (lf 9445624766435030515744) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223348365) (lf 3473785) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526425) (lf 9371954888128416448552) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 140748226822176) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114357) (lf 8781713136357328388164) (lf 16712114357) (lf 16712114357))) (node (node (lf 88253503491431971867082756) (lf 878304193193394216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197630113) (lf 8265042170506912530496) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 8117234002149041668108) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1153060609204256988))) (node (node (node (lf 10470137988) (lf 3424537) (lf 10470137988) (lf 10470137988)) (node (lf 3020201997) (lf 1144030866671910996) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 882803942651101196) (lf 7449731087) (lf 7449731087)) (node (lf 66527500509225) (lf 8781713106670514438158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429642899) (lf 3473751) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 8265042150715703230492) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 81373255860236) (lf 16711950549) (lf 16711950549)) (node (lf 7449747505) (lf 8117360116132747804708) (lf 7449747505) (lf 7449747505))) (node (node (lf 122608365609119) (lf 878294296514854936) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389091381) (lf 7379562415175108132908) (lf 8389091381) (lf 8389091381)) (node (lf 105784551419033653416149022) (lf 127555160834096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13872528070710259515496) (lf 9445723872015111913552) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6641602578041397330052) (lf 900827139401121836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 7305703363693911605260) (lf 57731139018789) (lf 57731139018789)) (lf 9445881521099733975230)))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 1144021519413788718) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 16577036300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134706081079461) (lf 8560289126291302236172) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 3288604685) (lf 3260715) (lf 3288604685) (lf 3288604685)) (node (lf 91277957943850287122137102) (lf 1144052856904466556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 936830091722645524) (lf 64327672045637) (lf 64327672045637)) (node (lf 909419) (lf 8781532965983954173972) (lf 909419) (lf 909419))) (node (node (lf 828750302635278484) (lf 3359079) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 9371720695450234617886) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 120955809267726) (lf 8255168603) (lf 8255168603)) (node (lf 111830139851395718072385586) (lf 8781532981377116962864) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863954589) (lf 878300893853155356) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 9371954891426951331886) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 122059750096976) (lf 70925010313297) (lf 70925010313297)) (lf 16980599003))) (node (node (node (lf 1089541) (lf 1157563659344150720) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 1008913531397734458) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 16577495108) (lf 15638077641) (lf 15638077641)) (node (lf 128108608643271) (lf 8560009904213916385294) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 3326269) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 7895963154052764991516) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 1112496871911751728) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104127639725) (lf 8707601881097975398432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129505521677) (lf 3539313) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 8265006128515753967656) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 130851816718356) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389599349) (lf 8560226106682844512324) (lf 8389599349) (lf 8389599349))) (node (node (lf 319523) (lf 878304192522305566) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 8412670162993851039802) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 140753058660456) (lf 123710025113761) (lf 123710025113761)) (lf 141304224768237))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (node (lf 368677) (lf 1008916280780783688) (lf 368677) (lf 368677)) (node (lf 7315628109) (lf 16577822828) (lf 7315628109) (lf 7315628109)) (node (lf 7047274569) (lf 7674737325460087685134) (lf 7047274569) (lf 7047274569))) (node (node (lf 7822230218758660702340) (lf 3293511) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961004) (lf 7084360458003596869660) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798001593970114710) (lf 1112516665268830288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654017663150) (lf 8707800039481580060704) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 990879889489035404) (lf 3219847) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622809) (lf 9150620980841263448104) (lf 16711622809) (lf 16711622809)) (node (lf 1008927827197329564) (lf 114360215797796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16443547861) (lf 8707800060372300988486) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044227608580) (lf 963877533915988008) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231053472) (lf 9298167925027583557696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023779) (lf 7305631306099873546252) (lf 15504023779) (lf 15504023779)) (lf 115457138711704186634616894))) (node (node (node (lf 3154239495) (lf 3490079) (lf 3154239495) (lf 3154239495)) (node (lf 97318390243469) (lf 1135024766928781398) (lf 97318390243469) (lf 97318390243469)) (node (lf 794705) (lf 1112510063635562508) (lf 794705) (lf 794705)) (node (lf 136904835915977) (lf 7674566191972782178324) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 8412670146501176623132) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 107761535320076) (lf 16711852185) (lf 16711852185)) (node (lf 8657936465) (lf 8117504231320823922724) (lf 8657936465) (lf 8657936465))) (node (node (lf 14966579343) (lf 878304192119652376) (lf 14966579343) (lf 14966579343)) (node (lf 4362510381) (lf 8265042159511796252716) (lf 4362510381) (lf 4362510381)) (node (lf 140202833862815) (lf 108864805060676) (lf 140202833862815) (lf 140202833862815)) (node (lf 13872528070710259417144) (lf 9445732879214366670928) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8412526040113556504708) (lf 1026927928967725100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276696404162) (lf 8486529217773582450784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 107598678076773038304280644) (lf 8781442889593360089100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70927023841401)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940892388331929636) (lf 954870335466537012) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729796874311) (lf 16577052686) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 9445795892225754628108) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3408175) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 9298023787849274884120) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509879316) (lf 1112485875721568288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 15906726115) (lf 8560226080294565445652) (lf 15906726115) (lf 15906726115))) (node (node (lf 12550660243) (lf 3539303) (lf 12550660243) (lf 12550660243)) (node (lf 1466519) (lf 8486276985408123666472) (lf 1466519) (lf 1466519)) (node (lf 1810651) (lf 130851414065166) (lf 1810651) (lf 1810651)) (node (lf 2007251) (lf 8560226095687728234544) (lf 2007251) (lf 2007251))) (node (node (lf 123705863938201) (lf 954870333855924252) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 9150449850652492824628) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695248) (lf 140751448047696) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17114816699))) (node (node (node (lf 2483200005) (lf 3293443) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432255140) (lf 1135014320964337722) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12175328519692063703106) (lf 13960110160) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 131407143526599) (lf 7231916388498450808846) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371656237074) (lf 3506497) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 401455) (lf 9150341751067296202780) (lf 401455) (lf 401455)) (node (lf 1761367) (lf 1112516663121346608) (lf 1761367) (lf 1761367)) (node (lf 138554371817644) (lf 8560081971703559094304) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 8412616109902717845544) (lf 3825541145) (lf 3825541145)) (node (lf 105180088500219139439820828) (lf 107762877497376) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389566565) (lf 8560280149878373056580) (lf 8389566565) (lf 8389566565))) (node (node (lf 15235080355) (lf 1026927928028200990) (lf 15235080355) (lf 15235080355)) (node (lf 70922862469153) (lf 8486511182484352008250) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101304993) (lf 7231763265011608305676) (lf 15101304993) (lf 15101304993)) (lf 141304224719069))) (node (node (node (lf 13355835527) (lf 3490067) (lf 13355835527) (lf 13355835527)) (node (lf 892973) (lf 1135017070347386952) (lf 892973) (lf 892973)) (node (lf 6376005711) (lf 17181335680) (lf 6376005711) (lf 6376005711)) (node (lf 7047258185) (lf 8560226076996030562318) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 9371756723147742019612) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 1112519963803762768) (lf 14430150809) (lf 14430150809)) (node (lf 8657952877) (lf 8560280130087163756576) (lf 8657952877) (lf 8657952877))) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (node (lf 1007675) (lf 7822230229749414133804) (lf 1007675) (lf 1007675)) (node (lf 1826911) (lf 129753378816036) (lf 1826911) (lf 1826911)) (node (lf 1040503) (lf 8560289158177139441734) (lf 1040503) (lf 1040503))) (node (node (lf 99517413531813) (lf 1116999921246863400) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9372062987713613070400) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 8707583855704349605900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358887647))) (node (node (node (lf 96217938911367) (lf 3260709) (lf 96217938911367) (lf 96217938911367)) (node (lf 96768634421388) (lf 1117015865977405536) (lf 96768634421388) (lf 96768634421388)) (node (lf 1835217) (lf 1112519959240359948) (lf 1835217) (lf 1835217)) (node (lf 136904835899561) (lf 8781370836397368541204) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1261025489527685140) (lf 3342685) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1098979476296319124) (lf 9371909845535072895004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711753881) (lf 122055186694156) (lf 16711753881) (lf 16711753881)) (node (lf 8657903665) (lf 8781587017975575740452) (lf 8657903665) (lf 8657903665))) (node (node (lf 8191210140627843072142) (lf 963877532842246168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140525) (lf 9298113870836938735660) (lf 8389140525) (lf 8389140525)) (node (lf 1144037465621479638) (lf 127556503011396) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712114361) (lf 8781713142954398154832) (lf 16712114361) (lf 16712114361))) (node (node (lf 6912548903) (lf 1144021519279570988) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276495052932) (lf 9372081019704308629600) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425541) (lf 9445615748240659480588) (lf 128108474425541) (lf 128108474425541)) (lf 70927023808609)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 1035935128759353396) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512069) (lf 10738393120) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041038983332) (lf 8117234003248553295886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 855780697969049742) (lf 8264852999531353325596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785941) (lf 1112503467907874848) (lf 121510330785941) (lf 121510330785941)) (node (lf 1126030764565946594) (lf 8707854076080038838292) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 119859250970780) (lf 3260781) (lf 119859250970780) (lf 119859250970780)) (node (lf 1368215) (lf 8264952085320225423400) (lf 1368215) (lf 1368215)) (node (lf 1794259) (lf 96766955749396) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 8781641067768174051376) (lf 2023603) (lf 2023603))) (node (node (lf 1008894837821505688) (lf 1116999920441557020) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 8265042163909842763828) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 130856648556636) (lf 15101321437) (lf 15101321437)) (lf 2072701))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160048162) (lf 963877535526600768) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15705260226) (lf 14765416540) (lf 15705260226) (lf 15705260226)) (node (lf 9076843046387410583718) (lf 8191147080333092323342) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 401449) (lf 7084324429206577840156) (lf 401449) (lf 401449)) (node (lf 12618104419007622332438) (lf 1112516664463523908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523735143) (lf 7674728328156437577760) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 8265096200508301541416) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715324264476) (lf 122056528871456) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 7852564533) (lf 8781650085962545086532) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528357437477) (lf 1144021518340046878) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 9150611983537613340730) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821457) (lf 8707502790911056789516) (lf 17248821457) (lf 17248821457)) (lf 1153060609606975724))) (node (node (node (lf 1155085) (lf 3277077) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 1026937276360065108) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1112477078286237708) (lf 7449731143) (lf 7449731143)) (node (lf 57731139051561) (lf 8560280120191559106574) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 84023517438318590189256710) (lf 3375445) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 7379562406379015110684) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 1112519965414375528) (lf 16711868617) (lf 16711868617)) (node (lf 7449944145) (lf 9445732852826087604256) (lf 7449944145) (lf 7449944145))) (node (node (lf 88521357582479) (lf 3506559) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362559517) (lf 7084387488397454164012) (lf 4362559517) (lf 4362559517)) (node (lf 52232909938719) (lf 108863462883376) (lf 52232909938719) (lf 52232909938719)) (node (lf 2089207) (lf 8191345275000580702288) (lf 2089207) (lf 2089207))) (node (node (lf 125905424130181) (lf 810742495423397932) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 8486511190180933402696) (lf 1630403) (lf 1630403)) (node (lf 55531981545509) (lf 7674584201973245181964) (lf 55531981545509) (lf 55531981545509)) (lf 140204578824383))) (node (node (node (lf 11678236815) (lf 3408169) (lf 11678236815) (lf 11678236815)) (node (lf 1062946280693858444) (lf 1117018065000661092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1112485874513608718) (lf 14430150867) (lf 14430150867)) (node (lf 1117020816129425576) (lf 8191093040436098662420) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1261038684137005076) (lf 3318163) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 516147) (lf 9371954881531346681884) (lf 516147) (lf 516147)) (node (lf 1117010369560772760) (lf 140746884644876) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 13577380159482921549872) (lf 8781650068370359042084) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 6509830175) (lf 1116999920173121560) (lf 6509830175) (lf 6509830175)) (node (lf 8388976669) (lf 8486529189186280128556) (lf 8388976669) (lf 8388976669)) (node (lf 1144036915530088606) (lf 114362497499206) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16712016057) (lf 9445795936206219739228) (lf 16712016057) (lf 16712016057))) (node (node (lf 11342766215) (lf 900827139535339566) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 2023475) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 8117504218126684389388) (lf 125909316706469) (lf 125909316706469)) (lf 70927023611969))))) (node (node (node (node (node (lf 286725) (lf 8658067521) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 1035935128356700206) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 9395658764) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134705812644005) (lf 8560280119092047478796) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288604687) (lf 3162411) (lf 3288604687) (lf 3288604687)) (node (lf 4228243471) (lf 1144040762276560998) (lf 4228243471) (lf 4228243471)) (node (lf 1744981) (lf 720657307662549012) (lf 1744981) (lf 1744981)) (node (lf 7449976939) (lf 7674728321559367811092) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805780629) (lf 3375461) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 9298275991627431346204) (lf 1515699) (lf 1515699)) (node (lf 6241869907) (lf 107761669537806) (lf 6241869907) (lf 6241869907)) (node (lf 958515) (lf 8117450194722365145136) (lf 958515) (lf 958515))) (node (node (lf 6510092321) (lf 878296495806578716) (lf 6510092321) (lf 6510092321)) (node (lf 1564735) (lf 8486511175887282241582) (lf 1564735) (lf 1564735)) (node (lf 70925010329681) (lf 130855172161606) (lf 70925010329681) (lf 70925010329681)) (node (lf 8523833403) (lf 9445795942803289505896) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 9482770506747171569856) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 900827140340645946) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399365) (lf 12013928496) (lf 14027399365) (lf 14027399365)) (node (lf 108203214755541699262988326) (lf 7231844330904412749838) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 6641584557038233780252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 936847139790258212) (lf 16443416773) (lf 16443416773)) (node (lf 68726792429613) (lf 9445777882225291624468) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214830101) (lf 3441009) (lf 2214830101) (lf 2214830101)) (node (lf 4362543157) (lf 9150422822457658785832) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 122055723565076) (lf 68725718605853) (lf 68725718605853)) (node (lf 1728691) (lf 8781541999571487998020) (lf 1728691) (lf 1728691))) (node (node (lf 1335331) (lf 878296495940796446) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9298023806540972556346) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 140752387571806) (lf 17248821471) (lf 17248821471)) (lf 8389566573))) (node (node (node (lf 882795696851353733) (lf 3260685) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 401453) (lf 1135014321366990912) (lf 401453) (lf 401453)) (node (lf 6241755205) (lf 15570722920) (lf 6241755205) (lf 6241755205)) (node (lf 66527500755045) (lf 8117450176030667472910) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 9150368772665060474908) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430036119) (lf 990906279244038224) (lf 14430036119) (lf 14430036119)) (node (lf 140203773452463) (lf 8117504229121800667168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682645) (lf 3506553) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 8486529186987256873000) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 96768029491236) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 9445795923012080205892) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044227608610) (lf 878307491728326696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194036617376) (lf 8486403099391829803072) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 8559955859918876213260) (lf 6913040483) (lf 6913040483)) (lf 2089087))) (node (node (node (lf 11543879812) (lf 3473689) (lf 11543879812) (lf 11543879812)) (node (lf 7315234853) (lf 1008923977362178134) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 891811141905858572) (lf 1712209) (lf 1712209)) (node (lf 136904835916005) (lf 6051252713483388846100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546503) (lf 3490135) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 9150485866255372320796) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101239449) (lf 87970325725196) (lf 15101239449) (lf 15101239449)) (node (lf 8657936489) (lf 8707655926492527198244) (lf 8657936489) (lf 8657936489))) (node (node (lf 10671546511) (lf 878296495538143256) (lf 10671546511) (lf 10671546511)) (node (lf 3959791645) (lf 9298023798844391161900) (lf 3959791645) (lf 3959791645)) (node (lf 105785658228184424664121374) (lf 129754184122416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 113643749955258445950943288) (lf 8560289163674697580624) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8412526040113757855906) (lf 954870334929666092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 9298167936022699835476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328745918533) (lf 7674638245168773726220) (lf 64328745918533) (lf 64328745918533)) (lf 9445881518900173848766)))) (node (node (node (node (lf 548871) (lf 8657838145) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 878304193998700596) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 9529876494) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 9445732841830971326476) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088333) (lf 3309867) (lf 5436088333) (lf 5436088333)) (node (lf 97318524477583) (lf 6198808653873847435288) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 1071938082557026324) (lf 51132995510293) (lf 51132995510293)) (node (lf 876643) (lf 8781541973183208931348) (lf 876643) (lf 876643))) (node (node (lf 10671595667) (lf 3408231) (lf 10671595667) (lf 10671595667)) (node (lf 2023609) (lf 9371954882630858309662) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 122055320911886) (lf 14967087323) (lf 14967087323)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669))) (node (node (lf 106113677910169) (lf 878304192388087836) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 127557308317776) (lf 53332555735073) (lf 53332555735073)) (lf 16980598971))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957412) (lf 1026927929907249210) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044949476249747652) (lf 13289021510) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777095) (lf 9445453619753585475598) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 8264898035527627112476) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 936845484885434416) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127590573) (lf 9445471644047699640352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6241394717) (lf 3359091) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 9298023796645367906344) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 140747421515796) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131109) (lf 8707800059272789360708) (lf 8121131109) (lf 8121131109))) (node (node (lf 811043) (lf 878307491057238046) (lf 811043) (lf 811043)) (node (lf 4362477601) (lf 8486457139288823463994) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490593) (lf 130857722298476) (lf 141302345490593) (lf 141302345490593)) (lf 141304224768221))) (node (node (node (lf 4765048839) (lf 3211535) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 1026930679290298440) (lf 3020201997) (lf 3020201997)) (node (lf 6241755149) (lf 15972810803) (lf 6241755149) (lf 6241755149)) (node (lf 7047274537) (lf 8191246159524894654478) (lf 7047274537) (lf 7047274537))) (node (node (lf 7822230220957683957892) (lf 3490121) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961000) (lf 7379508363183486566428) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101255893) (lf 1062963873282097232) (lf 15101255893) (lf 15101255893)) (node (lf 139654017630382) (lf 8781587015776552484896) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 6862999537914772619308) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520860) (lf 120957285662756) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16443547829) (lf 8781587036667273412678) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905424130211) (lf 1008913530189774888) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 9371954901322555981888) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772459235) (lf 7674566187574735667212) (lf 15772459235) (lf 15772459235)) (lf 141304358985967))) (node (node (node (lf 3154370575) (lf 3178789) (lf 3154370575) (lf 3154370575)) (node (lf 130304007577765) (lf 1144031966183538774) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034097864) (lf 1044933529236733964) (lf 15034097864) (lf 15034097864)) (node (lf 136904835915945) (lf 8117288049742616723476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1253401) (lf 3244381) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 9150539909450900865052) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950537) (lf 108861046964236) (lf 16711950537) (lf 16711950537)) (node (lf 8657936433) (lf 8191291207615796346916) (lf 8657936433) (lf 8657936433))) (node (node (lf 14966841503) (lf 878307490654584856) (lf 14966841503) (lf 14966841503)) (node (lf 4362510365) (lf 8486403088396713525292) (lf 4362510365) (lf 4362510365)) (node (lf 140202699612375) (lf 114362363281476) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956283625) (lf 8707908152260916215888) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113757855876) (lf 1035935128222482476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954873085387358340) (lf 9298185957018279116896) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304280612) (lf 7674728317161321299980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8658083965)))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440740) (lf 963877534721294388) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874309) (lf 12013699092) (lf 57729796874309) (lf 57729796874309)) (node (lf 8707908163813707907236) (lf 5903624714399380570126) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3440943) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 9298059816646293913624) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 936836688792412192) (lf 14832804051) (lf 14832804051)) (node (lf 16846266603) (lf 8781587009179482718228) (lf 16846266603) (lf 16846266603))) (node (node (lf 14698373279) (lf 3178861) (lf 14698373279) (lf 14698373279)) (node (lf 1564839) (lf 9150359772062875484200) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 140747018862606) (lf 14967070931) (lf 14967070931)) (node (lf 2007219) (lf 8707800048277673082928) (lf 2007219) (lf 2007219))) (node (node (lf 123708011454621) (lf 1008913529384468508) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600452128) (lf 122060555403356) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 16846250171))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 3959808045) (lf 1144021520219095098) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 13959618640) (lf 1794243) (lf 1794243)) (node (lf 131407143297191) (lf 7305703364793423233038) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371454885892) (lf 3522881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 401453) (lf 9297915703657241051164) (lf 401453) (lf 401453)) (node (lf 52232641372183) (lf 936856486645727300) (lf 52232641372183) (lf 52232641372183)) (node (lf 138554371768492) (lf 8707655924293503942688) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 6241361933) (lf 3506547) (lf 6241361933) (lf 6241361933)) (node (lf 8120639529) (lf 8486403086197690269736) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983196) (lf 108862389141536) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389566549) (lf 8707854102468317904964) (lf 8389566549) (lf 8389566549))) (node (node (lf 1017911383462019235) (lf 1035935127282958366) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 9150593969139103825978) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345474257) (lf 7305550241306580729868) (lf 141302345474257) (lf 141302345474257)) (lf 141304224653533))) (node (node (node (lf 13355901063) (lf 3522835) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 1144024269602144328) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 17181892736) (lf 7449747535) (lf 7449747535)) (node (lf 7047258153) (lf 8707800029585975410702) (lf 7047258153) (lf 7047258153))) (node (node (lf 5838675991) (lf 3260747) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 1153057308252569680) (lf 15101255881) (lf 15101255881)) (node (lf 7449976913) (lf 8781641058972081029152) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805829775) (lf 3383707) (lf 10805829775) (lf 10805829775)) (node (lf 137451705688242) (lf 9150395803058917769260) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825498701911) (lf 130852890460196) (lf 69825498701911) (lf 69825498701911)) (node (lf 974951) (lf 8781650087062056714310) (lf 974951) (lf 974951))) (node (node (lf 95119098552453) (lf 1135014319756378152) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9372081002112122585152) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8781370831999322030092) (lf 1876069) (lf 1876069)) (lf 141304358887615))) (node (node (node (lf 95668115988614) (lf 3309861) (lf 95668115988614) (lf 95668115988614)) (node (lf 129754184655012) (lf 1135030264486920288) (lf 129754184655012) (lf 129754184655012)) (node (lf 15034097864) (lf 1153057303689166860) (lf 15034097864) (lf 15034097864)) (node (lf 128108474212521) (lf 9445453623052120358932) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330428900450345598996) (lf 3162463) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098977826827436180) (lf 8412724189696705167388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253227720) (lf 127552744914956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7047094321) (lf 9445669804630327558180) (lf 7047094321) (lf 7047094321))) (node (node (lf 1318945) (lf 1008913529116033048) (lf 1318945) (lf 1318945)) (node (lf 3557138461) (lf 9371909854331165917228) (lf 3557138461) (lf 3557138461)) (node (lf 1008928926708973726) (lf 129755526299716) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17249018089) (lf 9445804936808404729936) (lf 17249018089) (lf 17249018089))) (node (node (lf 6912598055) (lf 878300895061114926) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 7674737324360576057356) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808577)))) (node (node (node (node (lf 1204359) (lf 141304224555201) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 1116999922052169780) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 16577200160) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 8559955861018387841038) (lf 1892455) (lf 1892455))) (node (node (lf 1220755) (lf 3359031) (lf 1220755) (lf 1220755)) (node (lf 1071961176731410598) (lf 8412426952121298173980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 117112149942421) (lf 990879885126164512) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941613) (lf 9445723839029763080212) (lf 1941613) (lf 1941613))) (node (node (lf 119859250954386) (lf 3309933) (lf 119859250954386) (lf 119859250954386)) (node (lf 2023591) (lf 7822257249148155150376) (lf 2023591) (lf 2023591)) (node (lf 2056411) (lf 107762072190996) (lf 2056411) (lf 2056411)) (node (lf 2056419) (lf 8707908134668730171440) (lf 2056419) (lf 2056419))) (node (node (lf 8265006124671624773784) (lf 1134992876326379548) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 8486403092794760036404) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 140752253354076) (lf 123710025212113) (lf 123710025212113)) (lf 8389615725))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 1008913531800387648) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436448837) (lf 14764925020) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266164902) (lf 8560081961807954444302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 532529) (lf 7822194192156302082076) (lf 532529) (lf 532529)) (node (lf 14967038163) (lf 1112518863486812228) (lf 14967038163) (lf 14967038163)) (node (lf 7449927727) (lf 8117450185926272122912) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312397) (lf 3408249) (lf 10537312397) (lf 10537312397)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 127554087092256) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852433461) (lf 9445732872617296904260) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139809902597) (lf 878296496611885096) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115288670369) (lf 9150620990736868098106) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 5903624713299868942348) (lf 15101206689) (lf 15101206689)) (lf 1153060609606975708))) (node (node (node (lf 3020136461) (lf 3227927) (lf 3020136461) (lf 3020136461)) (node (lf 3288702989) (lf 1035944475614822484) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 806234502648332300) (lf 5302181903) (lf 5302181903)) (node (lf 8121032777) (lf 9445723835731228196878) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671562903) (lf 3539285) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9150449837458353291292) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 1153049059969204328) (lf 14430052505) (lf 14430052505)) (node (lf 7449944113) (lf 9445795903220870905888) (lf 7449944113) (lf 7449944113))) (node (node (lf 122606352326807) (lf 3539327) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140539) (lf 7379535393577343860780) (lf 8389140539) (lf 8389140539)) (node (lf 69825364451359) (lf 114361021104176) (lf 69825364451359) (lf 69825364451359)) (node (lf 2023655) (lf 8560280156475442823248) (lf 2023655) (lf 2023655))) (node (node (lf 99517413499013) (lf 878300894926897196) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 59930430971973) (lf 8707601870102859120652) (lf 59930430971973) (lf 59930430971973)) (lf 140203773386943))) (node (node (node (lf 95668115988614) (lf 3424553) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433647) (lf 1135032463510175844) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 882803942785318926) (lf 14698586323) (lf 14698586323)) (node (lf 1049465172316979368) (lf 9445471637450629873684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (node (lf 417831) (lf 8486529180390187106332) (lf 417831) (lf 417831)) (node (lf 1117015867253129368) (lf 81373390077966) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13577299093589848621104) (lf 9445777891021384646692) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2214830105) (lf 1135014318682636312) (lf 2214830105) (lf 2214830105)) (node (lf 11658630516849915559964) (lf 9150611975841031946284) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1843297) (lf 120959567364166) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 8781695136252470034526) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15503532199) (lf 954870335063883822) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 135800423866400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134706081112293) (lf 8560226075896518934540) (lf 134706081112293) (lf 134706081112293)) (lf 8658067577))))) (node (node (node (node (node (lf 548869) (lf 8658034785) (lf 548869) (lf 548869)) (node (lf 15503515783) (lf 1116999921649516590) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 12013633548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474179749) (lf 8707854071681992327180) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436088335) (lf 3195179) (lf 5436088335) (lf 5436088335)) (node (lf 7449600047) (lf 1135043458626453624) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 792714901700608020) (lf 51132995625029) (lf 51132995625029)) (node (lf 893035) (lf 8117450179329202356244) (lf 893035) (lf 893035))) (node (node (lf 12416393365) (lf 3391845) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 9372080982320913285148) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 108861181181966) (lf 8255152219) (lf 8255152219)) (node (lf 1007715) (lf 8560172052492199690288) (lf 1007715) (lf 1007715))) (node (node (lf 88521357631641) (lf 878297595318222876) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 9150593962542034059310) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 140750776959046) (lf 53332689952801) (lf 53332689952801)) (lf 17114833147))) (node (node (node (lf 1597603) (lf 1157564759124213952) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 16577331248) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118569510) (lf 8117288046444081840142) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 7379454319987958022172) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 1112503468176310308) (lf 14295802005) (lf 14295802005)) (node (lf 110016824868412175078228012) (lf 9445795896623801139220) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129505521685) (lf 3457393) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639465) (lf 9297996775047603634216) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767885) (lf 127553281785876) (lf 53332555767885) (lf 53332555767885)) (node (lf 9224480056518695862450) (lf 8117504248913009967172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 303139) (lf 878297595452440606) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 8265042167208377647162) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 129757942218856) (lf 15101321377) (lf 15101321377)) (lf 8389501021))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 1144021520621748288) (lf 3288702989) (lf 3288702989)) (node (lf 7315497029) (lf 16577790056) (lf 7315497029) (lf 7315497029)) (node (lf 57731273498665) (lf 8560172033800502018062) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 9297942725255005323292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 999913478498795600) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654017663206) (lf 8191291205416773091360) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 121506840682637) (lf 3539321) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 9150611973642008690728) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 107763145932836) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549845) (lf 8191291226307494019142) (lf 16980549845) (lf 16980549845))) (node (node (lf 88255274378863047984037892) (lf 900827139132686376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 9298059838636526469184) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (lf 70927023726687))) (node (node (node (lf 11544002701) (lf 3490073) (lf 11544002701) (lf 11544002701)) (node (lf 59926403915789) (lf 1026938375871692886) (lf 59926403915789) (lf 59926403915789)) (node (lf 663629) (lf 936847138179645452) (lf 663629) (lf 663629)) (node (lf 128108608659657) (lf 6493974571253223391252) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429708439) (lf 3539287) (lf 14429708439) (lf 14429708439)) (node (lf 3557072917) (lf 9298059818845317169180) (lf 3557072917) (lf 3557072917)) (node (lf 16711852233) (lf 90169349013516) (lf 16711852233) (lf 16711852233)) (node (lf 7315726417) (lf 8781442902787499622436) (lf 7315726417) (lf 7315726417))) (node (node (lf 14966579351) (lf 878297595049787416) (lf 14966579351) (lf 14966579351)) (node (lf 8389091373) (lf 9371810775139363586092) (lf 8389091373) (lf 8389091373)) (node (lf 140202833862875) (lf 130853695766576) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872528070710259515448) (lf 8707863116264642429008) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8412490009117514285188) (lf 1008900880973979692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9298185950421209350228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 8117360102938608271372) (lf 59930162274341) (lf 59930162274341)) (lf 9408965512754617893054)))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 878307492533633076) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 12013649934) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705543946405) (lf 8707908114877520871436) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436219405) (lf 3326251) (lf 5436219405) (lf 5436219405)) (node (lf 131403519221927) (lf 8264843990133075312664) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327672045589) (lf 738678303241830432) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007723) (lf 8117504222524730900500) (lf 1007723) (lf 1007723))) (node (node (lf 12550660253) (lf 3424615) (lf 12550660253) (lf 12550660253)) (node (lf 1564851) (lf 6862963506918730334248) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 127552879132686) (lf 14832853203) (lf 14832853203)) (node (lf 2056437) (lf 8117504237917893689392) (lf 2056437) (lf 2056437))) (node (node (lf 123708011454623) (lf 878307490923020316) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313249) (lf 129756331606096) (lf 70925010313249) (lf 70925010313249)) (lf 17114816747))) (node (node (node (lf 2483134469) (lf 3195139) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468516) (lf 1035935129162006586) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 745549) (lf 16577511494) (lf 745549) (lf 745549)) (node (lf 131407277777063) (lf 6493992582353198022670) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 8412471988117571960860) (lf 4362477615) (lf 4362477615)) (node (lf 134704470204565) (lf 936847140595564592) (lf 134704470204565) (lf 134704470204565)) (node (lf 138554371817700) (lf 7231916398394055458848) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946329101) (lf 3391859) (lf 1946329101) (lf 1946329101)) (node (lf 4362543129) (lf 7822320299542938452008) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 90170691190816) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131093) (lf 8781587035567761784900) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 954870333990141982) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 9150539925943575281722) (lf 8657575985) (lf 8657575985)) (node (lf 15101305041) (lf 140753327095916) (lf 15101305041) (lf 15101305041)) (lf 139105067180253))) (node (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 1035937878545055816) (lf 7315234853) (lf 7315234853)) (node (lf 7315496973) (lf 15973376110) (lf 7315496973) (lf 7315496973)) (node (lf 66527500754985) (lf 9445624756539425865742) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957885309060) (lf 3162443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995944616) (lf 8264952078723155656732) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430150857) (lf 1071971067906097203) (lf 14430150857) (lf 14430150857)) (node (lf 1144045712696983726) (lf 9445669802431304302624) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 52229017165839) (lf 3391869) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 7084360466799689891884) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 122056797306916) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16443416757) (lf 9445669823322025230406) (lf 16443416757) (lf 16443416757))) (node (node (lf 99517413499043) (lf 1026927928699289640) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027619828400288) (lf 9298185939426093072448) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772475619) (lf 8117288045344570212364) (lf 15772475619) (lf 15772475619)) (lf 141304358985951))) (node (node (node (lf 5301985295) (lf 3195173) (lf 5301985295) (lf 5301985295)) (node (lf 130304007577741) (lf 1026943873429831776) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097864) (lf 1112516660705427468) (lf 15034097864) (lf 15034097864)) (node (lf 128108608430249) (lf 8560009907512451268628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (node (lf 828761849185206420) (lf 9298113862040845713436) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101141145) (lf 114358605185036) (lf 15101141145) (lf 15101141145)) (node (lf 7315529777) (lf 8560226089090658467876) (lf 7315529777) (lf 7315529777))) (node (node (lf 122606218043535) (lf 900827138058944536) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140533) (lf 9150485875051465343020) (lf 8389140533) (lf 8389140533)) (node (lf 140202699612319) (lf 120959433146436) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018101) (lf 8781695128555888640080) (lf 17249018101) (lf 17249018101))) (node (node (lf 1368103) (lf 1116999921515298860) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9298276029010826690656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678058756990325784612) (lf 8117450174931155845132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70927023841377)))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848227366) (lf 1008913530995081268) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1477237857281687620) (lf 10737836064) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9003056068993060733092) (lf 6493920524759159963662) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5570207763) (lf 3522863) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 9371954879332323426328) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 936847139521822752) (lf 14295916741) (lf 14295916741)) (node (lf 16040943843) (lf 9445669795834234535956) (lf 16040943843) (lf 16040943843))) (node (node (lf 102265185861778) (lf 3195245) (lf 102265185861778) (lf 102265185861778)) (node (lf 1564823) (lf 6862972514117985091624) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 87970862596116) (lf 16846151899) (lf 16846151899)) (node (lf 2056439) (lf 8781587024572645507120) (lf 2056439) (lf 2056439))) (node (node (lf 123708011454617) (lf 1026927927893983260) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 9371810779537410097204) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 127558113624156) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 16846119099))) (node (node (node (lf 4630814725) (lf 3326211) (lf 4630814725) (lf 4630814725)) (node (lf 7181131823) (lf 900827140743299136) (lf 7181131823) (lf 7181131823)) (node (lf 1925315) (lf 16577593424) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371656237060) (lf 3547567) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 6641602571436743295004) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248672326) (lf 936856482619195460) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1957999) (lf 8781442900588476366880) (lf 1957999) (lf 1957999))) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (node (lf 8120639513) (lf 9150485872852442087464) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726917660) (lf 114359947362336) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566517) (lf 9445723865418042146884) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351717) (lf 1116999920575774750) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 9298167921729048674362) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 7674485122781442850828) (lf 123709890896033) (lf 123709890896033)) (lf 139104664527069))) (node (node (node (lf 13356032135) (lf 3195157) (lf 13356032135) (lf 13356032135)) (node (lf 3288703013) (lf 963886881576763476) (lf 3288703013) (lf 3288703013)) (node (lf 5436465167) (lf 806222408020246540) (lf 5436465167) (lf 5436465167)) (node (lf 66527500738633) (lf 8781587005880947834894) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838659603) (lf 3293515) (lf 5838659603) (lf 5838659603)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 16711950551) (lf 1112516666074136668) (lf 16711950551) (lf 16711950551)) (node (lf 7449976881) (lf 9445723845626832846880) (lf 7449976881) (lf 7449976881))) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (node (lf 4362559541) (lf 9297969755648862617644) (lf 4362559541) (lf 4362559541)) (node (lf 53332690001951) (lf 140748495257636) (lf 53332690001951) (lf 53332690001951)) (node (lf 974935) (lf 8707908146763358076998) (lf 974935) (lf 974935))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 811075) (lf 8486457146985404858440) (lf 811075) (lf 811075)) (node (lf 57731139264549) (lf 6493992581253686394892) (lf 57731139264549) (lf 57731139264549)) (lf 141304358756543))) (node (node (node (lf 10604372102) (lf 3326245) (lf 10604372102) (lf 10604372102)) (node (lf 129754184654988) (lf 1144037463741677664) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839167571) (lf 806232303759261710) (lf 5839167571) (lf 5839167571)) (node (lf 136904835670185) (lf 7231862348601457147924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1261038683667218452) (lf 3211615) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 466983) (lf 9150593952646429409308) (lf 466983) (lf 466983)) (node (lf 1008923978503880856) (lf 129751768203276) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8657707057) (lf 9445723847825856102436) (lf 8657707057) (lf 8657707057))) (node (node (lf 2214846489) (lf 1026927927625547800) (lf 2214846489) (lf 2214846489)) (node (lf 8389042221) (lf 9150593961442522431532) (lf 8389042221) (lf 8389042221)) (node (lf 1144037465621479582) (lf 130855037943876) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141303956185273) (lf 9445732885811436437596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11342766243) (lf 878304193596047406) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 9298276031209849946212) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681093) (lf 8560181039900245147660) (lf 130307497681093) (lf 130307497681093)) (lf 8658083937)))) (node (node (node (node (lf 1335431) (lf 141303956119745) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 1135014320561684532) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399367) (lf 12013830180) (lf 14027399367) (lf 14027399367)) (node (lf 61029942616135) (lf 9445399576558056931342) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3408183) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082833550) (lf 9150296715071022415900) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804037) (lf 1112510064977739808) (lf 14832804037) (lf 14832804037)) (node (lf 8389501029) (lf 8707863083279293595668) (lf 8389501029) (lf 8389501029))) (node (node (lf 119859250970770) (lf 3342701) (lf 119859250970770) (lf 119859250970770)) (node (lf 2023575) (lf 8264979106917989695528) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 108861583835156) (lf 1810525) (lf 1810525)) (node (lf 2056371) (lf 8781695110963702595632) (lf 2056371) (lf 2056371))) (node (node (lf 1008911880453079196) (lf 1135014318951071772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 8486511179185817124916) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 127558247841886) (lf 141302345490653) (lf 141302345490653)) (lf 70926889492573))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966965354530) (lf 1026927930309902400) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241787981) (lf 16577691740) (lf 6241787981) (lf 6241787981)) (node (lf 9076870067985174806694) (lf 8707655914397899292686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190661) (lf 3260741) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 9297933718055750565916) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134471) (lf 1112519962998456388) (lf 14430134471) (lf 14430134471)) (node (lf 8523735087) (lf 8707745996286051516448) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (node (lf 16711622837) (lf 8412724196293774934056) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 129753110380576) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980582645) (lf 8781695121958818873412) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894308389) (lf 878297596123529256) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695665) (lf 9298276008120105762874) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821409) (lf 6493920523659648335884) (lf 17248821409) (lf 17248821409)) (lf 1153060609606910172))) (node (node (node (lf 9887797121271134789636) (lf 3375385) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7315267629) (lf 1117009268907638868) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 806241099718197260) (lf 7449862223) (lf 7449862223)) (node (lf 8121032745) (lf 8781650056275731136526) (lf 8121032745) (lf 8121032745))) (node (node (lf 10268893319) (lf 3359063) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 1153057309863182440) (lf 16711868569) (lf 16711868569)) (node (lf 8657952849) (lf 7231916400593078714404) (lf 8657952849) (lf 8657952849))) (node (node (lf 105014166282383) (lf 878287699444989976) (lf 105014166282383) (lf 105014166282383)) (node (lf 3959857197) (lf 9297996777246626889772) (lf 3959857197) (lf 3959857197)) (node (lf 69825364418591) (lf 120958090969136) (lf 69825364418591) (lf 69825364418591)) (node (lf 2023639) (lf 8707854109065387671632) (lf 2023639) (lf 2023639))) (node (node (lf 125906229502117) (lf 878304193461829676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 8486529204579442917448) (lf 1859779) (lf 1859779)) (node (lf 59930430971941) (lf 8781388846397831544844) (lf 59930430971941) (lf 59930430971941)) (lf 9445881521099734106334))) (node (node (node (lf 2214715405) (lf 3457321) (lf 2214715405) (lf 2214715405)) (node (lf 3288719375) (lf 1144039662764933220) (lf 3288719375) (lf 3288719375)) (node (lf 14698602707) (lf 936847138313863182) (lf 14698602707) (lf 14698602707)) (node (lf 1117020816129196200) (lf 7231916391796985692180) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10268893333) (lf 3514795) (lf 10268893333) (lf 10268893333)) (node (lf 516135) (lf 9150611967044938924060) (lf 516135) (lf 516135)) (node (lf 1117015867118911640) (lf 87970459942926) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 13577380159482652917808) (lf 9445795905419894161444) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 4362346525) (lf 1144021517937393688) (lf 4362346525) (lf 4362346525)) (node (lf 11658900736126495326236) (lf 9150620983040286703660) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 53332690051153) (lf 122059079008326) (lf 53332690051153) (lf 53332690051153)) (node (lf 2056315) (lf 9445777922907221852254) (lf 2056315) (lf 2056315))) (node (node (lf 11745419427) (lf 963877534318641198) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 135805256138803) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132933) (lf 8707800028486463782924) (lf 130307766132933) (lf 130307766132933)) (lf 70926889590881))))))
set_option maxRecDepth 524288 in
private def p41191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f2894c76d10550fb61ec83eca23f14640b5911e9083252c420512783ae08b2892c3dd0875448e1ec804307dd248651e8a470fe6290a477c8ef124222fa1aac2dd0a3a0d52890c15500ed447e87e8118a23b055485c511b8f221f8a88cc5c1222f10ac23a50f78b6e11ca442d0f7110944562be8472a2271f5414c86caa223436c2a646cf8e3a1a6431d86cea21f163c29b510d85ba0d52885c08b19f144263d38d9a921f25044875107a1c2067c0cd8343078d441623d8726a17f166c85f50f58b4a43d2497c92f0e15440e01c813d013a0332880c01f03cd43fe08f90fd803a01da435c8ff10d5215e4a58856a1f7103423750f99272216287bc949117123864a088e0a1eb1dd441050898a1a4222879c1410a9943c621d90ef8d321a5c39350ed82761532875d0a306421ddc41550e985d60c827a3d0e71e9a117c7a350e788aa114c7aa50e58b5611ca861c1472185438e2db846e9c9737d40408e4aa15716b485550e18fba15da86fc7d30d95437639f87c0a1b71e341aa50d987be1c9a86bc15500ee435600a90d38272018a868c18b08e5433e1a183c4a19b160429b50cb874e0a72864c2eb0195431e85181a0a18b3f3448a50c380c6019c01d82748b5316a423948a79242229a424c8ad1091430624f854aa17f128c2a548eb929623aa85ec50d0aed167e286859f0aed42ee1ec803d0c0e0fba85cc09d1fe542de04e8519023142d60a38062a1671d7c3ad857aa1631d7c3ad8572a15f0c443918638a15b18b436450ab8fa615da854c105094e027402080c6a14f1dd441550a5923a23c2851c3bb07820c82850c2e105be00a284fc62d083a102284ec04109560fb284dc15b02be0c8284cc1f31f0d247647d891ca12f010c1f85095887215d2818c75b074640c23f1c75b0fc5424e3c687baa1231e043a987ed0d7e1f22847c2db01760cf4179508d820a068a845c5b30a9942262d0854c91b323642195087873a0f1a82bc5c108e5254e82b8952922f252c48b5085915e420e4aa8952a1031d641a4877ca0ff06541e548bb929622ea83ec849115a230a83dc0831a0941e60fe863aa0e70e64839507787920c5c08545418e8e150283ac5f10e4d40ae3ac8349205541ce0fc82c3053541c63ac86730ef941be3ac902aa0db13042ba506b892a1c9a834c1050189419e0fc82a4a0cb0e9c36448df8ea21cbc7ce876920ae237a831c34320c30e741e4505f988a0c8282ec75b0f0e1f7a82dc39b079141663a387bca0af255449d5047866a1d448235055a08a085a43fc92910fd05f60be805d19c9414e458893f928224fa828c7450f79413e0368cfe912b01b444a504d8e92410a825c0f9209320e44a242f585b60bd2823c2170ed2411643f89291285410e16d833905e5410644c893ca07f023480d503d8e921ef245ac749202520ee41d88b4a077020c69048639282218a2a0c5410f7940e605280f4922324a448850378eb21d0481983090ef924b63ac8743067e1df241ec83d125a1c2a81ad00110bd218644c8860a067172c31d489992a22262818c7930fc5227641e889d060540be458887d928221f2485c955121540b64318941116140ae39f877ca05335b4813cd7b08223632493c929124d40966a0808d19f1408e0368d12a0431c7c190501f8666085c07c886590fe24a4432501d8f0e1c9a80dc08319fd40662078c2ca02f1d1480950159aba356c2078d58a0271e1c3de501181d60c82433c42b08e120e641c8866a01f352c2078d46a01b0b743ad87930e4d0bc616d82f0a01709341278de8a0133b9412a8dd6a00f020c674500581063432801ccef01023572800c95511bd3ffe3c387e09ffb09546c74ffb9af63fe60418d06854333bc675840f19d90a7e14f831505413fde2d98105028a068a7fac1af0411216e490885a9fe7144c08c4fa782ae054c08e87c385ba0d5438b832085df0b6c17747bf8f861c3c3df461b8e8e1f0230ac75d0402174431c43cf8c2a1c4430d43cb879e0c1c1e54001801a0004281844d026a10cc02f8fa7119d3fc61838315045d3fbe01e80629fdb1d2c3084feb902e0e743f14fe9868e08c27f3c1431fcb00e40314fe3877e0ee41904fe18982101a7efc2711fbb00ec0324fdb923222f649c88bc9fb30d041188fd7862a0f1a7eac0390292018a450c03d07dd22561458303112a2504450440987b610227e9c03d00c93f461358064846707f431e422d845a0c241194fcf840a172c31c4fcd929222127e5c3d3107e22e41f2848500be04842a74fc986720f227e3c5371f8b21147e1c92111dd3f061e984470bce00dc1f3488d8e8a1c9a41ac83511193efe348843a9f7b00dc1e983e703923eee460887591f621d27dcc5150e4d3ede1d283209f6b1a4435848879296221a7d0cfa1110d3ece28c843a9f631a2c140823a9f5f00dc10685e3038d148e29186a69f5b0d0c1e64fab92a224ba462c94911893ea64428fa7929220fa7d2c61f16d93e6e1d487871f353e8e13686b0909725244254fa1929621327cfc84310e324e443848fd91fe23f27cec47709713e6e3ad856b10221f8a7ccc75d03fa0c827cbc1cd03b600a27cac75b0d8a3e4e102863e9f23190c32a8b4a9f1f07f431c4f8d8996038427f4f8b8c8617142f64beb8ca219245f54f89844e087c1904f878b8a188a3b1c7510ec52a46192832f1521) (ReplayFast.packedGroup 6 0x7a2473c89d10f2085a07fc10701fe0c82452c8a511cd489e01f82f0a44b0f6c7df522380ae0c82910c4bd090512b63db84ad0a9d487e3488fb2a43b18347d1521b8c1a436a90cc1f90539485e2c08530a42b17fc4504833906a20ca909c62d0cf94846138803b00c1483e1378066a41b216c422520b818a1d3c0634859801e2162904c4a30191481e2dc854ca40b116c30f83f8a40741f41f352018d2a47fe3498726a3fb0314063874f05e147ee0f181e70c160bca8fcc79b0a6147de12691658d16069c8b251f5a2661c9c34a843aa3e71a2c42a51e18d2218048f051f18d16227a8f7c3d90875464e22d9192a3db40cc36451eb890a16cc2a551e98d2242b28f3c09f0905479601181e6a3c718348915143a2860bca067c4b307f503260678017019147867c391d4a3bf014c49c8079051a426c1de91dd8212068a8e5c60b0bf2472a8edc6a90875476628d8726a3af3d1c14a913902be056c84d8f89077a0b322f6c90d11ae17b28eac6af224b1edc3d79133224a1c9a8e9c15522cd47461368223007e079c01180c6a39f18741fe51cd8bfa17c48e5d1330a9a152c3d7906aa3930e7c4684fa38d223e8a8dfc445237d471e20891c0a38b1ec439351c38f6a1aba8e0c5e307cd46fe24683e4a37b0cec3a782f2a37709bc7e951b98eea16fc41551b78f361aba8dac0430c1a0fca8d9c42907dd46c62df91af905620a48d6c7870fcd46ae1d187930fcd41d62fe9074a353172c31c51a7901e1ef28d2d09b00ee01ec02782910641468e03b804f0641468625383f2a33f1754358519d8d2a1a4c8cdc497094a1c9a8ccc5030a65464e2f18411232546468c883e6a32f231445c5195898a03aa8c9c3e70c3e464645c88c507f9463e1db81af0549463630086b0a31717fc3585189807609ac03051878bce069c35390c5047546162d38576a3071f4c2b9512f8b7e44ba8c0c27d047545fe0ab811d211723448454fa180e23e8411d517d8e9612c28bdc1a7047545e631684048c271d2c30951778066072c05a85d5090a0fca447c0c70e9a077c19e82f0906f236444788370476011c13e807ca2eb140c8b8d171047545ce4748532a2e3223c46c516f884610228b6c4390d8d45ae13c82ce9f0f06c47c351698b7e13f28b3c13721cd4596144823a8f2f1e5c03d82912219458e28188d8a2c306bc014515f893a1c9a8aec3c30599456e098802d00bd456602083f2929f04dc4a751558bf6183c3935153891a0fa288ec03f22a9444630f83fca1cf027408c50db808212ac1f95099852a01e27e5cf8905993e7620e909c9f1b03f408183209f0f17d431485d29e8f0a5403d49558ab621524a8c05300f9253e04e80c69297090416749498c5a10224a0c053213d24e60298076926f0b74888493588923f2a367c7170d9d24ce3af8f8c926316ec239492f8eaa4262494c243201524263aa8f868c4b1d5431246278eaa189a311c7550c450f961e983e487d30f4c1f443e787a60f9a25bc757096d12e63ab84b8920f1d5c7ce47678ea21d9a3b5c7510ed51d963a887648ed31d443b444bb8eae12ea3e5c7530f951f263a987c887ff0f541ff43f987aa0fe21fec3d507f90ba616982e887f70f541fd48ff826e4472468c2dd21b522de7a3845121cd20be45b882e912f22dc44b4883916e220a434c8b710d122b64a088d0906f22b441b48ab915a22aa447c8ad111d21de456887690a322b4428489f9296227a009c94b002521be4a5886e813323fc04c48e591fe2392466c8ff1199240e494890891f7254449748f592a2253a46bc951120d22464aa8890915323ec45440db9272036a418c9391061232649c88c890ab252442a482d929220b246ac94911e91c2e49b870a91a724d438548d192621c2a467c9330e15172648185c88867235421948a391a610ca44fc8d10865217646b843290ab233c219430391460c0a429c89f0605036e42e80da8133214c04c482f90aa0262009c82f002520de41b8012906720cc00948319062004a416c82d002542461c99090a0f31d7483c4fff8eb63ffa838c34920e1425e1ec9096a06f199481b50338eba40ca7f5c75b1fd53f3e3ae8fce84671d74119440b87b6102a202c3db08091f7e3ad87de95230cc454847e78eb61f9a3f0c75b0fc1120e1ee84828efb1d643be47e58eb61f92179c2db05e518ee3ae863a9f271d747c9463f8eba18fa31bc75d0c6d3e3e3ae8f8e8c731d7431c463d8eba18f2203c3db080d174e1ef85d287d70f641f543f387b20fca1f8c3d907e10fbe1ec83ee836b0b7c0da44cb8ebe132a857c3d922a51c6e38d90aea13b0f6484e48a187b222828abc63504114556190810305d603128a9c0430952183c1f950c18b664302899c511226545461ed841b2139216649c88590161453e028828d00f145361468ff480eb05547f9819f003a02841db83bd00ea452e1468320924723ec49151498be6180c393514787b2127c1f95145852a1b228a1c03f03cd45061db8293059944fe3a287baa27b16d4239513b8f4e14da7d5c3030e163eac44f41ed9b1611646bd41e583da00640f2513980a20a5c03c51378e8a1f0289ac165064144ce28787269e8f3d1c22c845b1ed142ae28c90aaa263048488f50a5a14a1a9a452c303116e229286ec82721ba20a2897c77509fd44b6340867f0b9618fa895c67b09b6)) (q (ReplayFast.packedGroup 6 0x8c0f4536788ba4d9a9ddc72f0ecd4ee62b5939187521f928aad1551577010c1f9437186e20dd41b28b8c95732ae45a78ab706ae2aea5a7cab906b60d845a74b37a7222cdc3248b34a76f09b4991516f8c5a1b2414d8b5b80a645ba55ccab9169a0db45ad53b588d611a45b551298f6644a25afc251049637725abd3b516ca2d5c1ab8b5ea76b4ed45ad8363169d4ed61ae836f16994ece06c88de990300640314c59990231640448c68990302040478c80a763311420a8c2898bf4e5c6b64c5798ae317a9d7c20d05ce072a657d07d00bd31e643a81c298bf32bc63c808318bd315e62b8081011e31fa62bcc670112315a6d9cded011236ca9d6c84700bd4eae2f89132a753012467640e381c600a299ed33d2007401c8014e3f8c66102a6f4ce3f1bd236ec0448dfe9c7f4ea478a80831c7d4ea604780811ca94e9e89987b3094215429d2cd05274702246ac53a1a74237f421e8df0a74311242218f2aa73f420c3a9839326821c2444e539d894244ca9cdc555120d4e66024845d00e14e5e20a84131ad5401e0449006a70f02047215385a70e4e129cac20d1aa54a463989290a72724fc49253918cbe19345f14b4b8c9619743308b4aa71f10e49c6c75d0eb61b1a9c5c05508114e263339032a58700fc06480c705b64b0a9c3c65d0cc2194c5a35385a70a195432f8be0a70b2cdc3288b32a707132c20084fea7031a1422a8854a6ff014c7f0537d9f8a14ca9bdc8bb237d4de62818453113d4dde02483fca6eb3f0c29d524382d6490c0108076a6e7144c0a080630a9a005c9b8c11d261e04629b7c7c70ac94db600b8062a6d70d1c117536982763fca9b3c04907f54d962de8474a6c714640ac8574a6c31e9c29c535f91de14e2455c8ab11e54d7641f805ea6b70f944778532a2ff45fc08c5359887a0f929abc687047d4d5600e8513028204747f9930f0a994d4e2d7846ea6870cb49a153518a064bc29a7c72d0ec54d361028638a697198c82353498f0e15a47f553478a32046a9a2c029214207fc1905343842e40be81783b49f6f1c7c38b82051f6d1e263c4878b087549b6020926ca6830e4c3e4533f8c8a242299ecce11a06023c684533b802a007c0f553398532057c03d5337850208f299ac503087e2172999c7310ed14cc60ca83c8a65f014c03c532d8f021f22995c749211d4ca60699327815603d2992c7750b7e13e2991c6910d654c863c387e2a19b140c866531f8a1a10ea98ed1330f5e15228a3c043228d4c6e3e986cca6330ea43f352d78b624b5a98bc79b0a914c5642a85390d061e6c35952f582724bd2989c14100cd3f4601d8fd0a12b42542b983a90fc149fe93f90e6a62304742a7930f87422342986c161034101d609d8074a61710e4358530982764c1e289854aa60b44e416680792607013c7f15301892a1284900515f895e457a97fc51925fb04f487352fb828e483a97cc51302394bde084810106414bd60ac819aa5e744e414a8f4700f2013c7f182cd1f1219bc1d486cca5e310cc7e18530a5df04dc0ac90e6a5db05540cd51d18c024742975c7590cf547fe35a86b10f1247fa974c22304da0b3a973c05f1062210a972c5ff1f694b8e0b08076a5c3140c93852df8f6a16e42a684390d5d4b761e181a2a5b70f0c167487790ee247a96cc48324e54b5e3da8548a463183491851478c1a451a96ac8d1023d4b46306826d25a14b4e32183fc838f069c0e351ed8d220a5489c91ed0d614b461f9919d0d614b3e2d38574a59b05847a352cb82c215da878c3db21e14b2601b85e31f5e3eec1f352c78a3205ca922d24508754b1634886caa16f05ac85b488f807a223a951c74d25454b0e04d8320a58344343ca843aa57f129c21483eca57b3eec0e352bb84160b228f8c45b23e14ae68cb83e6a56f452c95ac16f00ed4ace2e58726a563145c28a9272a55f247442e52ad806e179c1f452ab8d0e2152954c8c911454a9e2628406a54b00e409e8062a17f14340a490be911f0274881888f00c14a8e0ef82f0a5431a1c44f529f827a3fba936c4a724d94a7613f929b8d0e08ea94ac445252a0f9294cc14100c54a5e222848d237e4a564779198a5271e7c2c7853aa5230cac3b2528f910a0f9a946c5cf08154a2e22383e4a513235447452878a9a152c3a387890e4d4a162118948a5070f6c2118fe08f271e4c1d187e0a50323f4469527f874204728dfc035237d49f61378064a4f70a247d052798a3a49de28d9272a4eb0f64921c16b0a3201dc03d843b003a0a44921811ea4e717dc3048726a4e33f0c219526f893e49b620d83eca4d705047f752698c0e07a27e6c03d1fa124d67e68934a4cf166c2a452658a022152931c84900bd498622f8854a29701dc8a58078a4bf0cf4179525da406017a92dc39f22194966011809303d20b8c0575257852e0a64190525589364802929c83f118a211c41a911100163ec2928c07d249f05bc0b88320a49b12cc1fc514b874a452a8ccc5832331492e13e8078a49304fc923c09d0239491608e92438f2a4432920c50d0a9148fe1f683ef0be6466a91ec1d1005148ee2d887751fc620aa864c5b10a91041e08390c8a4731a2c11d5237809e014419052358086147428d915507e5444622d9110a26b05a489a5233823a05a4468523184da0792917c11f245b0e8c3c9910ca457129c1f65229803e) (q (ReplayFast.packedGroup 6 0x23c6184b4d881a4d92419cb4d29ba308c16c82d505ae00c41e9815500f601dc13e8047048e20cc11c54dda9ba537e0458c16a9bb2d3461151d98a3a4762a13d0b9027e509a5a6d4b5169a3032a6dc4bf0e4d533e0b0807a9943014403c4c4d8036009c0f14c03811a30c25ffc09d023d2d3616880e5299e2d3416482cb06822ffa600c39711a12ffe16c82d700620f4c03d8079008e014441894db19412d36a6782d101ca31341468291182e2d3416783c3077a468c5ff8c010db2300a5fdc74d05e12d3662694cf29ba305c148828d07c22d3411082d117f52d3616a82d3045e536419d910d16995376148828d299e0b446268c1729ba0b3c1de8bfaa9bb0a4435a88d1051a0b44a6e822117f5537616a82d3045e0cec5a654d98e1e1c7430b4bfb97f6468e84d91a299430b446508c012135533e16894cf01cb0a54348914521321b2c16482cb00f603941d483411f31535e3af80e706414bae3ae92ea989b0b44a6b94d9182e055416c82d700620f4c6268077008e20c4a6dc889297d536616894d7299f11240188c4d299e52faa6bc2950d224e3484c86cb059201ec07283a91f11535619c905aa9a70b241658341045d534620883e6a99f09440948835275953361de82cea95b1d1430b4b4d84a22d32667cccf011a3282a2dc0dd22954ebe2ea879b0d694af601b92bca47f00cc9d75187885248fa5a7c447230d0dc61b88b4ea70311049c0532986524ca2447c88f27a54cd62299334a32700dc8c95331806a52b20b1c5ad02c52d2e3fe945a966f2d2c59b51c786724cc28c6c037238d1726136918c87af0f5c2e4409985b20262417c2d9105d454e01a9152a8e30e6ca38546b8c8651aa9bbc45d26ed51261c894488c4b191c31254078e62501a95fc041257d4ab622392aca6670cac99952218a2a48828adc44d22b542ae0ac90aa925f191c49754cb807a0fb27c3c6971f0d41c63a09070a9930b5416b94c78d1608fa8a1d14303c952fe34594bea98b104488854c3884211c2a60d0f7182d52fe16a82d704a208fa876c51321d947ae09d851323d552f61cc82a2a977245435345638a06158a9b7c58126dd52d6a5a807f28be305aa5cc5bd27bd067609b815728de0e5c0ce54b78e9a18427f0c3db1fc152d60418c30a0cb419436354b382ae0edc0cf54b18bfa1c9aa57c4230d0152b616c82d3091a02d285cc13f21714a5e2889272a4cf14349334cd5824e4a5a641ccd518ea020c64149378b3a24daa55c27d00e152a61d2829ca94f21c444454a5817200a229ec53d0875528e7c482cea94313042119178a93f014c94250e9a2c243a2a4ec5030a6d526e0299282a1b30f7486c5499883e11c2a4bc4cd080d4c460a0851300c6005c00d8ff302d249120a4c149013a144c98892fca92b04f485b5493883211c2a48c05327b5523e2139122a57709f495d51238c0e448aa46c3d50a06116442a548b8d921b341d486990ad61f8aa44c4251141468602091a0a5df146497754878bfe4fd2860c51302764302a42c42708d9520e21385ff07dd52062818538a57b4af41f3547f807a127c1f6547d823651ee08f809d029551e626084f6a8ef109423854758a064982a39c413222151c60c693c2a7f315fc9c088e927f151be04e8116a2c30f6c02b9160a8db130c2ba525f8aae03ea060c74f0182497aa35c1f50d7a2422a34c72d0cb2519e19a8764a8cb0cd432f876aa8c71adc3e454478722511aa30c0d501f1517e2de8472a8bb035407a545b8e56197c3b254598672515e3a482f0a7b31cc49ec54558d7e1fe43c29340a8a71e043e5539f83ea4e7aa28c39f0d95513e39f9012a89b0cbc4ae883b076940b681680f2a8973e7c0e454498f0a1f2aa23c7850ab21f2aa22c421129140be196902f0421510e19f82f2a8830cfc3a182f0a87f09b4359543d9f3e070aa1dc27d059950e63a780c32085461e127868b0512461aa1bd08310f150d612a9433889e017aa18c1a71f79228e45e88a28faf0d1440a908682c71f5c0b185769f63069c7d8542f8c623fd2a15c50d285550b60298028a85716742bb5429898a18d4190542782d20274922537f87b64dfa99bc68b266d50963d68726a847053403d542180a624e4203814d0966158aa0fc33d05dd50760488ebea6f310fc9bc541b80924442a0cc4370051505e14a932ea82b098c02f5101802a4402a09c5cb0c6d504641a823ea81f02840a98118a81b0cec177540b80a62522a04c60b0bf21c9aa03c32b05d150166c79403810e3442107c333041d18960f985c50c495006029863308114ffe30082711f694ff62d1846ea7f704b42c193f98a06112c89d53f7889200c41f253f58852127c1f553f385220a3497b909b03414fc62d793dea7df167423753ed87ca4fae4778530a7d301dc0d0804f00a2428a9f3c5bb08e94f9630086b4a7c7055449c53e188320fb29bed37d00bd4f7e20f846ea7bb058449c53db87b6106c7f0532786524c9a07dc0d9120d03ce07d82f901e54f661958766a2d31dd48b4522380aa488a913c0c9013a1d0c19f9227018d4f5e1d4811ea7ab050498353d3807a0fca9e8c93309e94f3e011801901954f3610893cba08a1da29e4c659208d4f1e1ed843aa78b014c20353c386860f229e0c8d712794efe0dd81bf070548a600a9228a0ef0d0c83b5041a0820ba29dec03f0196) (ReplayFast.packedGroup 6 0x357aab9c687291955c60a0827500cd55be7e088c1123a179c21e86e70dd6358c6b495150f361a1c12786a6aadb069cab5c2e71f7955a66988d5b0d0e10f4ab48d610dce1bac6b18d691f0e55aca8d8d5eaad730946139500aad310f4a928d5f0b1a1b9c3758d631ad254543cd9567292a346aab3d1bf091a049c9bad375117d5596aac8d64aac71dd42d884f8aac31dd433d555f829a15929dec4852779557625e9182aab71ecc2a4555981225552aabc5e7266e2302aaac6ef1a7d554e2bf8d3a86ff0d3c1bf55518982102a923c13d248d17b62e285ed0c45553e674809119c9243647d890d125d55360b58938aa97179c95e554987360f12aa3d0450ec908568228214aa8b0b6c16f81e8aa871e9c53e540d83a6503225ac7d30969550601b91c0896b169441440db812a012c07784b501b554fe06e8320aa7b1a1c127917aaa7744d485c55378dce1b5478f55318dc61bd47c154f9873e0a72a76c02303c543a609f90b9013a03340b2816921d105260a492e7186e09262078c2e829353e4619953129f2052445c88c129da35746c782492a6d54e60b5807aaa6f352c01b94e38bce4cde12d86872a2109266c7953729c6111c1e982490d0e20d46bd8d9108b64cdc42a834f0a0243fe0b590fea9c7363c22383d32a4a538aa9bd5371b1e54a60b585192a5154de8138f871b1e111ca9acd7b1b161a1ca468d892a02549aa99c6e91b1954c6a7c8ceeaa2320d443a81c7055a45eaa7cc40f2a2253e420a94f1a9e234f2a8bc09118310526a769517029233baa96c687038e21de43b86a68293363c0a4952d1ab954be242816b0a324bf4690848d1b12166c9ea552d9b1e05ac28c95292a571b5c6c855298dda54746c95521a45a15da0a4d521088e35741f083d31af6403c6c58037255a179c12d8459090a54a4690910305c605246c485030d0e069c42a886d039154a6242848d1b124f542d895278dda364aa92c03b253154862238d7b1a6e362c34395211a423f54a91d51b1b1154866c58d370076111c8b992991b115406a8085b10f5a1ecc83593d4aa3f49c49fd52e1a5c24feaa8ec7d30b4a15daa8dd48d2a3323a49fd5173a91a140c2c18127091a45caa8bd4ed081e5442a8ac7d321e9544e050811eaa23323ca87c0911ab554360a0950b8a26153a7fac62f1fe9167e6c4859f1b25542648e86a6aa0b049ca825507813a04f40635505891a4662a81c513023554060a0939d8b624e72a7fc51917fd53b6a7c94eca9fb16c49ea54fb812234faa7cc40d00a61024318940b295324e4a54932ea9ef303413e932ea9eb409ca77c415081e3602a76d4ef29d953ce09e946ea9df1054a7794f18122358aa76cd8d29da1ba46ae539d8a9a4e742a854ef9a6e105469e54ed9b1e10546d354278a26509a924c513249153ae148807b07360b2a91ec1e1247953a60f2904d059d479600b91e4a9cf088417581e4a9cb3f1402f52b5809e4ad2a71c8911b1153860b594df80fa007408f54dd88721acaa60c03f2982079499d81eb0436088491982df2345530616d82eb234b469418d94bf80a2452aa5ac29100f54eb6029893902b6452a973c75d0ebe014c205526182aa046a737c26d0c02088c97581e505b639ba736c135025e39b2845c1550a2604ec7f9811b003a48cc845523980be41f41f252338522057c03e520d88aa11446c251eb8afe162c6d24e6f9cde0a3414891a31da70ef411382ce9cdf01e403d82c9009e057c7c44ccf88a2114c6bf40e5852a533c99c86910d960394165871f07861f8a661cd171a7232b68df907d22b532766a1858b1a7132466a086df1a85323e2078d34991b15ac2b884f8991715fc2c58eda9913154406487b705e1321e0d392bc990b3b4c0988e6e98471d742054c0d834e48e2601c12b23312ff635784390a9123d604e923321cd224e2068d8d08224dfc6bd48919b163644419c5030d164982384c2e105ba04722c3c5870b223dda382c07702ca452a17dc8d102390b46a5a82d118190b6643c889105150b4617d870505a2022ca6042d7881a4d4a168c70505f620cc12082d905aa0b5c224803107a61c2402f90f70e0a0bec419824105a20b5c1698449025e04a46428c9117fa09b42388513191e1034a138fbd07be10dc2ea91d48e0b308c17d883304821c146458c0319291c1617d883304820b6416a82d7089200c41e988f511260904090812f0e0a144c0aa8c8726d2046c00e91c900f9321e018851302aa23fc7a38939191a3224a64840f126923d60468c168e0b04bc47f8c8685f70bec97394df05f71c14a2f883304820b6416a82d7089200c41e982fb026a224e02f8709908e20fc41a882d008e1c2403c42fb90660904a5a84490062327417d812927591c1661187051066090422480311872224c09a805e9127055416c82d505ae00c41e98847107e20d4416804700fa1c2613e82388e0b20cc12082d905ae112401883d30e0a1c2409a805f108e20fc41a882d008e4264a648cce8e13330c0468c9c8e0b32b40468c9085fb05ac03b42fb915220d4120870905fa0bec38282d505ae0b4c34e8c9d02520e041be94bf04720ec414587a911ea224a419d4b510663032645c2d905a6112401888ff191647ac09780b5241a017a87ec13b02aa43f47f952e785b20b5c224803107a6055403b8c39008e04d412e92e69847)))) (q (q (ReplayFast.packedGroup 6 0x16e40d195d50f36575aaead5d50aa1576e12a95dd2bb636346568d270b820f0c08281370345577620691191b19576e6c6913d1b2d5766adb83e6abaf1a1caba55d589d620aaae9c4f310554236090908cab7f020cadf55c9882a343aadfc94b214f1b9c687494b9296429cae482690b7e56fcae9840d223236443428d4b0bce0f0c34e803108920f84aeb92ad090a1dd4aa584ff1056082c082879b1a421a9c173891910e2072a292c8c11172230c48e885510921a9c292805eaba756fcaea91192ba6352aaebc8c1106a47daaead5bf078600c422483d32baa3f0445c88c310962314424805f024257640d1819f2bae053406e9377273209f435e82cd189e314433b8f89075220a2aecc5c10b5a16e46c88d8b2ae63622aebc03108923f04461884900be22e42f383d32ba610846c2868508c655d442a879b0a021494ad88d7caba73f04460883523ee3642adfc26907861a741f095d3081a446461b8c330b7e1dd4aa58829043e1f547c492f709fa039c0d055bd8c5a56fc9c595bd1f11574e01895d72232574c6a555d78062574caeac42b1a95574e2f38fc1118221d441a868722f6071c13e820b22b9572685390571a11429e04190a6aa9716fc3ba95c71055429e853840d12960f0c34e803108920f8468085e704ce16fc3ba882b0f36571c105952ca14f020c853820b12961124680826721d7069caa550a792960f0c0418d011f82230416688352ae1252e4a5840d21d616e423a83c32252088c01884492b92020c61b8c33214e364434282690eea20a441586810f0e1e6c2ea85f50e4e1a9c24a891f09fe2124082805f025e3482853c40d0b720f0c89482231f0e1dd485388290cfe1eb43ea862f0e4e4bdc24a84feaba3175435355c99a12304c6079129081a103c6838775105220ac34087870bea1c9c24a84bf09e957168ec811ea1d743ac4a551198b8211d2875c40d0d3a57124a5c2230786252cae4911921d616e41e1813b033e52cc0ac95cf8eea46baae5c8d1245a209a875d0571f0e088c2dc83c3225200c41669141051e020c61b8c330d0e44cc875511984460f0c4a595c92232572aae6c03f2b99572e0418d89195a348401f95cb090a5736082894eab9700c422495b72515572688c95c8ab6f04d465750eb8276503c19090eb0eee1e6cadb85d52ae9572611183c312963424ae486d51a25572611183c3006216fc3ba90a70f361a1caba85d52b6e4572ae3d5bb0e8a1a02ae2c3c30b7e1dd441588290f0e088c34086050f81570e10581c6ab8318143a481e4ab7f18b44a4867f2716015c3bb83212b7b0a4c3ea86ccab771a0433f85cb0c3156e67c692c2ab6f562441455b58bce1a9aa1dc20b287541ae250906aab6704ac887c79f221d56c601885490a9a12140909238ab5f1dd434055ad9a5612346cd55ab827e542a920c59d24814ef6224803107ce4fdc2ea93bca407017c2ea9202a93b160ca4e557d869e4922039d57d00e63572a68c44900621774a6855a98b7e209aad0c7750b7e20a2a95c13b2a054d86246850326c101ceabe95a100e654aaad3c5b309461542ac0cc01033d549e04c88d2a4c304ec2899260a18f1dec1a64149820a128cac0407382925684abe9339227230dc61991a325ee0c2c89095a500e6431ca9355a582aa01ea0a4c1492afa568a083c03f020d568e0458d36ab4355f46c74f4d9e9a3dbaacfc1a72591567636b86e91edd49660919258ab370f7c0d880289ddf179c2ee8eee9e9b10447a646898d12142c42a55958e8a186225ac775096955f6abe95951aca309461386d51ace1bac6b49599a67244e497b91a3061605548635597a1fa357aacad57d0292564e0468d30ab230ce4190558f8bc64af2abec08f0293052486b957ca953014c204932f040a52a2ac6c24100c1228e28188a3237d55f6abe8ceeab171dec33f55898d8a19ea0ccc077003a031419c8198a18f16fc863558785d60322abec14921ae55f22bcc75f0eb615e2ac2c2810d16069c8b84c878bc6090c6435583a09a07a2abed57d19d156060a280c6aaff1dec190557d8dde33daabdc8131ffd55e60aa9368aaef030417987490aa155a61cc83c6aa9f515c06441ed87320a720a4c1492a9e07b4ab45575888e0f9c7edcfdb0d4d55ce3429474aa6b0ebc767492f922224baa97c68508b62152a91c68508b6227a0f6cd5d1a6e363c0f688b92a4654bc6c895772ae954be01b8d4b1b1e55cca9755239b1e3574a91952aaa5316c42a6552383da22e44608d8f1aba54a4a91952f888e30dc61986e91b1a3e1ca4f9534aa53363ca948d5caa47538c6a541ed9aba363ca9181ed006a54bc6c8957788be116c6c58d7b293654caa97cd211b1e52546c584591af6527ca9941ed9b1e111c1f385dd1b1a07b46c8845f08b6362ca4d8d7a83db363c22383e70bba3634a97949f03d9548e6c78d372aea548ca955575aae6362c01a8d21088e0f4c3438fd525c23622ab9c035292a3482a91cd8f088e0f9c2ee8d8d1f82352c69b8f87293e35ec34386ed1b2654bc6c59523186e30cca80552f9b1e54bc9455569aa9e33baab2c39d0fc955664558382a1d300fc874554f8292553caac95652ad255be36a8d66aad35594aac956f2ad155c613e953caadf014c94286e71ac54f3e9e781e2aad35564ab2843d1ab655a46a28fc1117255bc6b095732ae2) (q (ReplayFast.packedGroup 6 0x103c9f18c2d04924fca3bbc30d0eee4f8c896415f834609f4663840d00623a5c1058cdf223209a40af9203194e32948d852038bce54f4a5381c682bf089c14a828d081a1a741f0920302be46c449c8248a4071b5462751b1844e4fca74bccc7081a1a741f08cdf0786552a66fccc7281e57542348d92998f068c9e68cdf20ae331ca078db099bf331c6c88cc719be1b9c6d44cdf998e503c74b8cdf044645746d84e97998e09a4a0781a30522337c6d883c3240646c46288c4f0346331ca0793f31b61337e6638269281e00c46d883c32bb63552663ccc72b4a068a0afc15f02b6426c7cc870d0e321d6430c8678998f09a4368940f034609f41468291198e3a5cafb90f720ae00c42248cdd19be3de48d18cad04423a9408182eb2b6e4ef2afbc6d12bee354274bccc7034600c413486d108920f4c74b86d51992332c92195ff1eca4d747ae4e978daa3a5a663d5d52bfa068c14882692c020f0c90186d52362331c2df8918998f068c148828d006211241e990fd234633149ae8cc6a4070f0c111803108924b8c0b085ad002a067c2bc812124065512b00c1a3281e00c422483d324861b547b5935d21163d8a9aec833026a4d728d8c777236157fe2dc8074abfb016c34e827904fa09a4afb81a3281e57f41858313063e355c9f9c3c30b7e4fcaafec1a305220a346108c1f1da60c82afbcfc1110b221460655f587860b2aa07d45f281d447609b911cabcb107c20455c98f8e3642a07d40f0dd6579aa1dc40f082a4f8c6c0540fa79a068a8a0cc330af3533c14885a702c215e4971805122814f360aa8f46a59f07cc8b5c3352799450697b91a3077a4c3283ec5e72ae93bf62f385dd1df916de224915b20fa454a0d1c1a3169a16da836c15920d9247e230885486ff20d443a85e72875068e0d1916b1b2645acafb85b7081a247c8b595f504aa00c422483d3044634243438c37186657243d0954f1af65794423883f123a22a442588c510aa574428080492b9230cc61b867d0d021874317877b07fe4b3c9cc827d059a45041d583210142054ca07811f02420dfa967c4b30a0205342ad92cf1b15579602f812f026a3484af28d88ab9311742308d7b2942362aaa7c62d250a45e4909867f097e18143bd90ef2a9d45ae2db95c90b6e103448f840f2bea088c7fc862d250a45e433f875f0ef6020c60791412445247e48f81a31b26247c8b595f78dca36328b5c91f0346364c12a891f2bee45ac423891d08921e84afdc6870d4d553e8329222a2d7247c12a80310892017c8b582272a9d45ae34e805b22d60ef4aa7c12f026a3484aa78d88923f020c48f55c981065722afad5f51b2257d40d195f98da6364aafbc5e71a9557d636a95eeabe7579c6c955f1917e216c05b55ef8106344aa14c0831a013a5e36886d31ee1387e91384fe886710cc7e185388b6f068c01884490b6e09a4a1485dd07ce230c424805f1c3e020c74b90f70dca3a7270fc6e5025e387aa14c2690b6e50a4af790f72bc557beaf794292bad578e6938cad1b2d575e0418d8ca0bf311c82f45b7a852068c018844907a609a4af895e30bba0f9c04188c11172230c41a884900be0484af981352bae1e6c1b48687047a01bc42a85011b2616dc6ce55f38dca578e6d587a1010600c42248d8d21ee578c6cb805f108a3f0c86692ef1b3d57c613481a300621124af785dd07ce230c424805f02421b9409a86871cba1b9caba809d24923fcc08a8e590f3616daaf7d4291a1d16de2db854c9d2f04bc3728e96abdb04d474c55e98eb61b32af1c1351b2d56fe2f385dd1aa150a612a95d528513a7609781351d3950a6a1481a32bd250a4af195beaa9f04140a284a32a9e569aadfc0832b7e352aaf1d5d52bc5447604e911cabc750a40d195e32bd2020caf3c6d31b21578ea1481a32bd2578ca1480830f42579caf58105007e00c4224894f25de121494588b91ff63624343948d1b15579e11180312bcd57ae6908cad1b1157a60418d92abc75794af155e7a4261754aeb55e5820a00fc251894eabc7112401894290106348409795e285f7005c17d5429abaa50a22d5c5ab08e9576e2f38fc1118221d441a943baa7a50ec0e355d588564d92a14c2552baa00c402d891f1c62179c7e088c110ea20d4a1455d584aa57540d180310892576c70c8cad025e3944af1c05f0b66210c45e928b2bc3121498455dfa6421b2aaedc6eb1a29575601f81050062112448f95d51186212402f81351ca202740a455d5807e00c49458485129d484e2119212923f1bac48f55d3910e08eaae1c0831a9556fe2f380310d0e55c63d09574a85338c4ae18e310d3a55c4846c2790591252e097805e923f068c68a49198eb21d6c41441a3ab7e252c1e195db0346103420891191af650a46c4868704d216fc2ee8449123230dc61985dd0d4e1b443cd88271b21246601884491232247c45e884922a6017c8468d20a85309a42069119082235ec2ee94290da23642a14c5bf081a446461b8c33078600c42248687104e574c7fb8d20904f20ac41387790faa488c20394290811574e3cd86a7123e498e09792628347252cadf95db0bba575413491190b8200c422483e7118621241e1805f0242068caeb879b2ba557564a595bf2bb65754aeec2690bba00c422495d8abab09a4aed85dd006211241f388c310920f0c02f8d890242) (ReplayFast.packedGroup 6 0x552c1688251009a112401883d3054e04d402f883f108a21547e185c70a6e1e0c456892526ba1becaf3c7a3219951e62d39478abb732248e8d03f1a1132262518145020a16cc7fb91d1077a3222ad9d24921720e84ad8d10d11a21a54357459d8b3a11caac8c2bf0cf5397e22a8e5eaa9701346d3943baa9650ec9c155638f4614ea9c1c04d27e64e0aaa5c07f27055486102867aa9df5754a2dc24d1a5d50ee026942fabaa34faa07c24d2b854fce0418d8ea77b09346805383809a3442987c06f05920b3c1cc8fe3278543860b690e0a517231430e9259808e0ff28a0c32100d60b34875c39d0d9501ae147806a90a7048c02f45b58eba1d6433f406f85b60b7c0f1406b85260c82026c449006201bc429806f009a1124018806b04d216d4094805f108a3f0c87591311b2d43ae9fd8d9f0b4614640b5952121fd2c26027839b16112f76a2d80768b6b219c026406f806211242da85dd07ce230c424804d02be095402f86e51a8644f403745b582be01344338d3c80d7057c87582550b6a45045ee85d500d5493609581231a45480e6858cad19f92f76018844907ce230c03f88491a1604ac02f406b80d609542da91410446013403f869d00621124685812b0f4e017c21595af108a34543df8fc30b1e43345ee85a31a19450649b804c8b6b09540358223009a057c018844919fe16d402f883f1086231445e83e70baa10ac33e95af2282350c3698d40a283187431693771a6924de21593528b6b057c037812102be01ac111804d089204bc68b91412492144c85c83a1126e23440b995b1061616d48d8c3c905994506343827d00624924289834f073e234449a823ca1d734f403f8d0e995f028c393406b806211248a0806b0bba0f9c4618849195e099c8d84caf8062112403585dd07ce230c4249141009a095402f812b184344c46a6406ba28200c4224826900d632bc7e0406b809a01ac1349141006211246a8868724064cbc6a48c2100be20fc8988d4d291a3fd46a74c2180f2013c010801d00f6307c6108121025635340b48f8921d5480e026806b052a355484691df8da6355a8a6cf8905914506026815f0062112469782671f82230c424805f226201be09a8d3880d700c4224914d0d0e01ac2f38fc1034e55d446088c3106a21249ab836900bd01ae8a0914d02be00c422483d319fe34bc7e088c11172230c41a884900be048434381a72a7a4d5c035806f069e20b442a80930a0204728a6c15f04ce34bc8a0c07f1a0144c62d7847296134bac58450eb859a0e6c2899244a11b10ac9f34ff588564ff2652d0b924924c3cad54bff82d62ffa584c59f03d1254628195b28b3f0b6cac8404d82be00c4224804d0b3e34dc6c688538bba0f9c461884904d246c22cfc04d02be1b9c0468d3c81b716948c1404d82be00c422483d3194a423469b8c35186209a42cf8d8b21d6352c11186872282036c4a88d7b08b2477c690812300be211c41f88431152231442a88bd0a1614241f385e50bb220f443c893b009a329c03e82e3226101362ea84591a96088c32082a71b264d3c3ba867b0c3a0ff41fc804d0ab6084c58440dba28242340af8d3704d243ac6a586870446167c6c58c31186a30cc61b8ca5006211241e9814d23be57ac690812300be211c41f8843106a231445e83e7251617542f285d9090a12247fa8e97293e44d46bd83230ef6036c22c867b10aa187428583fd11f6002c026885306a208fa7fac16902ca088c6c58d911fea579c22f830900a24534a178d93021618746bd924d2ac5477e846815f1a6e09a48758d4b0b3e362c6528031089200fc094805f108e210c42288a9117a3f0c94593fb090a362404e813f0a26033447a82e30aa2329c2d88d92a28342340af8d3704d243ac6a586870446167c6c58c31186a3294018844907a609f414682950522364422f91412bd63484289812300be211c41f8843106a1a2442a90f9117a08f494d850907ce0d3c0d681ab0baa179447d8ff5023e005c92c80ef01e20d444294ff5986630dc0b291350ef6579c7fa8d92a28345048d8c12900bd4506423883f106a224411e957d1b1143ae01884491f82230446188351092017c09581231b123484924834f034e4d5a2cfcca50b3e01ec0b58ca48b3f4234652815f1a6e09a48758d4b044630cc61b828d052a0a446c8816b256a01dc190913105d657ac28f850d0da6167c91690fea263007c00a8031089207a42ea83e7195f04a465750eb806211247e088c3109244c402f508d811a329412a815f08924504846820b044643ac697508d852a057c60c8c1d211a3a5c84c82cd009e3f8c3758d42a11b0a5434e805b211945060af86d51a813fd67f185b1235d3a5e0288ff48987130c8c14ca78f420ec41c14ca5994e329266fc08d1a85331e0418d14994f057c81f4ca582be209668481a380fe34da0afc1a302be4cbc663840d281e2094a77902722321dda412d5d50346057c9978cc7281e1a7402d824907860b3411183c304f20b2a124cd93081e361a0afc15f03460a4414a828d198e1034a07936504911dde6d584111b0d0926206869d2876224c81392e71272014c9e2840902b612fc38d863906424bdc388871d077a1f9c6c985bf0ef2477c9c188250a8e1f020afc1a305220a541468cc7081a057c1118cdf078644643bb82490b7e1dd48a091ae8493))) (q (ReplayFast.packedGroup 6 0x20f434484b8a6af0fd435b83eb0bfe1824a098d8d05ea187c5ce52bbabc630341a7827d29c149366198c37081a127c1f585ff0c1217dc6c6924ba26630d696b8c318db2364a5ffcd3719de34841ea844f04ce214c41f952f18622ffc36884291b1930c62808d2119de34dc227826710a6211c41a883f0d0a3624a3a8d8b02d6069ca9e935704fa0d3ca6f4bff889e0f546908d3704ce214c41f952f0a02211c48e8685093e0fac2ea86a70da61e6c8648d92926b32e40d447a59ada34cc310c08d19d506a60d48d6d0c4234dc6c7826f0d16019c0328015007234840a08d89088a45cc17e8d8a8c4335b431087a5126925360b5947b216d24d66778d371b1204ac22488a5108e20fc41a82630892116c1ea86b711221a2caf18855069e14045ff47a98a26492409f834f11ea24d4af147a58c4235b469b8cef089204a413188a5108e20d4abe95e28c4335b431080371a4233bc6c48449091a36246778d37249a34840a582e7114a210c42290f91f8602d48cc80931b1614640b581188c4335b40d486208f3b035ca9346219a4233bc2248d37024600dc22d83d504c62294423883f108621d441a88a9117a463434581a72bc6303442a944b069e0d4c13e82830bd2176c17381c3041614046188c350a3e0a9c16690ff0756362c9df8509107a21e44a682170f5201ec19187e920b514960d38875106a070c95d8c0c8a47140c345845b07aa492c8b8437f82d653fa0d4c37f2bfa06a46a58523254a339a291c04d081a4f9c8ef41a9a9fa06a223cc7a72c110f5e3698cfa835357f4223837f1a6e06a47ea83d51b1204b43d39609292a362a0d4c5e7006e111c342845b07aa33bc13381a91b1204ac292805f255a211c41f891d0a4654ba0d4c0a5186a30c428f82670bce00dc223868507aa04a402f8847107e210c424891d2a5e22f435392ad0f3a1e9423c849311b620f431081a907ad57f61bf8d331a8e35b4afe92a519d635bc0178267089e1a14095961500bd0dfeb0b837f29fa34da1bfc37f29fb219c36886d3126236aa1bfcd4b2c3234842f38037088e1a14619824f29fa36248b991531b16230436992b506fe364c1df94bf1fc553f612781a70bce00dc09282e7039221cc43a88a71182329c9568d93090a53f2b0ccd212c32586e2f38cef1b12099c2db561987ea179c223868519de099c0268853081a409c42388430da6247445e8d930d4e4ab43ba85b10f36121441584f509fe0efc070810aac2f34cc6b68d1d2bfa0f546b7844b024e1e9cb0491eb1ae157f689e9353085657f2b0ac847107e20d4a468d7102d6584e03d961184fa3032b07c33504215836099960b8f4e14eab04c83311d25272a8fc74905e9214e0168852a82b140c343951e914b00bca0a42e585ca2292b03c44f088237b2b00c68b108e20fc41a88c52c01581632a81c2ac07194c33081c6ac0308ec0059110abfb1b443698f40abd727740df89eaabc7069ca6355d785ce0722ae6c72b208d512e09782e72896017a7acc24f038d0a4614893449eaf103c20a8f589e973d5c7b684111e953d5e20784151ead1c6638c8616aa970f7c21b86b3295a1ac2947c037251e3032a77c8bd07d153a621e84451bf547f606e91fc9d3704bc74d543b89464b5a442c8852a81503e7d48c0c8b0f16342c34f5b8b1e3d6a810c71720414ef63dd87110d354e0e3ba93c2a62b04a40978d16a58f126c04f80c6a4070944168804d2706480c9638d29195a43dc6cc52c7809a112401890f71b3204d402f8843117a0f94aa084852b9a354a931d2c70239480eaff8d10925f01248c948cf892a120a2e3c22104360c82168c5c705a224bcaf188cf125e552c16885c704820174693807f08920f4caeb8d971a7a46fc24690e5117222fc6cf8fc308c2140c98a51eb8b4611ca497c8cf05a257f4afb48cf85a2343a244c26d29d10b462e3943b05a2122403f88cf126e575466148cfa8760b442e3848900fe0904a7494ee89134ef449b920285a350ec2e384490062503cb0096031a42498caf5807f1a6e30d469082d1089200c4097805f108e20fc42185b310ea20d445488c5117a0f9c1f28739090a12245fe879b2c0a09b435595c323ee176c17381a71b220e040e191eb06a635ec467892f26ed58167da94e91b224594ae15603ac023422931c5d507ce498c46156018106480c67e903f089200c4097805f108616cc45e95e107c9503ea1d85c704824ef4a74940ea77b09049de94e984461804a7493e499130c2464455ff80fe34fa74dc1351d353046041807f1d91171e60885c72bfe517cafb55ff9822575c2e355fd8b6611ccaeb55f780fe34f2adbc36f15993fee7c9867a9823219c6084c89860e0a92608c5c7034632242e3825118223fea909c6910d5d47ae90982bf21593fee6c495b7020a1214224803123d63fec09a805f107e23149b384b3264a364c45692ef1b1547ae082842323d644bc6c588ad1b2556de22480312b6e0f92aedc73f0f7951e604e8137023947ae2119478a3a347ac6ca85851b393e9e7d381189913171c64481a38106068a644cc892a95304604185c79a1e09442e3893708563fd49f38d0b1a1a22b468a45c7a3a2171c68448ad889200c43c1c13529ca579a2e3c2512a96576c22480311a1604d402f8843117a0f9c1f28739090e171c9778d0c8b8f140c2bf84531822) (q (ReplayFast.packedGroup 6 0xf546778c37186636240d48d6d08920134018803f0446363c136860103ce09449ae80270522362a292cc390a4a3fee0468c1a9fe7092c6734c398a4a023429292970506301c2928c3918162ff4a1d8c918bfa4eaa61ec03f044609b42e4860125d64f94037843708721a4c0f391e52b8247d40d7849b090618fc8954c398daa023467b48fb881e0132292c28307ea1adc67781a91ada00fc2929027085a363430ac04d0c3e363c13695270baf08cca09861503cd14962928d8f0c0256ca292c4490062013420684a30d0a088c1ea812904d2017c423883f123a54bc36985011b2616c4ad785238baa4c5c35343f18082129c21483f08a17092c8bd45098c1a4682248c28308f310a484e43f98446181cad742e5889253a2148d2b5007e539c0f3910123ca06bc14892508507124423c8ffb050655dc69f826f1fa634cc207843d1a5e345c01981a70d6e0b9c1258fbd0baa149435a8c9111821ed48df8d3885073fec23c8491050655dc17283f90a123f4c13792648a131b6c6b943f987f21b6c69343f9881e1b6c21e83f900ca019c00a81411b2e335417e8d9e87f309041378da70bc655b2172c6db1aa10a0e7fd847909223fccabb828305ca0fe469491bb1a390fe61fc843f07aa14247e981a700ca005417e8d710496148a284c3f9024e00cc21f824104de35d434581a705ce49d46d093352c1221d43d181c3039236bc10585d526ad0fe66b791bb1b310b966a391bb1aa50a0eabb8ff31ff611e4248843d050634a468c826f00ca005412581a71a46148c17e8d24850711e4207843d2aee3fcc7fd8491006a537c28481270b1a1234141935a850f00540324283824e46fc45f885b2662141421888b9118a230441a8cd5091a069c285803508b60a0c35e828707fa0fe4004804b0eae02d417284b88a13124423c8ffb1fe655dc20794df1b321b7c284450b849608ea284c24b1b3a12441378065002a069c3458c3d187200d423c840f087a19047fd845b07aa0fd435b85d705ce0bf47de85251b2a17a42ed885d0eea14242858b5511f624f43b154df9aa635341378cd500ca353c00a82fca2e700cc0d395d69fe73fec23c849129be103c8b995fd2be2103c0a08fef00ce018c6158c290482005c09282e70a263fcc08e8169069e4434af1871d111654044538ca71af1537e248847929be57caafed4e11a3957ce36a8d29262709bc98955f182823fbc033826f1ae9537eabb84911ff6537c033806304de005c6a982e7024a144c7f9811d02d24434468870f0a9a153c17a84e1159955de36a8478a9bf05042485173a9c2351a49ac40f082635ca23ccd3708f23fec2488d8d03523f4c13794de88f33fec24883d52aee45cc49a8fef1fa6048413792751b12363c6c5844b08f155de7fd849122e624d4a70c49f0852532a49ac9351dd145ce7fd83e1035306a46a5502987ea40a27fdcfd10921330eaf883e48923330c2488cee919f028c4674c31867a55da248ccc309220fd435b8ffb1a6e363430f94e11ada10b4813804d1b1e09b434591731862504ca93c25116d930c613687a5186236328b9c4491a4236248b991bf1b1622e446294fda98a011c17e54e19b1a4d64a6fc6d11b1d4d660218c33186e4b427fdccc309220fd435b822326b230dc69b8d2129be3fec6c794e10baa57e4026840d089200c43ba85b1225a0c6c184810b04d213fc429848529df53bc42154e1809a103411186b729c13fee111826d0c024f940f286b10e9241341798693058e0cfc7fd54df9a421adc6c494df081a12246c794fd0baa53fe13485b6a9fb088ca70d5af2be5537e02684891b1d4d662488cc31ada12246c7860704461b4c6c99357885256ba980c8352535330e6618c1b1986124424491108aeb14640b585749987330c04693be9987330c2078491011a01342448d3e9987330c60d8cc3092233ac3038223085256bc94b4cc3811a330a932c6d50db6369a661c4911a66330c910c6d51a7d330e0218c19183a4b42248d22109220f8466181a9986e06a288fc2fd19e5330e9328cc309224444125840f223e4a5e36f8cfaa23f301c6718c0b087a447c5fe85d52ad9447e6718cf119aa33cc0a5911ea4cb330c6724bfd8b621ed45fe93010d5d330e046849128b6103c0268d3f087a00dc35b8cc3262a017c42188bd0a264d6424292d71921124624892219a9634bc0468ce6a33b1a248ce918aa40b10a433e4c17893e16c43da92d717fa143c94b47a58f6a1ad2070d1330b621dd42a484ff09ea1eb40708727021648841838343235d175e17a874d182d12463d285d709224d5c9028d1719ca34e409883f50d6e052c1739265277f1b6c69e5357a40a02346788ce3024e0fd435b814b05ce306c932c4290bfe305c2348acc89231e942eb92050922127c3448c1b8db633d260bd44105ea0bbc19d867b0e220c2431f44918a3e1e942eb92050886023424f86891a7a104c60b8c1b1a2e4c54248524d85fa34ea902cc3522231b5467b4c358daa2ffe0468d3e8baf1e945ff85d719de36242268d371a42048c22d83d511b71adc13188a5108e20fc41a88910d16499495d4689885217862ff83ea8baf363c926849f1b1e348417393570852363c6c68513186912461738263005e116c1ea88a5107e210c46290f92222481400580090096512c05a85d70bc211dc24888db2002) (ReplayFast.packedGroup 6 0x1e6249ac043044624d286dc48501693dae0418c0e8e4b1c940418c0f0e4a023c612872504763dac87f8c14a0d3014c2044b53828a04149044891802a4262392cc0721b630a411d91010112224483487150e4a12c46248c151fbe0b6c6128c1f16a630ea880d10104752d4e137824b05ce12345a95101a1ae303a834c039028641a286dc23b21b6440488f50ff85ba0b8487f511f980e3f9c60a5101a1b608ec16e82e10106303c60a90ff82aa04dc08b50dba1b6023c0418c25181e3dae11d8709005a110c11d8c3b1ed605546208f471272313c61683d50f51436e11d8c07217704e47f7506985b60b848344f6b8a320b741708f6aa16f23149bb50a184da088c30081e4a13b108c316867ea0530834643502785be0b841ed942c8e1304ec38450198d224c7a7fdc42921753fce2ff841d07dd3dae0ac811e9ddf17fc90248b38bfe1aba30ac6ad0c3108eea8b823b181e021c60c423b984a3bbc30a8465183231247ef927d183e005401e8039213230a460a88b3189e10f4997827d0d16069c16e824b0476222c43588911f863104a828c3a9ddf30640468c068c2b1a746128615183e01be391871505be0b6c135803b1f9a01bc30881ea8c2b3bbc60c824f0d0e18544488c3a8c2b30a42f3803708821e9c30a957518824ec4a4d90189ddf3064343844105ba323c01e8053185a4a6461d886b2a363102647c3d9007a4282037c26b007601ba61ec26d05be0b6c30681ea98730b9c1258b50929b10a490a406f844601ba49ac2df05b649a2479c41d0bc1236e2428688919f406461448b3989e00246164893852a1a44364489182821c22435c51921fd20de56f836315a91c262898708905f031c19e80cc8f5309449ae470b889a11247934621a3fe1edc35a45258bfa47d225cc22304da18049f281e50d021edca21449185061242070c40909ba102a003c6d5050635ec0708cef00a6001c25c93db1ad912e602992830a49001e6c584b9000e45446c4400784d204a4227868527f623a447994751092001c02f44b99b1609a4094844f0d0a35b41e9804d0062103402f8847107e2474a3a86d30da236246c985b1097118569fd87a704ca42922f4c12d2c1515eea3a883e8a4b224c02644b98946113c973869d027e49242a882dd0f3643a425c8f2b1aa23bbc13386a689734b9c251924905ba43a485c8169278a131402984090c623e24ae3877b2a750fee20e912281c31b5407083fa895f12bc2a642918b9e18e2070c291050634846778d7b00a611e44228fc301c236249fd93db1b1503861418d7b00a61074204862b186630dc35b80e12bf112be266854e895721ac459449d9ec6160c7b540e1883a49bc9fa849f002e180c07042918daa0a42248c08d19d90a4614883fb8da23632148c2831af60a4402283fb0d0a0f6c9738053214234846778d6d1a9611e4026961b04ce179c423840d0da624749e284091b261a9c318879b098a48ea148c3fb0d0a0a0c6908cef1af635b41e98479107e0a446c494752936362a148c2831af60a446b64479824600b4a1a4291809a10346198c370d6e57e402984090c5618c49e2949b098a12fc14843fb888e581a1f8c4bf119d0a461118fe32b5e1dd42d88605105246bc3e8872685070a0c0048291007249f49108d368523002469b93bf05064afc0048ce51a6e110c141845b07aa0fd46998c8f052234bca2d83f119ca00c469c813500be211c41a883f0d164d74af188551a760d3c280894c87e300c43d4429180123394699803107e234fc69b84431832307414183d507ea1adc01f826d187a088c30081e704a234e4013935d052234ea1f8c0090daa34da0d4d0010971002600492a50505035e09e8060801704f48c4400980120a0c0058ffb011a116c23c804107aa302c6038cf10b1a10fc36a8cf70bfe0fcc242849d095e1a2c90086af0f364bc428091ee801700241418cef0016363406b8d8902561b446c793591a9646841268cef1b121134017805f108e20d441f83d5186630dc35b889125624aea06bcd8d186630dc25590db0da2363c2fb86092495002e67780090506116c1ea800b1b12113409580d711b6352a06bc60707e1002e24880098012002c49a9028801700247fd83f5001210b414186b719de06a46b68d8d007e1852004c3f500120a8404683f500120a842928d6d006209441418d890256113402f8847107e212441a88c51b12116c1ea86b711221a2c46c8501216e05aca3d834f245a531c11e857b001612cc35e83fe8013149461c86210a4a30e4046852518720a0c8138ff30a4a30e4141902719e2163467381a7006e33c461c843d0506029422d80d7106e17541f3928f11721af446292590011035e0d3868b006e33c46048c05087a116c1ea820b043e089c95e85e90bb642744639101008e0ff41fd86bd22e208ec282850711121c2c41880d7105d44063458c071816116c1ea8009256e1af48ba8cf2a13b1a2c6788c0718160f5444391f126f24274a63850119e600741a7924f28f6047241bc6df19f61a2c6038c0b08b6558430e8009008e014402783fd1fc6231c16688872301002622d909d118e23dc1fe8009223e1a2c22d83d50a0645c441b86bf2abd427634583d526f2447a813c62107aa023421e8cf12222301c6058223007e09b430093e503ce1e6c09680272c120a446794c398506))))) (q (q (q (ReplayFast.packedGroup 6 0x100c2e894a483ef0cf4a0f80bb017202fca208bfb0f863e440fb8b45168d439e5818647156541169318116968b08045a24f91886a047266cc9d30caa29ea3e1c33d072e1f0c9c382f0968f58ac7c88b4717e9327e687808319e92d1610394a495e353d46b94a9b810e37f23e1c397067a2bc49e18c9f15360454468922d221a40843e180212caa169441084df0ae52cd667a8c111a1d2cce59a8b330c9a19845ef4b33966a2ccc3258b44966b190c32a865316691f0e66c833d072e44348108af1078a327c54d81130e1e0bcc05f916103de0b6c38b85c70f2a1c7491688d10f86529410486cb2cba0cf41e282db0b8e0a9c9e187e9036e030436586372706439c87a8a6113aa2a1c397960f208a1d8a87ad24521ea266a922c72b0ec624ec4a1908310fe583c4df909113ad43d61bd89eea1cf208416d85c703be13bc3404cd9867a0e5c88690210e1e0bcc16d8af1078a1c5c2e387950e3a48b44688c9f15364f0c3e182c104060a348a194a502e60f6435990f50c21335e66b8c6f157e336264fd387211d2a6e19e8397221a1c3c54d82f2957f09a43d38abe98d7327c62d812d18d5327e09a8129193d2bc608296649537439c21a924495332a6454d8af10abe2bea54dc5590aae2bca54cca9b15321554551566980a201dab33c051051a01f2b32c33d072e0bcc9c3c70f221936e66f380891b7136ceb328db3011e4e1ab32cde11e06020c7195663acc63c2c36a8f02acc71bbc36b8f2eacc3014403e565f8896113c6f7565d8c8218da237c46f267917b635e85ecacb71e9c099848d15dd596626e84090995595e19e810aacab0e5c3e1818d02e6044c0288029007e042a3e1c1af0f85594e91e8bfaa94b02fca5241f783f607dab28c03b00c54a4e2259292ac9f1a6421d564d8f3e43328d4c405080e172c10387272352147434c93c6ac9712349ad5649883e4ff2b23c03b216959168329320ac8711241f353898d2244e414a8893271201ec3658f9b0d5d59060e995b283ef07dc014563f8e5a19443b2563d8f1e1f7aa08c687282157f62f395fcac770f4c2228832abb300c4aec42a383f20a8a0e5c5450f7d07160e58005038958e66a68d97041a357ab1bc5bb27bd49ee345927aac6b109c2385633a91a22e2862c6bf2be108fe34381a70d4e431411f545d866e5172b18c40d08e141f601b907cac5f1c3c38e8618ac5b1cbc8234b478c9a2d1aaf8d5f10ec958ae32f86490ca22d12b14c6432c49589e3369078ac4b1aec4ac562392b2588635b8f92ac3f1afc32f95f117e1587635f89598f921bfc4938958a5fb3f0c44545d1840217440da5245a21a027428e9244a5830c54183822882db146497e924702da4b02b0dc69123dd586636586c72c2f081431d54b1a9621abab0ac5032a5e5462836c5a70a3241b2b05c42527f9581e4749198abfb099c95e55f9853201f2af9c51d0a364522487c90f124957c69c986feabaf07c41558216ab670ceca2b4efd9f0a3bf47a0534f8ca24d3aad4c6652351569e16d833b064146b61d391aca017074ca204b8d86ee0d9c5c65009a01640225c7c35906e60dac5c751dd8b7e477295ec449257930f60218c3c801305d4004554b87b2552a74bc21d1d2d5676377959cab47023cad15593811e564aa98c6ef2a6154de3779536aa930624aa44c8b8b1a322a601c44d1805541611d8c32a75b4b9c9d6488f827a223a8f8c3d523e13ec61218fb0a4ff17e4a824ad5813a49fa037cfdf00dd1cf639e8ad487e3146c1f8470b88861c2aac2c26d27c92d2e19a8b4aa2a711148a94c978476325a666c72519994fe621f93f8a50f10e494355778f1e10eaab6c4112405557e3e686c6aa23090ca88551d8a3205aca8e518380820414253894ea2db187425987d322da460aa9dd1392672468a8eec3c123b954be1ea952ea6ff107c9bf5529878656a2a93c83f1086231445e93770c860f9a2f8c2751fa514962f88524aa2f0f9c4778536aa0b06c4319917aaa031dd4214867ea9df1a648c354e9884656f28a6d099009e0a54a75914ca3db426402991eca607426489c93029fe7427c00a8ff2a9bf09c43584c87841a111464354c7891a14eaa2dc6c720ca446aa1dc03d290550b620693e6a77f22e446294c4a457010491553ab80824f829aec42108d94d66212947ea6af13342024fc782623f1c8ad45618f8a15825fcc80917f14cc63f887f90fda2f425fcc80517f14c5e16183412ad123364668944a57b00c4a77805ea457109491552bb888a541295bc42526c94ace25185af0d87144c09f854a85231b0c1028290a40f1ed49034ff78f6a54a25a9cff7028a2d4ca2c95a6a51f17549e95269a7a61abc8fcc48523f1499693988a0a4b30a548ae52518a324f1a925c2fd02d621ac91dc05129f201ea90ac5150a2e10e43e993230d621b1c3d892b2a41308042e8863aa35f090cac25181814e501a5f8c65f25212b5619480ab05d124363aa85c512192ae612e82631dbd0dc655c837115aa2b241ac8aca95ab0dac1af8ad4979346048d78bc90ff22fc28d7c7f7101a2f4a8c0c809100e1fc45e640df81ba037c03b517b8d26174a8a8c4d109ce101a74cc079074a01da642ce99190a374274cd1511c0a048c74c5151824e04ac6e245678ace10ea895c7b526450bee0a085130b6642d42a694b305f5447e1ce9101872e) (q (ReplayFast.packedGroup 6 0x13cc54c847315362b5c7f18f8900a22d14b29956095af1c343ad82f1104217243e04a9b85b610b48ac874d17f64a8c8aa860d0f82335a54cc2db25ce014c63a840a817f0cf405f810a83bb07746088a9a83bb38ac6088dd0817f0cf4179874d0e861c3c386904d283e01841bf840d0f86030416d8197076e06340c883c32a56171c9a3811b0fc602fc26e923504822a645898f771c1a3a846568f3c80c30dfc0e787c3067a0b6c0908bf515ae0184590941f05e607745818c850e1a1d341db85c7017d2c8609087c328de49240c68be080c32fd40908060960713bc61840bfa8de045c8f2941e80c3462403080bf283d2b5e5be812106fe1f0c19e8b210e9a2fec338860105e62b5c38b875b17ee2d243e0882116052d2619e8b7d16421d345a44ad7867a2df4590874d05e602e45fa81210f860cf416d82c907322b5a5bec1210f860cf416d8223283e0bc43868b7c96430dfc59084f30cf52c865fa8b2098d70414a0f4bf58f86073c1bf840d058231ac0cb83b7031a0f0c09080c12a56046ca3793470872446ca0f847300f6372c36581df04da2aec6508bf5026637ec70486eb1c0d2fd66e18bf51b9132861688e1298d732846354dcba3123f94a0f4c6b82420304a858be1867a042c09087c3067a0b6c05c8fe517c231ac56bcad70b3d328609087c3067a1d24a2b904d04da02e4924811d0a3a1f0263acb451fc52fde277837e97d707c48b54bdf83e2583c19a872f2795209681f8824977b0a0c69a4bbb9baa0a0c6e54b2399c233bc0438ce495af51bc0c694bf04652af655e8ad706ce2bba55fc55f01f50dfe55f941f020a0dfa201cf890d010dfe5918abf283e02ec05c84030e861d24387870d0f860b6c5dd83b9104251bc822837f26064c625ddcbe127852df65f08f8896472afc0cb8403283e02ec05c870d0f862c8c1cc859f051a4112591c1970f8602e405d8be10b3e32848224abf88060cf41768bbb08061c343a487430e9a0bb416d833d0f862c8c8c48b7d177a030484b870f039e042c1db818d0786171c5f591e504da4d1c3f18abf17ee2f7c7998df102623a225fbce9b1c1d2f7e0af8e052cb6371255fcb131a4e2f7c55f4beb867a1f0c20182ed02160634591811697bf3e14b2d8f78977b0cf45918c311777065c0854403867a0bcc082840296fb088c340867f03be2c825a4c2f30f864922590cb7f05912c563ac875b10412c1e3008680957f2afc7a081df0d012afe3df8abf160e1e8c3d08f34960f2c143f88b06957f1efc79b8f45157e37ca589cb1310061fb457d4b13960a201c57c44038f86423c201833d05e62c0ea38946e88070cf417881cf05b60ee420182231606171a201c3b9067a073c20185b516070c7482f4403867a0b6c7f183b905e602e484787c30805073e3e1833d05b619040e787590e8624b4179908f07720f0c7f180b9080752fc82244018802197c3248ab088032acc3268b0284670e6c82241f78eb60e742cf41dd831a595a0e7cb13162a100411981f7067a0b240e781df03ba4e145a38403040e2df4a528b21164706440854b218466100458a81f716260b240ef8b23168e073c0ee93850806081c5be94a5209a1f0c32f8b2106d22d225bec65f139d2c8e32f8aae88071d740fb864105b6167c7f1839b076e100c83b80b92b3652941ed863a8807100c03d805896272c5420087c305822dfc5a3874d211e197c3248ab116260d945914b1588022df45bf8b470e9a423c58a4b7f87321d74102859e962b2df416084010c821f0c19e82db17762ef45bf864d16292ef65ef864d177a2c0a5efcab306ca2c925ddc75d00d63f3a5bec40116f60b24200823303ee190419e82db039e077c53d8aff270a2d1c3ae8b7d168a5294201863b0c7a1a5c8a04b7d84661f0c5dd904d06d22fda5bdc33d17bd100611981f70f860cf416281d908022eec5be8b7b17bf064405d810a96f70d9457f440183ee086c0ec82c504661904060833d05b610040858abb0176462463a947107363f8c7cc864b09de2f7c5f593df16f531d63e1833d0802042c05d946e96f719242358b7b15fa0174634440183ee086c0ec82c504660cf416d8197076e06441e18f992b4e46245f58649100e2dec57e805d18e908ce0fb833d0802086c11983b72b4e3a1e3868be3820a0bca119c4010f860b0c0fb85d501820cf408580b901762aec119932f17c241125dec36517792f861cd946e84670cf4161864105b62f7c3298f99046641e41ce86970d95194e32186530ca22f8a5efc4ef08e610b2200cbdf0baa07dc5f081cf05822d1c3ae8cd9080252945a284030b3e01641cd807a99b317543288cd888031004b2b4dc79bfe021c6dd4be1880207dc5f0803f2cad2f860fb85d503ce06bc2008be127860c649874be18baa0b6c7f1875d168d2f7e2ea9384880307dc2ea8b47076e1d742cf8205059209b40c69667270a10340608abb032246241e181970c820cf4239810517be0bcc8268c310e1e1c443f0863708024d8c5f08a991b8e3cf47c08f772cb63a826e3c6d90de23da25f0cbe11b8e480c709c135025e3a1a6e3cbf51c0e17746f74bf58266371c36f8dc097c33a746e48e091c26596c6f94bdf8c6a10b20fbc1f71f21192e5ef864b0cba2fd25efcbe10c922f7a7c8c33d0c8208bca0f833d05e21c44a208bfb0c822d1c31d83db270a) (ReplayFast.packedGroup 6 0x20d4a9e4ae595ca3092580c429225d2aee612805915762c045814b05805e307a581cc0f00fe3062580d2b715cb01647b58c329577190461287230e3e1c54188830f060a2c0c572829516024264966932f002a18ec44986cd0fc60f0c92c82cb045e075c1f78abb0f82139c270882a95cb309458294770476190438d8cd105062b92582cc25161e1a743928c33084a2c12587cc25160a10945874b0588e22c1461e8b0f999a1b9c6194b058c821c6c38a8311060a08bc59b877d078616fc58292e3261a005427583ec960b190418287150e362cdc3be83c3059e016402d871f061e1f9ca9482790c821c6c3568b3296071c24580d4772a09016602c947718652ace212847480b308ec85d80590e4a3194559805321321b54638405980b2301c86b823a80b30fd402c4affa6622fe45ea4afda7ce1df257cc18f00ed2bc634e872518652bbe12a8c5c95db4cbc6164aeb8b42058485e4ae982be301a572ccc1083641a2563c04d180d0166188831300b2323c55945638b06158a562c883128e519a561c7eb0fde2e1a55ec8b1127e1daa55acc670116325a559cc0f0106301a557cfd31ff609d2550cc251866023c603447ba13e005420e91790d320fb41f7847b22912a762c5858f1d7515b62b6911a95371b243f041f79abe33a40988d1a818307dc0604a9995322acc3308ae49533197c32e8aa68f871e6486c4645ab760f3a2ccc3d90d6618622a8c1f3042d14b61ce87e28a572094591452980e64cf21bfc08f19f507de0fb8c93011e326a155caf129ea317a12ec25f2011080e1018d5e8467564cad18d5c843b06ec6a842159a7201fc68542039a72022c67841ff80e637a20fdc1ff03f614b42948aa883ff2cf45a0852b156907ee1bf8aac83ef022c0468cb0839f10d4014411b84ba4022060cc5b18c2024463440618f86018419e81cf062a0f140cb818d032207dc082941f05e61d0c389821d018207f40fd831d05b6046c9a392352cb213d4205945f085907de19e8061039e0c541e28233067a01840e78315078a191419e8061039e0c541e28191032e03042a881f7078e1fa40ba87c303fe08541018bb7177e2c9c29582aa840707dc19e8061039e0c541e28191031a1f0c297820315322c92101c73503ee14bc19e8061039e0c541e387e9078a06440c6819702ea1f0c54d8b1f040611ac15982b50b322c5c58788fd16fe4a8c4a2962b0ec52a6e297833d00c2073c18a83c5032206343e18a998576080a155c2ab160508560fb8369067a01840e78315078e1fa41e2819703de2a645f78b41020a0cd419e941f05e606dc3a68bed0cb20854a344a9983ee07fc030833d039e0c541e281050f86018419e81cf062a0f140c68191032e03042a8852b022e005c00e807700c611cc54d4203a8de045c9b68a9883ff07dc19e8061039e0c541e387e9078a065c0f787c3018207fc5f28be917622cf419a836516e64a8c5f3865928d2250c43f892708d60aec1088701036e1a74a0f8fe704f507fe19e8061039e0c541e28191032e03042a881f70f8607fc1b48ba883ff07dc3e180c103fe0da45d741ff83ee0cf403081cf062a0f143e180c103fe080c32c864f06d2030419e8a2717562eb43a68b4505e5080e2968aae83ff0da458e41f7867a01840e78315078e1fa41e28191032e1f0c06081f7153a07fc3cd820315d22bb4554872b28ce250c49382bb08d61c0455e869f25462baa101c33d00c2073c18a83c50322065c06081ff0f36154454e81f7078e1fa40ba8b13040614a45508ab3155f0aec2358f192baa3c3a550c5290ec60aae4a288fd08d61662101c1ef15ee2ab454f82bb128621fcb0781b718d507fe54e81f7067a01840e78315078a0644155823303de03044cf8ac715de2c1455a820303fe2c4ca5282bb283e06dc8b542ab867a0c541e28191031a065c13e966104662a8455a8af900da0aac2358e3d2baa38da54ec33d00c2073c18a8645078907de19e8061039e0c541e281f70c8b1d0c5f141f795860cf403081cf062a0f140c8818d032e03043228b7f2cc207dc119c105209907de119855103ee2a743288aae95870cf403081cf062a0f143a68be29563265c0144991932200a254ec65916022b0c54e8aeb0a5201b455841f795da2c1456281f7156614a4558c2ab1c71191632290e715fd191657e8aaf0c8a2ac257ec64f0cb22bf259dc6bf26812c8667295a32b263ac2589c72f0e6a2c12581c33527752a7e32f9466919b01cc32941f7953e01b456241cf839e0e6c3e181f708722dec08d46538ca6233404280891d91233672980911c5507de5bd81f68ca73acc71e80871e25105e466841684672bdc57a8659155907de11987c3039e0e6c08d8117003a01f419e946f05e61d343a187110182028c28e831905b6507c8aa8513002e41340fb80610d961abc329819700c611cc99e46538796208427784d90b76101c31f86790c96018c6f48db303ba3874b2d8e5a8c97194c3254ad7a5461aca54dca9b1b7237ea54dca9b010204bc7414a9b825e386a54cce83025e379a2cfcd0b011236221bfcb3b0a5e2d020e7c33d00c2073a119c061067a0e640e7c3c51d0e167a05fc077053502e6205867b085901860308b7b1b950186030837f039e1f0c060833d05b602fc05c80bb28de492408e9471031a0e6c11984350872146c28e84dd09de))) (q (ReplayFast.packedGroup 6 0x396e02e8083011e396c281857f177d396e6b08d0d052a0b225ecc75d0eb22cda5cec6a9278e4e3c5ce4b319d061aa47b586c696332ca43068b19082a1b6c6bb4b19965211940f081db007617e430086ad0e8a2c64a09846b16612c6658c934d265e0b2499e4bd796523c645eb8bd896332cdc5e08b1897b31b6c6cd4bd78d3a2ca43928e830bf2180435486c70eba2e745ed863a978b020c6854b9d8d52396c9e3878b28112ca65948f1908ea3622594cb2908ea2db601f8d2096533c6401f801b0c1a1aa43a28b29096211f421d4b69888a4d7c8a94b2988ea2da258ccb190c9a2db45ce836b17892c665888b1906d62ca25cccbd70c9a2cba5b4c1e103b600ec00a860d0c021ab43cd85d5173212348a988bf1f863ddc5788b2f17b219345eb8f79206e206c5b44f798eb2006c203878928113dde246844505563f846778d8b02625202203c015097e101a5e0c81b12b52e663068d6c96d32da45cc836b17813dae3ae801b0d523d1621d87890a2a502279acb3d080d2f66597865f17b133263928cc896ef3cd45bc87f116ed3926785827f1c91120e24194089e7b1d6427a4f3784a2017a71ece3d05a2391a78cc6a900363c6279ac7f7100e2e02741c01b0c1a1aa42ea8e831d663c66289843a9d6730a474dc03f007601bc6038c151d3630ea74ec0811ab13a6e12385b69d071e1c3ad86a91d065022743c2cf26793a0e00d851b087539b618a863b20c9396e00a840708fe489259ec75f0f162cf25fbcbf707dd1f7631d863d0b9e1f743654e2b865e40b41da4c658c2e09b43084347868e31923ddc7870e7e203c3dd439387260accb0e4e1d8a8e416270dc32b2c7d36f67368dbd0266373a709c78d0f81383e12a8eca900328244008a069c1b551c10c4e098cce504a703c3330e5a19643b44df3830603e26f3c39905860f322f6c73b03ea17b25bdc46b1ab9237646e886901e521961618b7a841f03cc432820e9ba303549934dcb8d5a44da6e4c18101e536e62a3861a855f0abc1c483b49b670d0416283c699af06448674cd186820b141e24ca186720f12649c39905820f12648c2f705fe0ed4829946885e3074c1784c8f86620ed4829963e921f1af4a35890f0dfd3216911840a98eb412c3b440fda46e01f2030c0fd00c12f6e36382050d952cc6598864d17b5130e904863b07be00a225ac7d3096a169486f86cd07720efc21c862f09860c82638c6910d8d2ede3da826d17fa1acca6e860b2402125496b4929806e2eda12ec25d0237046c4948ddc91f315fc2818453052a23e4a11856491f3114c47c88c907fa011c84c4c6b98223efa632c1f910c12c0608284a71601317e9038c9125bd31763af875d0809316e8a493f49883143c288914907d612a421c91330c56174c00f84089863010c85786071f0e0fcc616d133093243bc8f74c1f86160c1c0b94c118a1e14925fbd2b12c352fd628d940897df006c0324bed886e0f7c1ee86050cce557c3934be98f561ec486c4be789da28da5f2c5030f3e485a5f1c74905e52f8618a830704612efe22286b30d621e6c2ea9516976f178c0e342ad83e20ab4b074bb18e5a4f225d7c0bb283d2eb61cd8172975755e40aa801d00f92ea6281845f25e12e1e24683d30a6623a44768855117a1a0c8cf9152923f140c48f4b7f8b8e0b325bec8150fc12dee1a081f904512d261198ce8968b145421d4b3d88fe5022599ce9905392c9e21291e2895b10e42569254964b015c31a84089647075c33c4b1d88da18b49ab4b1788220132589c44923252c3e222964a961311cc2388295265e4e22582c2951d2e088c84c807b059a005400f8b08960701e402782c929d6171a57ed04927b12afe40e854092b70d143be48e5873a446a430c3a52a7d157e39e8861264d0e562af8395157e514c472895a95df1d0ca2140e98e5a1da2071c0e901c52bb616283ca95d3035423b80ab097640d407b4ac7ac7a417435949518496578a49ac05911b301bc614471b8d5e09b430b43138d16116c46c42df881a0b42037c06f0e4a30cc433806f0e4a30cca4c806f0e4a30cc61287230e2a016416f86171fa2301c22480310baa0c141888313061e417c62483d30c7630b4208895107ce16f42d185af11722c0c6208c3b112620cc62742df860a0c44189830f20be01bc3928c331892309416f82db126a08bc7e8826d26763e8c0f58c070d6a1c6c01f84490f363054af28c2d082225442be85bd0b5e3064ab38c3a92a301bc3928473186524d6037872518660c141888313061e417c391893480df016461287230e2a0c44187830506261a7403789511fa21864563822f20be24d6a4c863b168e24d42768472958f219c0374951984a2b1c5768ae900de1034603935304aa2542576cae9180e3114612804d081a10445818c2d184a2bb483482950e352ba65748c2492a310340188447183230ec095805f27ce3fd44228c5318823f0c4a84ae584460792037c06f1865233e1298aba80df309411d815f0daa301c612806f183e08ec1298059157610349d888cf189e43544a44abb834e179c34384471f8241f47de88c106c6504249ac715060a2bf202cd47715760c4418783050626417c6128c330e4a016402d893515ca099c5774ae5984a24d460f8c2500b22b946198935160a08ec392844105ba0b840aa811700f6048413e805f108e) (q (ReplayFast.packedGroup 6 0x2aec6c94bef8e9207a255dccdf19f525de79a8d931d6625dc5f78abb1d4f006c93e83ca97df25dc7598bef04de3a9a55dc97715763cdc759843700422fbc1378d691dee2714960847108e63f9433a866f00f201dc35781f91f3631c414e4c6d9446263c63683612c82283a77bc97717de09bc7c04abb803601944bb826f04e235a411689c51fc636aa4bbc9771d662aec1e58ef7138a3e0615d8d689def3acc55d8ef7079635a46d7897704be27840e98a0f1f02288c1b18361148a263c3df854508e53e0675980211f02043c03b8fe59a2a02146a14f81886a00944c7837926e2291277bc01b15763b7613a8064957736bc70583d900363f44433806500c60f3cadf824108e611c489881cb081a550c77b497792ee3f446b48eb315753a9e6b48abb875a350a4bbc8671c16006c952806500c609046d583d9079e3acc1ed8d570bc62aec76e8ea703023e045d789769577361c2088aba9fc708346ab4f91941e0d8c5114f85939e197c53d4f8185ce178c50c4f3580363cd46b4927d1e6a35a41ec801b07b601947e882411af211946ab8249157636ba7bdcf7913c20d7c5074f7986b20d5c4ee4f659eca277c1bb8a329ecb0d7c1b189f09e6f10dc30094de9e6b3acc0488d429dfb003c0e14eb387b235e47598d6928be0f6400d83db1e6a3d9479b90b500ca3f4493e87bf04823bdc21683d9079e294c52687a71dfa178c77f4f3799f63d9479a945f1e6e36ac1ed83df0c6e0f642168a4f1b0e187c6d84f379e6e3acc6b480212132331a77bcf7b15763bda7b2ce9b1ec93dde19a8e0c9ecb3d943208eb31ad23cd41688cfa9ed74bdc8634f65804244827a2c02100f20a341ef83db213218fc21b86b1057e4bac33d877b22953cdea2f8d929d673acc74d8cfa9e6b517c1ec83db049235e278cc55309953acea2f808f1b253a6e00d90d29d07291450f83571465396e39787629c170f646bc4dc380be3f1429c4c6d931e288c1b48a4497eb145cb274b9d849e54b256cc6eb0dbe3c8241bc83706ae0dbc56c4b99825e229259ec49f08360faa58cc51324492bc62c5956295331524061854c8fb7180467a46a98fb64b12170c2e101465022241c1532a25100624185d50d52183478c8401173200549e38b3d15e1120e5fa85d50c02183478c8a9908022e645ce87ab1d06005c21685bb10522c6448c84e709b6120a5facb9d00361aa440e843b16331754300860d1e322a642008b99002a2cf4239842d15e3102c3ae8bf488033c640f0803f0076006c00a86a90d5a2c6421d840100ee3a6408a815502960dc41e2830d060a2fd2200c60116322bc45ce8f19007e076c01d80150bf21ab403c91ed25b60b3c9a68b6d0296206c2004b1996322e740ed860d0d5a3414040807f1ab24b6c6994b4580fe34ea58cc5d500562a6420696431186212458c844d1e6e04d458ccf19007e348c78c860d1ade17540158a99081a590c4618849089204bc79b4af19e3218046cb803f0c02349c5a2860d0c021e6c2ea8af11ae604c42468b690a06367a578cb1908e62bc25a2cb9d0f563c6401f803b0036183430086a90f3617546368e0518de37146f89409091a04cc5b48503168a382a6dec04929892fd63c58bf495e3183454c8af10c0210b400a84c11ed6102a60acd9b1a1642646af4b9d9e322e72598c4452acd2ca626a840a96332a6478c80150c1a18042ea8eb31ed6168caa8842c953300ec0ed803f1e322c645988b2915322e7600d87450f121ef254cc5ad1032052c54c8b6d9b7a04a409681251b852ca6598803f16da2ca45ce8411182a3cd468f4b9d807e183468e4b2988e22ca478c803b0c1a1e6c2ea8d8b19de35b472d8d88973300ec74d8c6296db2e642388b2916d92e665948b3116323c640ed860d08e22bc45ce8b991b112e760ed803b002a1ab45ce82c900f24cf25cccb3709c62e642468d6c9d272f6c81986c696532cc458c803f03b600ac00a85f90c1a180435687450baa3a4c5948f64973b17e4300934d040a2e748194b298afa1e6c5948083011e34147a28d58965310fc20a9643117e3f0c36d8b291a4a04c4a634b2988a62ca4041808f1a56346c84c8cfc9ecb3a4c21f8b31163215f401f803b005618343cd8cf319c633ac281848d082a4fb27a2c2c9052a0b3c9a6881d12b62cda749cf19007633c45988f1903b6023437886db1a723674041808f1b36342c92c8d5e96632c642be8f19007e00ec30686010d5a1e6c2ea8e9316623ddc6cb8d731a4e367c2298b2896633a4c01d80150c022cc2749cb19007e00ec00d860d0c021aa43cd85d51eca3de47498c6d18de3d12749c57d089a4ff47498f2b026212349ba91529ef33d9458c8f190c02168c7ae4f65963215f478c803f00761834300879b0baa3d947bb4f35802a1aa479a93c69eef38146e28df11c16140c222848d27d6454a7b2c4711ec92ca6281844d02622e1a58cc60116322ca45eb4f659eba3a4c7958f651cb704c4246850316d12f5e23a8d8c96532c6478c803f0076005430686010d5a2ca4598ccf5011a020c69e92e31a1d2ca623293a1276a365c67a8d731a4e367c02e85030afe114c5c34b19807e076c01d802b0c1a1aa4356879b0d3a2ca43928bd716322cc45ce9397276a396c675808d0106023c3788d331a0a356492c8d789cb710fc72d8ce319e61234281857f27d9) (ReplayFast.packedGroup 6 0x192438d8a4320ca3cce1a083c6997710dc9c68cba9d7b19043be8ebd068a19344e24e478c821ddc7238759125a25dc3be8ebd0ee632e4321864d100a273c35689d49c8f190c6f8c3ab02921ddc6f88e469d7b0d243be4e478c820f641ee8f8114f61bcc7f286ad195232ac7f14df190121dda6ecc75b197f1e1c86c4ab99572378412b8dd8900320044fc471b87b20f6c785861f1e0114b63a0861687a310b44e34149854e0524296893507b60f7c31b8777086e32ec38d86b123aa1abc136826f07a232fc32190090c9240ac53d4cbf84820f6479f8d511e6637c422681350d7a503c45243d1886e0a9c0a4852d126a1c6c358826f04da0904357877719760f7c8ea83db0c6e0f641e8802114f232fc79f8d511e6637c4017844d026a1ea44528f39108e20d48b282fd1c8d32fe804865120562a0238dc4370eee0524296871b0d66552c65d83dd281205bc75e4cbb87b232ec36c8cbe9d7b05243bb852d0e36552c75e8027003624b47ffd07103c53af621b8777029214b438d86b30f1a0f6c1ef8637086a0f6401290531fca3d1475e8a89146a201c3248a771e7e0d941af86bd1342288408f8a0b074a471a75ec7f11d7a28c41618235140d3d1654087f115093af61ec87f10d76274c3268f3e8e370f6c1ef863707b2319435687411f023acc162909f0e36402479f82891c8d1c6e50387fd141114b60a483d90e3614b46b94eb3886e1acc1608f808e3710dc9c683df07b20f6c49689770efa0c241a487730c76436465c86c70f0e1c6a65cc3df07b20f74626861723fd1df621b906f0efa1d043574977860a1c543be452d886e14b430e86c9228a1b1c916864d0c92274c51882bf20e627bc1ac8a428a5b25dc0a482a7126a10dc9c6877707be0f641ed8eb320f218ec66c8309062a2f6c65c8a7b02de50fc7c094d90a5a43941e44eb3886e4e343639035264605bc7da4cb98eee1ff432f89cf02de275254eca510cbe271a4bbc77707b21bc46b6416f886e0f7c892901682931ddc21b83d910ce052465c938d0dbe32fa0a4c3d910ce006c0a4816f24fa37b20b7c3d902921ddc0b7826f19d505be1538935086e1acc1ee86b120ea1e1c2e483d900361b7c0b78c710cca2a74032824b1bb105be1ec8d768293052421b85c907b2351a0a4c867029242f4131816f12ed2a7621b83dd0d62414c3c3907492ef1ddc1ef802107b6209484c8e9900f23ffc7c990530d5a56420b7c3d90eee219c0a482a7126a0f7c21b90bd224a2a743858263005e016c2e494410e7e43643c687871d66017c42388a9211e425c4bb86ad208a20947a2909f02de170c51e4a9d953a3c9c2c88ebca17b052402d82a710ce24d421b87770d6642f4010877b21ab1c1429550c7886e10d41a2911f079142f62958f81213f0084160807892a3337c53987fd14e9052643384370b921ddc4a881490d5d417e4cf87fd1335382e21a8025030e047a0a4c5d504c600bc1ec801b004a35b422181a7289634740a483d91ade04d43d1858b25de382a66fc803100e2a1a4a8c263005e0f6443382a7126a0f7c21b91250e16337c02f8847115220d43cd85c9086a009482f834f245a23441c08951073e4dc409b82e7258a3a2a82fc263005e0f643858cdf00be211c454905ea12f1ddc1ab87f9101228d4a278a30a11f1e6c3bb83830ff22024510944f1439417e66f879b04c61ddc21a83d9004a4dc408f81370316055c0ac93211a3a0b9c1c1951f20b7285c3fd8a20a0a727cc3f889ee8b1f163c51e4fe59fca1fe44048a88a0971fc450550498ff220145455045886a009408f4fe5948e1fc45214f819f0229143fe8a429f0320244028a869e8320245394eb3886a0094090811c9cbb39743fe8805133606545214e5d933e2a1c0ca88091489382e6b88d471ade140c017844d29ca14da66fc435004a04849b849778eee10d44f9898513c21fc4a3d905b068a27ba3bbc3d91af2382c6d78eb31f023d044bb8eb315761ddc2388d928eef0a9c0378777086e337c35886010baa1acc7c0844907be103462a8d57224a098c72e477792ee1ddc67d4fe3aa961e1ca0447779d661ddc7a0cfe31ad11dde12882a700de11241ed87771c16337c21b83df18aa36bc35886b30baa449472ed5d91b39382e1ed8fe51f0239747058f358eee013272ece0b1f023f941ed804d10ce09226f3c3411bcd337e7f28e5d07be3cd41ed8f93057e40246d5886719bd3976010807907b23d046bc840d1e6a3e047f28cdf04823acc1ef83db08920b44320863708e644c42768e5d2bb219443218a809cbb397403f8ed6a01319041ef83d9208a274432a865f14f240245404f4188e2337a79acfe519be3acc21b83df07b641248258f351e821b2483c863b06120c548d84f4187be0f6c147847108e618ec27690349e6b412c7c08fe507b23d0482982951e69414e1ec8f41004201e479acf3505a1412e7c08fe519be0f64010864120a601e4825505399be3f943208f8107b20a54825c471081a412a824cf811fca337c21b83d90c3a451436482bf08e21034824864120970b446bc50499f023f941ec904505a23d02822c3df07b21924326864313a640244e7503f8c9219344e95035886e1b2454082bf205b197c4e850098e8231927f2ceb31ad23e047f1c08b1a853e064bb8cfa9e6b0f6c3bb4ef783fa18fa66fc9771d66)))) (q (q (ReplayFast.packedGroup 6 0x1d541b4944106ee48b41b3437793e60ddc51043698eee3f5c4028951004a10d40ca811886cf0d9c4c2836913bd0d9e1bd8367131920160c789508f33074c11447558eee1d543cc47c3886e10d418c83970f851fb643f95d68f331fc43f68a868eab1f143bb875511ce138c4908799206a287c07d83db09ae13b42788a6b14a625f41f1832914fa40dc4028a828f33138c16d8798a06b1fb43bb49218fda2982473c7ed0fee29d2402c3f715d11e663ac8437086a006c01284f10e8643643cc8397238e24823aac2b90eee1fb452242b98eee0ae43e2904885730eac3bb8f81206a2a2c3bb83df07ba0f6c88f90710e8240dc4ea900d1506201419682b903e628cc3aa864d09ae13c416a838714d625f406a88e6a23f40d407d877714fa20142768a5307c6138c530510194aa29fc1f18a62a1eb0f8c53750eb8e9e12c2056ca17015a2962816d04f2059391e00d802509e2391a792c803147920164028f249243031c57747fb8ff624823ffc435004a04743ff8118a1cf2034539505b87be0f64a5b504f901a1fe453b4fff804e006c7ff81eaa08b0af45a4480b901a3d023fdc7fb14ee1fd453947fb90161fec5445035900a1dda816c7f7148d3f5e7c087769f0b0f7c1ec81b90376287c53e8f7b8e9a18622b5c0dd0ad605ca785c3df07b23c2a792c80d14e93c2e3a086189e030f7c1ec86110c3219cc6264e7f82f2413a724c195004a10d41584e4789c6031a6f8c8670a552fbe013801b0e8a2fba3f7d0990a5503ee3f788670eee03ec37583d91ad9336621b8cbf873243aa07dc0fb19470f646ba4af9858201942954a498d3e27aa482c01b00c5200603c852a8fff15ac81847f388e613b423845ed87961ddc00d8063216a41fc3df85ec8fdf0f646b9877701f60f643728d748cdb10dc1ef83db1d7a1b2433683c88e7733647c2466d861218ea2f6c5ed0cda29dc3f58a748cdb1fcc3ff8a8a8bdb2a1c54487ef14e517ae0108af885ef0d1421b84350fae44041e342b1831e046210cca7f0fe229ea0a4ca1d0fe2288207dc149057603ea109c21905ee084a140d5eb037206ec50c4243948a1ddc1ed8f81206e200c5208a3d07ee135c51d414982920f646ac416f804e006c30081e881f7052434e877707b23f5c158824301f61d6439f85eb02de138c26884e708da40d486c85ed0f0e416c140880d13990a06336828082df17ac400816f139219dc3368a4914ba20341fb8a5909ae295a2f5c73f0eb20b6c86c87870bd61fe44eb45eba016425a0b7c7590e7e0f640b786770cda17ac86c878718e20f6488f83af26ca3c0c36f8f0a8bd70ebc654428186ae20045128a2f07ee28a20b7c3d9003600944e0880d139a13c44b180cb01560ebc73f40fb84860ac41408fd702de1a743bb843707be0f6c6518cbf1f2a0e9c358867b0cf24c84b2088090aa629ec5408a1d101a171439d8a730bd63e6c2b48905136e29a480084e101f6297a65fce471fca1dda651ce470eee3f941588fd705021a741ec83dd0eb60e9c3c39321197e41d2121c2b11c8e3f5c0a48777086e0f641ee89c51be2425c4f08fe50eb61e1c358860120ea328c1218ca881d30cdc0744df19c8e27147eb877707b20f6c6f88fe5148e19dc33687f7146e31c45208a3d0d76135c79283f7147537c672382b1138a590450786ad147e1cec1408fd702de1a741ef83d907b61d6c7ca83a70f0e290499085c50bd6235c49e933314861cfc86c8cbf9fea40d2158ce471fae1ddc1588e331f0120061ec83db075e3c02158ce470eee20044e242819c8e1ddc14089c50562200640289d485631ddc0a48e47050227144008759137e0f6439f87f90562275c6548cbe9003271440489d28bdb1d6421b83df0f1a4494aed42819c8e3f5c0a4877707b217b485e8e33100237c41404e33886e19cc35742819c920a241408e328bdb05242f68f7b258223427bdc5ed0eee05247eb8e471ef6006c82280652b6605243bb83d921ce447c1d78edf101a0f6400d80631fce062c8168e7ea1cf0f6450789f918da0acc76f82e7027a39fa847c2bd13f13dee1ec82731572425c84789e113de56cc3fa89f3245a3dec4ef45ed9fae391c0b781490eee006c2f6827100c917b68738601036e1a7421b86b12c8243d48a085ed0cde11c28a0c3d9075e35622f6ca0f13f228fc2f68a40a23f0ebc1d88eaea1eb37c499e50e78c0210dc35750bd886e1b2433486aea11f10dc3594e479c8e0d040a4908f078d425e21b86730d61423e1cd8397208940b61738a169fc7006c032933c9c8f40b44eb8fe302920f640108e4707320e6c96289bf00fa1afc72450358e4a32d2816cfe30292421a7f1cfe302921ddc183834513a60f2c3f8880713ae27342d393209fc705243bb89d50ffa1fb44e987d713ad3f5e0b783d91ae537c6010807899770aac51b477d874e48623b9c3091fad1c6e1ef83db148241e44e2416f8e3619040a48777086e0f7c1ec83db19761bcc36c8ca91e1605bc3be8309068a1dcc31d90d90d8e29043c38805150505be1ec81490eee1bcc654864119761c6c1ef83db1fc63e047f2816f202e41e466c8df1147d405e540865114f13f8e320814907b21ddc37986d91e163af438d83df07b6391c18483410c763ce68168a809d7b10dc1ef83db1cd9391e0a483c68e371ddc7238ebd207e18740a484370de6) (q (ReplayFast.packedGroup 6 0xf6c33885c90cca11c45298a83126a11a46bd8d6d1b1e0fdc39a8a6b0ef601dc073914a837705f4543874107be0f6400d802507b6185c3388665288211c45298a83143e11a46bd8d4b07ee0b9c5358d2109be1344065417d93aa0a9c19a821d03761fa40be8a0903e20b34164865f077e4a8c50f905517e105f60dd89d5066a1d8415383df07b6197c0be82c110463e5454181f320aa275432f87e9066a1daa0bec9d50cbe06ec3f4821d066a0a9c21b83df13e21acc181817d0b321ca4706417d83760b3c4ea84370d6627c418192db0036019432f87e9043a0cd43b082a7189a1d341b2882102fa29843978e0c82fb1394104897d02fa267a1b2c65f0fd20cd41ef83dd07b63e548068a83146607ccb0783651106267c4a39439277629820ddc21d13aa0cd43b082a707be0f741ed877705721d545228a8b073a06ec1608f9512a23acc4f88a830cbe07cc181960f1106251c1c78c4d0e9a471c806899f06ca28ca1c7c43707be16643948768860706dc7c241bb94121d5454581bb0f2628cc1c782d5057229141ce87e513aa07c43bb83350ea21d844a893b90ad2197c4dc8a6b01b21fb4181421d93aa0a9c53e821d141207c45d8421d93aa29f432c8761054e0f7c1ed821d0fd251a44a189271ba607bc0f98a830c7e3e5435b88230df60b0435089f09ba729f44ea87610cb208743f49469128621fc19a82a7042d087653e89d507be009c00d83db05721d545228a8b05823e5433d89f103ce0872471c03311c530f621c9094900b04cc4024803987a200a3e1c39d0f85371e2be902c9b771d047804ad98dee2b625f2c44b17c90ab632f82ac86270f541894b8d889659321b9c37317192fe63fc8bf882bb169c0ae40e98cae03a266fc0312c85330e0c494d49953111cb2f4bdd8072541a0e5c81d03952f0614b8e9696fb1cfc5e04a5d873a55ea4c7c06f195102a63cd80a8904f246441349218b6a553a0ccc1030331244628193f8920b1044a9348e7806a330a471c26328952376222935a8f5311343d4480588964d82401c04325a120062da912c8e1311347e345e9889617a2003c175000d19b6225910e8c4f3d5c7a644bb87aa548a11bc257247d01d63848074837702a415381bb08e2275421b8a090d9207c411b866b0cce2a1c5d88a7c846f02a415c8a450376517c33641bb8152275415c8a450d6e10dc1ec83db03761a7435986af058228243649037150e0cd432f823708d2294c333842c846f0a9c37e892510fa575a0ddc6271b1e06ec05484bb141203ec1648627046e008484c87358a56057c6774237848202a44ea81f1054e0ae4522875515160e7407d89051fa206548e3922d0792287c5198345046e2a1c6c78d4b0e624d2c83e4627815212ec5048021213206ec15c8a4501f61ddc37584692406189c4828195280a34fa313cdbb1b8e01b46e9818f137112ee010909901520ae452280fb0eee006c160806509761bac2348543a40633da25dc01b00ca02a44f880fb0a86103490182531bfd06ee05482b9148a1ddc21b801b14ea337c25d82c3058227c4359806508e611ac0dd87410a8619c44ad454387b20f6c5298ffd054106ee4f889d5004e006c53e81e70d4206ec77844bb854e1ddc0548a7519be10dc36484eb07b640dc3578a0908e612ea275c3df07b6589a25dc0a908d60f6c81b8a7d057229141a280fb00de1d54545839d0eb627540f88655097619ac3178a5306420f8c0688a6109d625f40c1901e897703ec013801b125a3db40f495be86f701cc14d4369815629720c9c1bf14fd02a605487fd0eed02a63bb836903261d541bd839d01520f24916833914620d8c50e449380420d0c5ee437b8ffa2a221b4c36909c6064c1a2875901521d5407d90c707920c3c1ce90d90e820dde276910085030a044e789c1038226f21b4c193068a02a43aa877720c2239a1b3c0651001090e0f881f31409064e15c87771e4a3f5c15c8193141e2f9c15c84d71476138c51c80fb07c628fc8388243138a13c41938ae912d9064e0c98fd684130f641ee80c30a8643aa0c9c2b901f61ddc1ed892d0c82200c51e84e309ae13c42768a39147625b451b83e308ee035451f9071206e090c4e28a4109760ccc0f988e3122221fc31386e1042d062e1f18a3881530ae43bb82091e4a0ae4104836909ae28ec05485b30042062c03b819309c61ddc21b801b004a0d9c0a180cb125a51042de933d0b920dda1b3c4e31472064c4b684770e6a05d43bb8aef141e02ac3d183668153082415c836909c628e439a84d7147605d44c7852f09e2263c51c847712da02a41b3c8dd0925082672483690eaa0824187839d072e1f0c51a874306c62882104c20906d20d141e342098eee006c1048905028e49f41bb42098eee1d5447380fb054e01bc1db8369068a1d644028b7d0fca1c3c4ad815d1f1240841b38921068a1ddc21a8027003600841ed82c104f2082481b837b03d1248621b802700420f6c35986af058240dc104415d886a0574a36480586d210dc1ed880505821b2481b86af06d20f6c21b880505821b2481b8027058a0d1421a801b04f207a43a182f315322482402c369068a0d9e402836692430ddc3bb48e7900629da402c4370d660da43bb84351ffe1d0c1bdc2f315320dde3d187a11b310d9e1b48755086a0094a208377245a0d9c0c4811e86cf) (ReplayFast.packedGroup 6 0xafc0dd842d0556294c35189e28377006c05d82bf00ca0b0c1ec82230ce60da4b178823105637c41d385a5052a1f9a0bec9310d3a02ec1ef83d90036008403c81bb044618643a683691be20194162817d141227e41b789f486d30f0c8dc41bb804201e41ec83cf1fa2075cafa8b3482fb008403c869d017610dc1ef83d903ae0b141e786192c5e3c2c41191b9105619a433a88670e9a16c42d286c923564c640be8a451cfe26e20bec39508d21e9c1b4806d1ca103de35b932c81770a9c00d817d015206ec320852d0ad20efc1e1877510ce03dc410875b0176042c7e8927d00ca0b04916849310fa25ac1b18969254a0bba43ec645208e29cc3f6c46b0f03060c69b464586660c040f88a01140e060c63a449387be0f6439487330e56186453d410b854e24d401090d4817706ec0be80a90eea14b42b480f710421d6c1538867126a0f0c00d84930a56018c0dd817d015215a41e187750a5a03dc41083bf086a02ec916810a81770a9c43389350eb6124c05483c3017a02ec881852a8217042c06e9512872b28941b18a1086d326ac1b189a881ef0a9c1ec8867126a02a43ba83c30c820f7c00d83db102e169407b84ef09b21394ad785b50cfe189c249863f10fa14ac0f78fd124fa191439480a90fd257343f68a6914be0e544db40f78152205c433877507860efc32082a71212189c05487750c820f7c1ed80f7151257340f781f30c7e2a1207bc333015216c43ba864101ee0da2313c4370036008484c8af90d950da61ef83db06d218fc7c981ef140e085ca1b909086d302a43f48a810c4e1aec49291090df503de3c0833301521dd432087e907be0f6c3958b4b1c1a573449d8945036e07bc17f830103e6420c41c87c901ee1adc05288010c7e0bbc27083691435242605483c30fd20a9c1ef801b07b625ec4bf8b4b1276250c84189272122259c160806512ca14ac35182950df63e4c35d897891af259c7c9897891030b04500487d81ba2eb23f6d04715111db635e8a848ed306dc34e86188e6b1db4393462586de0d7450640d581aa407a2b4c569037605f405483db07be0b344118f950cfe20ac296864107b60f7c7ca82a709de138491686251486290451c81f32c59189619686271162189417f83872b9a28c2313c93f10fa2d2c10b81f31501189619680a90fd20ed40c0835d12d515a60be80a90eea06ea296c17d015206ec2b4852d0c4e1894415462782fa02a40dd85690a5a0b343ba89c50c8202a43f483df07b6274c411872b06623e543b2867f128a135441c84ef1396258c06a818101f118963ba80a88a5b02a432087e90036189440f881713a6275c39586590c4e019429682c112c626fc19b909112a61d9232cc9310151189e05486410c4a205c4eb83c307be00841ed852b00f20a5484f8f93137a274435186bb1b59189605483c308e627342358627213e18947e8852a8c4f26f43518d8e8c4b02a423583b907860efc3f4801b213e0b0429589bf00c618944e0836313864434916877f0726275a312c46b17f62ebc4e789630d3e060c765456982fa02a40dd8437003649f42e486b30ad211cc31289c5213e0f0c295462581520eac1b7882b288227022b4c17d037610dc35986af0b92006c93e86410c4a15a44e2462581521fa4153909f077e0f0c40f881705824a8c29589d313ae26fc4e084650e560cac862456981520eac1b7835d1382270ca208543a45a208a296c0a90fd2006c7e8806300ca2ebc16089c1137e4a444a9909087a31a7c7b9438f93820dbc4e241bb837605f40548365926208161ec83db05560f420ddc17d01521fa4153843707be0f641ed8205036e0d9434e81bb0d5e185c0ee872912620aac2168a51066a519c4a1887f124e1bec35b86370aa2293a1b2c205036e05f40dd80a912620f640db83cf07b60aac2168a4d0d3e369a107c9310859081621b80270036081410781e703c61acc82d420f82fa02a4498820502fa0a9c1ef83d900420f6c1078079052a427c155842d1f2628dc5279009065a07cc108887b11ae0dbc50881df149a1ccc34f8f8a841f09b47e8817d01520f641b2843507be0f64013801b0b62083c2a68fed03d22a64a1c8aef10550d961b287a7071e37bc79380831c890e3e1ec83db0556480c678436587b20f6c6ba8f4b0a85083e21a90c8840b35440ddc655086e0f640dd8205079e402435942058c9a29e20eec3df07b214b20ddc17d015210dc21a83df004a0f6c31d863706360c5410291390d96437c8ae8173245d05f64ea81bb14fa0774107817d0caa35420bec1dd037629f40be8a8706ca2752107c1dd037629f40be8a8713aa083c1b2c1bf2882287a107c86703ba05f4543820f09da29d42358d4a841f07741ec83db14a63524238900e83bb06ec0be8a8713aa009c00d81b703d2079caa2833f0e860bcc0ee80a5054e1dd415c8a4505821f0c1e48a0902ea04140f8820f12f907760be8a87004e06ec00d81e9067e1d0c0f382f31fa206dc53e89d507be0f6c49687f30caa077452282cd06ca585c54141dd903e0f0c84f8a7503ba11ac729436583e60294153832d042221e4440890b107218944848dc912fa0414141852a86070f6401083db04fa1af403c8f3f0c4e480c70841bb82fa2a1c21b83df07b21d040dd8c65043b1acc30841bb83763f440be8a870eb20a9c21b83d90042))) (q (ReplayFast.packedGroup 6 0x37aa0eec67303b90bc617883a3004a10d49eb42f18eb602ec21b83df07b615ac05487e9133e205c40a847305e21adc36487cd03fa18ec320866f0cd242f44ec8b350566281c501869f269e4e4c37c4b3581521fa41ef83d907ba263c37f8f150e4e249434f8729127e1d8c53d49d988d211ac52542f18ad602a44cf8817189a1f9c8d5870f05e22d7c2358a0085e32be42398b3513ee2eb41a082b513b20d8c17889f4989b2be405d856b0152267c40b881508e61d6c01080790f9e2d7c5008a07140a11ac3248c4d1e2e395c04280811d9a3a6c7004c4d804201e405d843707be0f7462b8c7f1c6e394c39386d7189a395262bc341004201e405d8bad0dae020462b8e9b0789315e21b83df07ba315c6fe94b11bd131362fe86ae975b02ec6ae4b5f95f22d2e2398b35804201e405d801b05662ccc53886bd1e2e3904041808700da37ac75b89b10312018a599c2b308d63c5c1448e3695f30f7c1ed8ef6933f29844cf856b015202ec4988d311aba008403c8ad9810e340a54dc1fd153319bc31d4a618566423a4cfc56b015216fc05d802100f215ac0549057133e10dc1ed882b09d61b246ad80a9105613ac10f9057017610dc53081dd0d5e29ac30f86e71e4129aea9b8f1c94c30f6400d8677267a4e940328fe7081e5034524ca1106de28da4cfc0a9086e0f6c7868e37133e20ac27586c91e2e0a24502861f1e2619cc7198a030d3e3c524cfc5bf015115ae0108079017628244cf820f0ad6292482b820f14120acc21b85bf105613ac3648a830d7a3c5a524c46b0b7e29d22b5ca45056602ec73f89b91a6206040c2897d0ad629d24cfca090566008403c80bb0682292440b847314ea11ac71b806d13720f1405d8435003606244cf80630a9a379409a8f0e94930d0450482b3017610dc3bb83cd14922a1c27590710d922a0c35787e515b21af48728f1694931ddc3b08951032a1ffa18dc30b063528ce195904127b1254e7b289dc81cf0f741ed80e709951cde21a8025023e552408e431b863608c2395c7370e562872484c18d01820d1a43ec01b19ae018a3f0c7e10302060c51e47e192da06144ba475596660a7a2b4c0791d324862249cf030bce3c52181c0731ab10ae653e8a3f06de2862107c2b9015229120bec0a90eaa2a2a05dc0bb07be0f6c0be864120f2083c24986410a5a0c0c3248a5105be2a1a296c3db0a59124e10783db07be02ec0be864120f20774249852d881a11c4a7a44938c820c0c3218a4d05be29f2181ca83149e0b7e0dd80a8843b19041ec83db125a06ec49882ab149e190c52641dd886e0f7c1ec81dd0e82075c10e421f88d629c2107c0fb07b60f7c05d817d0c8241e421b83d9037611c41558a4f0c92190c5288a4d041e1d0415f821c841f293c21b83d90d9214b44fd41bb87b20f6c107417d81760a9c0be81bb0446087c16f8395058a0afc1818493086e0f6434f8a4514121f84364852d1505124e07d87e9086e1abc53e8a3f140621f435b86c909d619bc2498a7b0ad2293243ec3df07b20f6c31f8a790a5b1af46bb4303817605f416f8395057e0b140dd821f04460a9c181843714fa291450485e70fc21b2454186bd1aa90c0e0be82df072a06ec05d82c50d3e02a451f8775104648b443e42df817606ec111843702fa1abc01082df06060b14161807910ce14ac1e180a916be27c2181c52d037610dc0be86af121211c433c83030eea0ae2484c2df017606ec21b817d0d5e19dc7c08777105624c42df8d3f19ee02346c7452d85be02ec0dd821f07be00841ed84eb0c7e19bc7c0909908e21ddc8dc852a85bf02ec0dd821f086e05f435782a707b2006c03282c5057e14b416f8d748a5b10dc3578a7d148a28243f086c90a5a2a0a3f0c2b90fd20f7c1ed84eb0c7e19bc54386b714a61cb42b4c3310a8711a4af842df886e05f4357801b00ca02ec15f82c500c606ec05482df0d921b2c275866f245a20ac238830306de0d745068a25145a08241f18a26860715a451b42df8176006c03282c5057e10dc0be86af05be06ec10f83df07b618fc1818a410a5b1af46d6430387b60f7c05d81bb043e18fc00d8065058a0afc21b817d0d5e0b7c05487e9004201e4153838906ba1dd4411922d145a28c451786bd121e323c0438e6285bf02a44fc836f06ba27d44fb900b0a8506ee21b817d0d5e369c21b83db07be02ec83c852d057e1b240108079058a05f40dd87e90d5e0f643f08a7d14f228fc50186bd1e7e398403689b312120c0c70882df08e1242600d8063021e21f61ae8a2c8fc30f6c1ef80bb20f20a9c1ec869f1506282448786bd08ca3cfc1818fd12b7d14b60be84370d5e369c1cac395149227c21cac6a30d4229f20ddc3db07be41e421b86af057202a45228a7d15060b1416189f114121b2435086bd1f0505f605d843707be0f641ed817d0fd20ae40548755148a2a2c16282c3073a1acc0dd90790c221b2438787e0837710dc1ec82230cd258bc54d417d8eee02ec1ef83d9003600840be89310a5a088c33986690cea0da40dd80791be249f403286190e520e542b4c4691b1d06ee05d8437057e1acc0dd452d886e14b43598da68a5b24c405d83d9003600840eb82c5057e0f3c0ee882b00f249f42df8b34872b294452782a7058a0afc51b89fb06621af43b293930df505f63bb869d01760f641ed893102fa) (q (ReplayFast.packedGroup 6 0xb7e0e982df0e821664054474183a60aec4ea46a385760acc4df469f8576260a16fc0bb1ac60b7c0b7865d0d3d0b7e0e9816f13a62a1c33082df15391a7e0e98a9d0cbe0b7c4ea438f871e275233ad03f1e7119660e980bb03762cdc6b14625904648b43128e828b8b1ddc107907f12a10bde1cb910c85630f7c1ec865882df0f7c1ec82b10e8217140b782f70cb3185c7ef861085ef02ec15887410eb20f7c1ee83d90b8a0bda2f7c9d91ab917160e980bb03ba1f5c0be87750b330aec1b2416f85621d043ac80bb07be0f641ee898f0e4e1664a6c8611036e05ba2ccc0bb05621d043ac83df07ba0f6417bc98f0e4e1dd417b820e82df1fcc05d83d9004e006c010802507b605bc21682ab14a6284499e837906c601dc4c8810f144905be0e980bb02de3512158c1d3017610dc013801b0d5e07a415883958b3209ec1ca82811dc916660e98027003607a421b86af01763b72261c69f13a90ac60e98027003607a421b86af017607743eb817d103e11cc13a82b085e3363c15cc0891a210ac60e98027003607a421b86af00ca0e541408ef1011e37720f6c4370036008401283db17b6130c36341dd85760af44e241d381760bc40fc81ed03a6166433a82b9073207740eb869f004228641bc83630cb228b408780be83bb0bc415c8399068219d42cc81d30bde07b405480bb072a07742e28821086a00941e28195056117161ca839901520f7c1ee83db1f2a205c3d383c50d4627a44f689ef12a611ac324900d0c0a1d2c9848f5c857316640e981ed0b8a1a8c15c45c58cea074c0f681d70b891cce01087548ceb074c34e80bb00363b7417881ed10ca02ec2cc81d30d3a17bc1ec827b267a01cc55c82b88b33074c17881f901760cec3cc85988cb3009c00d8021004a1a7c558464387be0f647bd4599886e0f7c1ca81d90e9a16620e9c0bb03da10dc0e986af03ba190c33a82f10152208c1d386b30efa0f7490c87cd0cb119d616d82dd0c49196683a912683a7074c32181ed01520d2419d8823245a189215cc9e106de27720e9c5ef03a60bc40fc80bb04ea0ae2312c6251f210ae600d80650571190e0e9886505e10ae61ec87331bd1074e21b81d303ae1acc00d80650bde02ec6f480731945074e0f680a90cea1df432184370d5e06dc2f782f103f202ec3b7876303a60ae4275834920ca196414d42b981520f7c1ed88231f2a0dec15c477d8eb21d6c411476f87b20a7c0398f431e5a1b8c1e84763804e006c03281eb1bd20cec32c4675886e1abc2f782f103f202ec1ec83410cea52f4399c073197a196233ac341086e1abc2f782f103f202ec9c690730cb333341ec802100ee01cc84d8f09283a3cb2321c5ef086e1abc17880bb0042190c1cc887d0cb201dc6f44659873221f466689088c8707b405486430eea00842f784370d5e333417886430eb20d1c03b81f901760a6c75e829e8c8717bc21b86af199a07b405482f103f202ec01088230eb60e9c1a380be8bdf19640f642b985721ccc05487e90bde29045218a0f1f164f0470d45ef952217bc1b78a1c8bdf1ccc05487e90eca0dbc4a18a1b12063e2a2e2c39503a61a7c15c44939a7e36646d08d7519aa34a21bdd0170c86192453d41ed85e210dc0f6938d09260af452283990ec61dbc1bd847309aa205c3be8de70e3e43947f5437b8ede0f6c1ef82f10ec63e545418493057a29141cc82b513e207e405d843707b220545438649085a219433a81b703a61abc53e8a1f26661714396894312060dec2f7481587b20f6c33b842c8edf0f6c1ef82f10ec63e5424982bd148a0ad44f880bb08e2294c3eb83d907b60aac59188648ec70bc424982bd148a0e6421b81ed03f202ec1ef83d907b61b1c31d899f0cd211c452986af08d235b40fc837a892707b417881f9017610dc50184930d8e267c3b14493940602ec249876394a611a46ae449387b60f7c1788f951506280c05d83d9131e10dc0f6938d0d6e1d8c32086750cee1abc53e8a870e5a1dbc3f488cd148a205c53a846b1e2a124caf883951dc20cac40a48cd866258fc49d890b267e0bfc647818102f225f41a389b88edf0e9c3bb895109aa1df23b1c3db07be0bc47ca8a83074e280c05d83d9131e10dc0f6938d03f21d8c1078de70682468c14d476387b2263c35b83df07ba1fa43e687270e521dbc54386490ec63c1c789894308d6249c53a86fb0b7e1a744664a0381760f644c7843703da4e3417881f908e611c44cf906509aa24c43be499f87be0f6c54c477d83f20084012820f1bce0d040cb818f20210f4603996631e1107b605d82f107be0f6c7c98a8303da1aec3be8a8a83db0bc40fc80bb07a20af40f68a44902b074c50f43d18176359a178c0bb086e0bc43658af902fa1fa440a81dd07a228245418a7d15160acc35f8643121e3c7c234867714a50f4621b881503ba1abc17886cb15f202ec1e88a61133e2a145058b5f14fd267e05d843705e21b2c57c881503ba1abc1e88a61133e05f435f8f210d3e280c4988f16940711a4a9b86771499267e5028a030d76267a1e8c4370d5e05f4365802100f202ec40f847316662d2c5008a0514061aec23583d0966710dc3658a771666282a40ac2f102fa20544114b5f8d7a267e34f8f20902b0bc441080bb102a0e5c4cf4b3580da39024cfc3410e6d20561a085bf078915ae7208eb700fe) (ReplayFast.packedGroup 6 0xa6c03b92e3031a039c27e42a38eee08ac1a080a9103a11cc40d8813090a10dc21a801b0d8e0d9c0ba83bb06de0a8c99e806300ca21f4aa496410aee0e541148275063a0c445f44395890a19041ee83db036e075c27c84cb01a20e5450e855f12f50e5672d893b12160e5450c8a1b28d627d21cac32b0abe259c4bf89790d7e4e7a1b7c02100ee4b8c0c680e726490d9e0548777102610dc363822b06de0d9a1c7cbe904e90dbe010856886cf02a43bb822b06822074239801b0a56019466882ff872e1cda179ca6f14e6285c3968a32845702a440e8473003600841e182c505e503060548777103a11cc40d88130036008406083c3077208ac66882f385860d9a115c3db07be07b431b89d7139a19d44e886bb08d63dba060c0a90eee207440d881301820f041dd836507b60f7c0f6863708e61ddc179837b04560bfc789959d1ed90bfea988a6a845702a434e822b19922fa2115c31d1966332c115808f1fbe31ba179c0a907be0f643a2861105622a845f482f318b231ec630808319610bce010921900f103061ed83df0152204c0f68637103a11cc40d83d907ba0bcc33a837b06821d1430882b10c2e1eac0609409061e0f12179c0a9103a11cc01086531d320f141a0836485df0cd40f9864f158a085a121c5530aaa039c4e5420f87b20f6c2168cba83bf024469940df80e60bc205dc3d907b64052054c1df0152083c06f80bb048620ac3ba81bb0bdd090e06f80bb03be02a410785bf16924a9412142df95b234c2121c0a9041e16942d885bf01be02ec1ec876f1ab234c46af8d6119aa346a0efc0a91262083a0e9c1df0c8505f651c817f1325056e4b88181147102a605483390176074c0be905702b505f6843817c83a702a419c80df05b6074c05d83df07b60f2c1e283150f8633643a687430c7e19ec32c415b82b6090c010807901763f8a121c0a90042056c03c833901764a8c99e81d30152056c19c80df0176006c0318fe7032a0bbc57782f3048606dc39d872916f6087e5398beb1401056e054833905fe037c16d80bb003655a41cc83c520ae056c99e8063043e01920adc3d9004201dc0ad82de85ff10dc56b86ae85bf01cc1e88cab24ad07fe0ff8f08843f02a419c80bb2ad20e641e290570042552403b933d017602a419c8399078a0654ab480df07be0f6c7f38aef1042087c7ca8658848710dc35780df03a602ec4e789cd098611ac78a40df8152074c05d843703ba0ce415d82b50d4626f49518399078a1abc06f421f886e02a419c92a30d5e02ec1cc83c503a6006c010827700c63f9caa48aef2a4202fa06fc01b21a609da054c0a90576074c054874102de0de434f836303ba02ec21b802113861a8c1cb80de82df0aec4e040dfa45a043c03b80bf17b60a7a054c599036e0e5416f864102de074c05d80a913aa27044e9872b0ffa0cac3b28943128a249c41c80df06f20d8c173898313860e5c66b8963043e05dc08789a2843f0f7c1ec945d1396087c380869d0c321d2c08789c92652268a10fc46908d6271c26a89cc81ef119499e40df83a60e3c054c16f01be2a1c50e80a906de290a054c16f01be0b7c1ca876f14a2199c54080bb086e02a454486c70d76359a054c16f01be2a1c054881708e629cc2358bac81bf1dbc1ca82df0c8205bc05d83df07b60cd43b187770efa1caca33893b1286420c43f80df042e07c40f982ff01ee205c23986451aba3e5410f40f783de0e5416f816f03a602ec21b80f70cce1b1c399824285ff0f7c1ed88230fae199c7ca89fa81bf1dbc3be80df0aa20bfc3cc47d794820dbc50d42ff85be190419a816f072a1dbc3b1877d0e56519c4a1887f042e154406f893b21061ddc0e9881709de03de17f81ef07b6295407b88008f3313bc524455185be19040b783950ede1d8c3be872b28ce250c43f833512de199c2a8897881bf0b7c05d816f072a1dbc3b1877d0e561ddc239882b10421d6c1ce80df16f625d206fc4730c82519c4a1887f066a02ec1ec898f068621f410b81ef0642037c99e477d85be0e543b78763066a190450f8a5317e2199c4a18a8310fe15423b1c6410fd202a450f8a530e62199c54181f3208d17160cb8fac8b330e5416f864102de074c05d859913aa287c543876f14a6199c54181f32c1e21ec4418899128e4a443f48f8112a20f2c0cb8e5d230225f22ccc2df0c8205bc0e980a90e561fa43b180a90fd2166416f864102de074c05d85c513a64a441bc8363071e250c49e89831386249c44c83970e02501c66b846908d6258c4e389cd015613844e445c582de1cac2cc839505be1dbc2e2832701521fa43208a510cce2a040f98211110624ac37d83630d7628c49168a888b8b02a43f486411eed16660e9816f05be19042e285990edf02ec1ec83db081a11c480a46259ab6103c6ae45c58b8a189439583790ec727047bb8a1c8c4b275450f8a870e623dda2e2c1210fd225443ff817c8b3305bc05d85990eee171482f459985be19040b781d30fd216643b1869d0c491d56018925c8c4b074c013801b03c605bc05d827700c61d543124763938e294c528872b1eed1d5605d8c27072a0f644c782df00422fb43338d670eaa0a7c3998077061255223aac2df0c8205bc0e980bb004201e46818289137e282450382432b99166605d8d44872b074c05d8437004e006c35781e90729)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c8b5893b13fe0c04800890683271ddc4f9933317be24f40c9904a829320743bb87f10e5e03ec03780d51bb24ccc5ef8149127a412c4f9819391320e64160873d0b8a25fa0a4cdd90fe20f7c1ee916b03e60d7c7a28a350eba1e3439340d5903a1ddc1ef83d9036e516406a81930e8a18646ec86ad029206e482940d5836e0f7c1ec8a1d037e06e453d89ef0e8a1852060c05d057602a4056881d01f601bc3bb820b16fa05bc06081b728b203543a28193143a06fc53d4193836e516440e8777066a1fc40c9839d26423e6c9a4855303da06fc4d993b314cd07b64d493b31429064e0c9814881ab06dc1ef83d91bb2185c0a481bf04310306054805d04160aec056881d01f601bc5be816f0eee030406a416f87be0f7433a873b0eba06343a2901c81ab02a440e80fb0a5a2df403787771aa22fbc6ec8a8903da06347a286bb1e3e3f4470880a91bb207b466d881d01f6008402682d11f063a642f5909f1f9232e2060c2bb0416197c3978d5117de37640c692cf1e8902b602e82bb015224d406080d50cbe0cd4397816f043e02b470641bb8376293a056c0a900ba0aec1ec8935018203540b780ad031a087c39783df036e5164a5682bb05de29e40df8a1a815b017406a872f01520aec1ec8935018205bc10f8a9f1286249c32f83df015a11ac380869d046a06dcaca80c10152017406a865f057624d40b7821f0e5e02b4235820b066a57c435b83df07b619ec31f81ef208d08d615d865f0e5e3dda056c05d01aa1cbc05482bb07b224d4060816f043e2a7c4a1892710fe24ec84183350cbe082c1ef8a77015a08d412182a314e207cc35d82110ed21bea151c3df07ba0f6c3ae8e091f261c9c4ec8a010efe0e4a121c4370d6e1b1c37f866713b108d61ef83dd07b64bac33d87270efe1e3459d8a2b14020e44a318f92815b017406a872f01520aec2398935018205bc10f8a9f127a22644a1887f066a082c24283df07b61d143a48a6f0cf6285c0df873d05d20ab44ba80ad140226541cc8f930322189c66b421f8fe2201c53b416f8e5e197c105881314ba37643bb87450e922fbc4038a6f142e06fc6a89589043d0356060805d057611cc49a820b090a02a40108a7308d60354409839d14ba4c846ec87450e922fbc39d8a7b143a06fc6a88ee12b1242645038e3100da26dca388c8c81ab0304539846b00ba0aec2398935041602a41ef83dd15121fdc3bb80d50eba0634320816f02ba2234340418d87be0f6c0f6863682df103402e82bb07b211cc49a80c114e62a243fb87770152082c23580d50eba2fa41ef83dd0c82199c53d815d0e4e1ecc3a48bef143a06fc7708ef11dd63ba4026848d1bb64a9473c415d87be0f6c3bf878d072628c450383912c45035654483d9126a02a421b83df0d8e19d454086bb1e2e334c7b78f2f17d219fc33d8f73081a1d1402686191fa23802060c05d057611cc49a80a910361cfc5be87771bb21904060815d0fee11ac54281f302de295426d84f314da25fc0c180d482df10dc363805d0576006c05d8d9106ce1b4c5058d8f058249f44f9825119dd057621b82bb126a1cfc6ec881b16fa0304363875907be0f74393878d0efe29dc5388a2b0d760b540ae867113b236420aeca7116fa082c33e8a6f09b61ce4486847714c9030607d8777090a0f6c81b866b22021fdc87a8a4a80bb02a421b83df003600841ed80c10fd203ec0b7834100ba33640c682a7058a0b0c84c806f00ca1b2c3648f99264241e4337847102ba14aa0c6ccd91e6501763f480a914ba2be40c682430546412c1b387e9031a090c3b080a914ba006c02e80650bda36cc13892c080bb008413e80790ec202a452e83410fd2017482982ff1b6501761548e411bd615ac600806d00ba08d44d581891319090e3b080a914ba0b1416190531802412c11a87f114690636054801b04860b14032818d18020b0c57c8a5d066e281c5058a0520561aec11182b2866f2be452e833706cf1afc3b6418d81f627bc81586770ce6063219bc2b304462df411a8a30856709441258dde85470e6490c424395f202a452e834100360084ab483c7079601e41cd824320561fcc960933d216a3cdc3df424395022a2450389b70d760acc59a418d93d60f8c4f1416f818205bc4eb818d139a0e743f480a9100e274c1a2873f1bb224d415383c6831b02a40b789d7073a03043f493210b4602a40b789d71f36268c9a489cb01b20e7406087e92642154c0c682050c8213bc276896313a60cdc46f418d815205bc4eb839d01821fa4990878701f6271c1f1859b20a2273a0b7c0c10fd203ec05483db0fee27343f889d316fa1fcc26b84ed1396271c23483e31af6273c1fb866513a1030605487771026207440d80c10c8206344eb89cd13a611ac72d894511fa05bc0ba85970457090c2ac89a282df02a43bb881d018206344e6864108d6204c4eb8473086e05bc36389d10d7636420b7c777103a273440d89d31cb6250c493846b1026275c1ef83db02de0a9c37f86b70d7e3e4c4df416f8eee20744e6846b1026275c1ef83db02de3e4c4df86a30d7e3c5a0b7c777103a273440d89d31cb6250c493846b1026121421b801b004a1adc66c86cb0dfe0ad44de8c9319420d0c0b789630196060c0558e6a831b02a43bb881d1036204c21b834104560a8c0fe8af90cde336436583c50042) (q (ReplayFast.packedGroup 6 0x7fa109c3d9131e08ec55a41ed80ba1ddc48c81ed0151084635b86bb03973e4c52041c180ba28f42399044837b039c51440d58aa6039c06a41498ec2201c0a441b98182017405487290e8a1cfc3a481b9039606f43f487b102960294108818514de285c17981b7038209ec4f44211947e283c51981b7038209ec4f041cb80ba290c0c28a72837b01743bb81b9100e0ec451e41b981521cfc0dc81bd00ba1ddc0e588091479072e4038776837b01743bb90e7148506e64988b20832f1194590418388e6325a0a4c05d1e8228f2085c807148503d63ac875b0ff503ae2398aa081ab28ec2aa8a4681a708ac4eb405d80ba03060548435004a4dc205dc73f1bb1017605484350036009406080bb054e035407d806f00ba15140e581491d4e034c8e393c301962afc3c684e128f611c42e180c782d614aa02ec0bb054e035407d806f0eee031c06080a900ba29643a385471bb21efc53b8ea701a60f241a287f114e5035605d80c7015201743f48813103a206c1dc8a7714b229cca1c8a1727b224ec84180d511a228aa06ac78506be2cec44089e88177031c06080a900ba1e6c1ec83cb0fd2204c40e881b08e629dc52c8a7328721d1c05680bd142e02944ba93d90e6224ec4a28a33210620e407981771362043caa48a2b061a0d043c2839106be27343e481bf037a1ae41828be90576359405d95751ab1034e21b843507be0c641cb839b224a51ea063c0c701d606e2063c0d3018203544988197018e0efc38b810a818f02a406080f501a6151c06a81970f5610d4108947b0736031c0138931287203ac00d83c50682078c12e896503062c820cbc0a901ea151c069843501820844a3d839b01d650e43a380ad014a03543f4881b0c361a740cb83c5061a0c145f44197873615f421a83df07ba008415389350e4e1d7418f90b102e601e4161846b032e19d449287008423030406980d512620084087819380ee14aa07ac0d500ba03ac4b88183018e2794069857d018202a42398c9708d6326c6e68be91c1d03ae2be80c10152017499580bd1426064c53182110fd2206c2398a5f08d64f6407a893b210603aa108c435004a51c49e18397023d064e4099062818f034c06080a900ba084c0c983432656324c10887e91026206c05e846b0d46086453140bd817a031a10cc9c9142627f4b0f8a5e8423064c2be80a9018211cc069805d086a51c49e18397073a51ec2a38a6308d603d20c9c0c101a615f4239819304220f2a0c9c0c101a615f423981930423427c295419381520304069821303720f7c1ee8211078a3284186830517d209ec5f787270f1a1eb40a580a50325084e57682c519a2084618c830f03db2fa413b41b98042034c2be80c1015211cc0dc881314ba1fbc1e540d3a54a034a0dcc7ed12fd064e2be80a90fee11cc3bb881b0fee11ac0cb8957124a06e40c98945107207b44e1822b289107b623587f707be0f6c15d865f0dfe1adc35d86bf03da060c46b41ed9d6203cc160896683731e044bd4197927e218c0c9897b030603ca0c9d3d928ca270207ac7c50afa10d407a40d38afa030402e80a9086a41340638a1301a61f1406a87e9103611cc52f846b27b224ec84180eb01eb26bc2bb817b0ab23b1a075c10f144e51242a9855501ce295a069c0c10152017453188130eee3a9c40387bb14bd030609c80c0818f1d1c05640c1815206240c8819502ea01740608a5912ea26c4a1c87470a8e02b40698a17014a0b4c19480f510be21a44a380eb0f7a1e343c38a2b14ee0e443a980c703de2272075c7e910364f6453940c78152017452c8747004201dc01287770f7a1fc438b871f14e60d1426884e701d611bc1db8320818306540c480c1018e03563fb8776818f008403b847307864cf2060c05d0152030416d94390e92376453140c1815206240c8817500ba03043f48813103628840638afd15110306054805d0182284c51087871c3903063bb819508e606240c88175015201742358807018221a406387871c3a25c44d780d3065237ca063ca63137625fc3a380ad01a60ca481c40c1831206540ba805d015210d448080c10aee298c54489bb09a229b42ab8d8a81831e1c1ce93211c3a154c52f85950e7e147c3de40ad87b20f742a384b080bb017424280a9086a0f7c00d83dd004a0aec056881d01f601bc06080c70eb21cfc27887270f1a0354065811d029302a440e81950a8a072c753814a81ab207421b904d28b2391c83f85c90395031e060864100ba0aec05480ad103a03ec03780d50292031c50e8327032606e44bd8197278506e639e889b10fe084a0c9c3df07b60c541c2839919b20e6c1ce8a070c7e26dc0f8836700da0b6410840c78292017415d80a9015a207407d806f090a0f7c01083db0e923764063831507323a6466c839b140e18fc4db83672045031e826881d003600948e38fc9032e031a0a4c0a900ba02b415d881d01f601bc060864101aa1ddc24283350e5e1fc40a481930e924134a2c83391bb22f7c8b5904b03de07cc1cc8f45238e3f243ae95b883272074510839d26423e6c9a4855303d9052605480ad103a1ddc3f8805d057603ec03780c10c820354105843707be0f6c0a4874517de19ec0c982410d62072c0dc8f9506ea26820dcc01b04820194164825c8327190440e820b03260e7452e9321269256242a9872f2666) (ReplayFast.packedGroup 6 0x218c9dd80f3148602e60528aee809702a400d80c100ba0f6405e8193148e1d6c0dc80d1009649f4085877717d21f4c188898f0e662982025c0d10aa6017405e80a90036030403280630326291c0dc8a430f0e372c3ad8a0f147a1efc6dc87c10fd21f4c51c871527b211cc49d8943128a11ac4859001124e23f42cb85930fc205ec2938521135a15c451d8477120e12dc02581bd09ea28fc52186510e0226b41ec8021081a061422d84bb118e0ff430e946b13f20d1c05c41bd80ba07741a38a60830b1bfc79782a7010a01cc68440d180ba02f4054801b0182018c0c98a470372290c3c38a0f07ba0f6c0de87bf1b721fa451c818527b224cc265894509ba034441c87e1264e25b20c2c05d017a006c06080650152018c0c98a470f0e372c51f81b9148606f43df8651147a11ac3e087151b7228e43f4875b141e28ec0c2893b128625148008927107208ac92f86b7135a1bfc0ee8a61068e1f846e8896c837b017405e8a0f0152006c06080650326291c0dc8a4306561e1c6e58a3f147a1a74235810b0eee1944b1f81ff12860c3c49387e70d6e1be20dcc7870e7e469a0c9c05d017a1f141098777105211cc02e8775041d061605487bf0fd201743e0873f27b2290a06ac78507221f14a2387cb01aa26b2061c05d147a02a400d80c100c6008408791c900ee26b44fc817b00da04e467f40bd817a285c06183571455030e0618777023602a402e878d03264372061c0a9003603041ec87e90f7e02ec93e821e817b20340c280a9003603040318777023602f43c387c101860c940c983570152006c060806500c61ddc08d87870f821ca46e58db9101e061415e8a31144e28b423593bb0ca2323c4a295f1071223f435b89f70b2e154c8d6419380ba0e8cae540c383720e2c1c389a9021e283205ec0c1015202f4061870f0efe1e340f681931522072c12e893b210606f41ab8a210f96511c2a985551352039c50a41bd946a1f2c2a985590aaa06f44d54193848602a405e80c30f1a07b43bf818500ba10dc13d8193054e077427581f90d8e1cca0c9c32503da06141ef83db076a0d5c4578a352106064c3e4427b92d2087415e944c848702a405e80c30f1a07b43bf8185048625a44fa821d065e42141574243864a0d5c1219085146a2cec4fb425d8ece4f643b5872d0c820ac450c4243855e27d41ab89f681871ddc08d80c2846b07e439941cb943a031e1ab8a30817b1ddc08d80bd018d046e00d80c107b249f410f81fe817b02a400d80c100c602f43bb818500ba0f7c1ed877f0f1a07b4414811b064a0d5c15e8a35076a22bc8418b3b0f9227dc0c9c6b70d763e4c517411b830a284c51082bd03de255c4ae88e110760ed417c939b09be2852063c7770187017486e40c1804a10d4054811b054e24d405d877700ba07fc06090dd0f1a047c054811b054e24d405d877700ba07fc1ef80c121ba1e343bf88290e7e0f6c06380c3148e288c2358391032619041c989592c4a27e435b81ca8327291c1ef83d9031a18445209629147d030e08d80c1054e0f6449a80bb0eee01740ff80a907be43743bf878d018e20a439f81ed018628d42358775031a184451796291459030e1ad835706b2046c06082a708e624d405d877700ba07fc054891921ba1dfc3c680c7030a07b441480c31316064c4b4832f076a22bc841821d944207be1ef83db16761f244fa86b70d763e4c50d4193854e24d4010834b01ba061c8a5852a8187046c06082a7126a02ec3bb805d03fe02a448c90dd0f1a031c0c281ed10520cfca2081b701864cac4c2964103a6260c166899710c219540f7902e8187046c15383d908e624d405d877700ba030441480a915de07fc86e878d018e11ac013801b004200941ed821d0326030c3ba84e70556264210ec0a900ba20a439f83df07b2136c3ba818d0c2208745eb419387b20f6c27b87750859031e05482a7126a02ec3bb805d105228f451581ed018e0d5c50b8aef014a0d6c4ca932b1c5625d2063c05d147a02a43f0817f132a4cac1ab8a1681830304063847300ba064c0d0922d1c15064e0108192818f10d40128118818302a408d82a708e624d405d877703fe1e1c30d880f00420ea406387e721320304073852b030e13e2063c47302b2031a115c3dd07b61f9c98c8317135a132c92f8a3a8177017405482130176042a0ffc05d015224645f4411b80ba02a40e0877708e6246408d8aa117d1046e08d847304ee07fa08dc05d03821ddc48c80a907b2046c5f4821f857a263a0dcc0a90e8a1cfc3a48a19143a0af4647411b84ee01740e087770372030405483d9057a263c08d87491bb220a409b8aee82370af402e81c10eee246405483d9131e2fa40dc81750182009c00d8f79043e1cfc6dd8e1303d6046c4ef421f857a01743bb891901520f644c78f7917d2009c00d88291bb21d140f5821f023627ac115838b191d046e1b5811b0d422862115c9df021e269210fca1d06d627ba10cc72f142507b61c68387146902b606180ac81a70e3449d8947210620ec3e583b5056e034a0e0c05d0382042e405810b147907063f4805d01521cfc8098212837306e40e0805d015211cc0f68dd90427371c8278a3c83db0f644c7823b192e33141d9858e83831ddc0e0805d015211cc48c821317d207b40ff82bd030a11ac75841ff80ba0f644f082b504a6))) (q (ReplayFast.packedGroup 6 0x1fa400d86bb0c9257c43e492910e0e24ec4a3836d126a242c41d8623076a07cc0fa818102f2023406a806312be260c4c0898718e60d1a06ac0ad01721fa40138649009602a406a80e709de25aa06ac10f2392269a061c0ad01720cc4013804b015220443f48a0d0c92030c10e87030eca251c41d83b502fe05e44c5810f1351030e198895712ba24fc41d8765076a1cbc0c08a1309ca25a205dc0ad071a02e4013804b0fd21e141ab81ef0662255c4ae893f10760d5c1da81810c9225a43b284e5043102e6056804b0152206405c8a1d018e02b402580a9103202e450e832510222a241c680270d760af430e87e907be0f7416e878d2392281c0fa80bb0e4e1d141bd8a7b121e51ac489883b112e0ed4043828a8173012c054881110322a2401386bb015a0af43f483df07ba0b6c3a480b914621e3439380bb8632443205cc38d0f0a1f244ae883b01860cb44e9964106b227ba013c0ad009602a440888190fd20f7c1ed802715122a0415e838d031a190405d877f0f1a0574518846906ae294450e866f13a60cb405c80c3876a0d6c0c0899b265625ea05dc04b015220640138a810eba0f7c1ee80bb143a0b6c3a487268177012c0548819004e2a043ae80ad07be0f741ab8a3105ba1c9c8e48027009602a440c874514f602b415e8a8110222a2402e84370d96281c57c86bf17de0b344e981bf1dcd02e6457908328aa1f24b108a06804f02b402580a910221fa405c80c30176035406e80eb004e28844e0838d01ea2864a348c8f127605fc0bc9083131626a410e810f0f0a283207ac0ad009602a44088a21071a1d743f483df07b20f741ed87450cce11c4508893508d22fa43938d7b1ada363c2df85b10b4a1dfc2238d371b12362cb0a8958804f1d7407580dd015a0cc405487e907be0f641ee873106ae009c3a2893517d21c9c30c878d036e38344e140278fd24a4449e889901d6035406e80ad009602a440c805d07b2009c00d81e90d02103407a8065059e0a04a038edf1bae0dac1b68cad130a151477140f581ba02b43f483570e620cc405480f52392270c51681bf1c1903d6013801b03d21d74054805d07b20b344c7838e81d7035406e804b0152204421b8af90cde19a435b86cb015a0cc43f480a92392039c50c8a110e5a150a073c3310e620d5caf884691449037615e80ac81ab02b415e804b01522044056875d0e920f7c1ee82db0e4e1e340f683310fd2030449d8947210620ec1da875d0e920f7c1ee82db0e4e1e340f6877f07b605fc0c0817901aa4cac4bf8b3b0f9258844b340d58efe26844af898116760cf406e8fb7130d034e10484e512bd034602e80a902fa4cac0ad40c1815a02f619880bc817702e40568331009602a440887e9150a0af41c680bb1436030455e83b4818702e40568331009602a440887e9031a2a1415e838d0176286c05e894710760ed4060c17f030226649958978817b1fa43b540bb86624a444a3836d06ae20ec4cc8a2f076a043c0bc89b48173012c05488110c8219740c681ba815b012c054881900ba290c05686410c92197c38d40ad80ba1fa4054804b1022291c0568819148602ec1ef83dd017a1c9c3c68a230172255c49f8435004a4a445078e5b1472082408e40bd80ba012c0548811148e206452187e90e8a1d2451f8a0f1c3624ec48590830172288c05e8a4128d647244fc40bd8fd2017402580a91032290c3a48a0f0e8a28fc70d893d11321d1c51c80ad1022291c05d8be907b2063405e8bef138a571c0df873d09de25b205ec0a90096204402e87e9148e20645218749141e1d1451f8e1b1276420c05c8a23086e2be48e486ca81770b6c16e8a0f14460cac39880b912ae24fc54f87650c82192438d40b98f0a0e441ef83db16761f2410889f8815b017402580a91022291c21b875d271a290435d8c50809702a402580bb0eee1eb43d980b900ba02b451e83df07b2006c1ee8473123211ac3938cb500de0a9c0758073216a31fc042818281771fa407d80b908e602ec66686ed00dd02e6056804b00ba02a421b83df0f6a1ebc3bb80fb029203d4521912512ee0b7403781dd20e219dc84b8a3f146e31b470e818a815b02b41d78935017502b602580a907be0f743bb87b30f5a02e4056872681730af449a40ad80ba24643bb404b80ba02a400d80c100c6019402582db0e924cac05696411bb21f840e08777017a046c70981ed017225fc53189d7065e0adc1da8e2b1162029449f8aef27762a2205cc0bd00960b6c05487491bb2006c060806500c607043bb811b1c2607b40e9932b00ba1f84b2080b912ea27345158a6f056e030c6488bb0817302a400d80c100ca018c025874903821ddc05e811b0f821dfc16d8dd91c2607b40e9932b00ba1f84b2080ad01a20cbc05c80d3144e296c4e48e07018503464b58963056e0cb41da88af2106511ca2489610aa615540738972817302a400d80c100ca018c025874903821ddc05e811b0f821dfc16d8dd91c2607b4995805d0fc2590419780d32776034415b80c31c5602e451840d183821ddc054804b00360304032964113a61dd41b240c3865e0f741ed82b7076a38ac45888af014a218c8418be315de5184a24830b1e3229a205ec1c10152012c16d87491bb2006c0608063265601743f080652c8202b451e80c312da28e44e28a4714460ccc06a8957127e) (q (ReplayFast.packedGroup 6 0x3074115852b052a06fa115c46501d6406a10fc2511959060669981c1030203ec2078ce5045634bc21e80fb0476119469f93150a56098c07587550316087a115c40f087a114407d84650455090e1259164846b006c7df8c1104e64c2a0c0c181003603ec23294270a55060669980fb030207042288465081e3394115cd2f045334fc69c852b026a03ac452869121324514945883e843f178c69e421d81f6339210cd5412b1e22e432690b68427178caec41c1832e03ee69a821101f600f47e6927d038107feb029172838300f46978d3f03fe110401e87a7253e345c0e985d50bbe0fbc2148d3c81f703ec0e0821083a71a1c12581d2838334cc20781c11fa234bc98988cf1a7d070669c840f042634fc3d38253119e1a1c697918904d604f468b848d006a55d437385d5038234f2109c40f04de3f7c93e8d2f0072345c8df88c110ea20d4125917322ca17547da8d4081f703ec67f421181f6083e67f80891a6108260e1864726ed081e10581c4840b4e749d387ad20d6152a100c2f528822ebc25084fe83db123429940fb88ca03ec0759099002a07b40ffd2991a7107b607d846501d6426400a927d1a7e3d1c69a868708821e9c0b58d3b0a0615fca4688e90a6e048403140fb81f600f494c8d3901f607b4698955500364a7c68b843f1fa630747f78121048200f411d8fdf1f7e487c69785010a36147469d81a700660b9c939857f07e6121429982bb18f223c20ddc01b1f7e143c288927302b903ee00d81ed047611946988c1d1a6a34cc21e8073081e3f7c7df8d2f0a0240a469e811b1a7203ec7ef8d2f006e4a940dd8d1681f734e460e823b0afe327407d8d3a83eb140c2bf853683df140c2bf8b0e83db34c43718d4083bb2c1416685d5260655d43d08aba83a721dc8b941cba1f2000a0e0c223059e2b9405b904d16e506fe1368b02837b140c2bf88dc8237006c3488fbf2032046c60886290d5e470cb228c70837704cc58741938eba57a20c6c2872131062e3488893271a18a408d4185849645ca0c1c26f25c9060621f84431b9d05fe45084e127a505f6284848882e718743e288f881fb493c07e40e781ce56120b7c26b052a2c0a0aec49f27a5056e00d8fb526463efc3c49276829304d489d411b80361a4463591d48217006c01e94ef052a10ec01e91870f221b2a07dc5150fa603ec3148c7081f754543d591c481eb13fc05984fc81d72ef46a040e78d22428414a826d04461b2c1638787102640f206ec6c52359036609b946e81ab07e415f822881a707f43349032816f1d3c82140b38e964412001c0b7000602ca068cc1f23fa05ca063c51d05ed030e00d8793203240c2060c33b03b22fea05fc39906120ce41a09229017d02f600d8201040e00a205dc01b223655dc3f140b9a70a40cc59b40ad884a4f9a055c0831c6902a606684e9018901b63af8f3c80bb07e4364404ba80634fa004cbbb1c0200246fa40279b16103c6bf40259b06103c6c7402186120cec400401b8042006c320802701f61ddc02e80a907be0f6c3798fe500de37640b7874520f20dea010c01b0c82009c07d804b01521cfc2768977210211c46ec852d040a06343268a4e8037009c07d804b00ba006c0108a3f004a138c51c83e317cd009602e80ad0042283c169801b147e009c07d8777009602a421b8fe514861e1c7cd8751065602e44d68a3907c628dc26a8a3b01b2237c2a9933320ba1f8c49d8385074e3af4832889d13f219bc0f889c48043006c056802701f61ddc02580a910120af403780250f0e3e6c6ec80b90e7e297c50e8a7b136e0f8c16983250716294426a8a690eae0364010806d150202ac50391c9018d02ae0fa86bd112901b61ef83db153500860138777101202a402580ad003600947cd80fb057a01bc6ec873f136e29ec50e802100ee01741ef83db17de274c0df8d510cf63e5450382cd00da38ba012c0270eee1fe407d804b00ba3f942718376803702b401380fb0eee012c02e80a9086e0f7c1ee83db0e8a02ec0378dd91fca1d6427184f1206e1c9c363878d00361fe451083571469006e00d80250196291c5078a3912da290405586bb1a5502ee054874500ba0f7c1ec81dd057a0ad44f081d70c2902e6013804b0a8202a2056c0a90e920b6c6ec802701f61ddc025805d07b63f9427184d70fe613b405687f9220229b452a903708d22a141fb8d7a815b012c01384e301f601741ed8a39147628dc23483e31af628fc1fb90371481009e054804b1032009c05d87490186037416d80ad01720cc421b88110c3a1b1c3f483df00360f74060838d017a0ed40bf818101a6034439787651276250c84189270d761f24af886fb0efe02343938c730d3a4a643e040c38c3a0f7c1ec8641207e0dec0ec8616817b22c449f80ad017a02e2060c0bb015a02e4198804b015220443f482bd018603044a3883b076a05fc0c089a1265625fa060c0b9004e192406040c3815202b40258811071207b48e48a0a817702e401380ad009602a440887e90176288432482bd06ae28d4061838b1376043c1b689a081874a444a3883b06ae28d419883b506da05e44d0810f137502ee054804b017601740ee82a7086e2044013861d0d8e08d453040bb815a0e3405c80270fd202ec06180d512ae24fc324929081ab02e439880ad071a0cc4054804b086e2044013861d0d8e) (ReplayFast.packedGroup 6 0x1a4499e815504e62a8499c938d00ee007404b88d10d65025e08f851d0a3609cc83a8096813333bc6c485b71ad9025e35a930b25a9006604880ea802704ec28984f70d5d000e0018fdf00d21a442e4933c80070fd4001808701d605e40f9817900060fd404380eb0106004c34e8ceb18161c940cb8018802705e400183f5010e03ac0418089081e10f413f92ef19e62d4c678857f25de33cc5a98cf10a0604dc0528ce7006e3014604804908ba19041ea8105076633ec3d181a704964fb4242848b090e032491382e31f7a17542ed809710da070c105867b0c3a4ddc463801305a620f4469887901320c0417c8216812f01241ea88c5291a20b404b936684ff339c01b843d081e338c0cb8cf1091a46fc09988bf1f862bc467d90ab037a33ca0cbcc0b071105e600183f5010e03ac044869102f23f9c09c827b1a3635140318fef1ac200cc00b93a301f2103c6af8133091a0db40cb4179a00e000a063c0690a55000e024845d0d3a1adc00180c704de49f40338fb5264600e409085fd0f360bd46908d4b0baa0a9c32082e7049645cc43688730dfa212c453892b07020e0c41d835107560b2c167827d0ce601c45aa817910120cc41da40c7818e08a66ae80851a6d031e00180c703e704e490740c78006031c4a68d6c818f000c03481810352352c7f38d2100921174348827b1aba04e40318017088a09fc6c5850302a613cc6c9884d0b7e01c40a68119022e031c0cf41a98b3e3c3a0c0c147216a005c07cc51322fd000e034852b0006060480182a7126a30dc00c8d6c8007000c67740978d1e1e72001c18105ca05d48018d891a96098c0018d21020a4bbc09b8d8b115a0ecc6c9400384c600c409a805f108a3f0c42190f9107e2314423887500d21904168840d054e012422e83f5091a0b9c2db80b5000617540078095012e070c105901f066656bc0f980f904920ffc42f839103510606034852b200630dc1c4415382660ebc3d190cd11560602073c18b01cd006634888b30bfe10a400c852502a6055c7c4840309e23bba00cc691116617fc95f86890852052c1f7801700324dc4114851d271e466a293c29502d61464962922d28f914962ff868908520fbc00b801904521d1c8cd878d2b891486226948089ff4e348eb44fd805e00b473c44f985ea1d3c3db854e846f3eec11b44f78f6e1ebc6579370846b478411a44f58a260ada06cc15501b1087600d821c89e7123422288eb1176454c2ea86af0f3604cc29c44f18c5e55fa277c50311ba155c9b344eb85a23caa0dcc1b9168d139e82c91b489bf083467344c3813a00a21a1c85710de0d0a14dc6c920ca0a6a25dd279045512de25b8d8c8567027c939429785de54d475841e9851640f482c87bd0e221cfc0f48be120f21b2436382970ada4c847f482b309f107a60f49209168d12de6ae820d1a9512d614587bc896336346ae8d6d1b12321c6a544a9856a1f8c0b495f9003a045a0adc8930eba056a24cc3152066419224ac1351a450fe621483f888ef1a54835446f9abe1bd46cb445b892e0fb221dc12f2bd910de3d690c8886b42e4924816922190fde3ec86ce87bf478c27091b487bb14748e943db88ca0fd415043d9893246d21e8c43d087e37ba1e2d37b118d0ca634a8328877710a48f142d38a0e0b4a0b9c691052a224c0b986ca8773128c36143b38b7e4b721c4c2a7126a16cc09d8513261247342a6849509420e221d3c121026642a467142d9896a169416c400385ce04bc00143a3852a064c8eb439b87da0fbc25485f318590e5e2598560872b00b495f8d188727028c9b44391826a579a1c7c5ff116647e41f5438da3361a221c4c7af26e21c9c1c3c02304510e1609c918886f734442ff8d0e86ef140c68643759aca17fc6b1436f899645a21b6c58b0afe35a48558d6086d710fc21e8d6e86cf177c8b94365849635521a3cd470bbe35d21a2c58d01d50d0e019813304ae0b9c77e825705ce45da19ecd990476366a19bcc3f1b36475c68543358f6a2c5462f432fab0e4b0a195cd0320523402194c51704550c9e2078d0481b7146406d4325acd253e218fc71309424f4211ac69103164e3411a4317899613da17fc691271a046a179c7b5162a2ff2177c3ad076235a2174c68705bb094c3d3803d29960fbc24285d5214a17a216dc7a703a50b669c790b085ab34441418dac85a71a3c44f423b84de0632114c62922f508769c68fb90455070609695592939060612b82e70f460e0a07dc415238103ae69a80eb047634f43738d3e81d7119407d81c1047634f420980eb043a020c221818108a233fc348921d0d3a451415b9139213234bc819801507e61abc29f8228847703ac0e0818101f6119411d860704f32c14295423b983a0704075818101f608ec23284290a56453489c8295213201ec00a804f29de1b2c1d48f8906421dec34085ff04f103ae0e0846501d603ec29542c5805e00b4732401b80362fd215ec01b23b50aee00d853c81c7006c071416d803605b215bc01b1f7d0ad600d921e8567006c2b342b180364062157c01b0a490ab600d923c8553006ca1342a3803647d2145c01b0f110a1e00d931e8503006c9a2427b80363eca12ec01b1f2d08ae00d843a8053006c01441818302087469988fb011e34c20dfcc8b1dad065e28188dc8303060407d821d032e34fc07d823b08ca)))) (q (q (ReplayFast.packedGroup 6 0x1a4493e826f007200f43589323055610b43a282f51a4230e46a5418387ea1a440758091010e0b7c6808d0f24fa09bc01c803d0d6233f468285d5087a46344608875030903561318096817f13d4198833701aa3f7c17c8aa122724ce410c91a30616060c00183f5017e0aac88e836b866635b205fc33701aa3f7c17c8aa122724ce405f433781aa3f7c99e83371f46060c9db83498f5e30dc170c2e101f10cde19880d51fbe4cf400183f5243a0aac0c18d6d05a21c2c0188d091b12094409a890500bd0cce6c4821f1a410cc606a8fdf030633ba195c293076e0b2a180c08f1abe468c1858251195a44740644183860203540c182f9011e000c6b18fdf04321a7439295990de235a2180c00301aa3f7c0c182f904323f7c67a81ff0d3a1c94acc42f984da039205fc60d0432468c1ef92f72b4a055405f81a0830703547ef800307ea4cf4153921d04da0aac0c1912b05f2020c71e86f11a290be606a8fdf267a060c7d187db04da44ac0ff418380060fd406a8fdf267a487421682ab04da0a9c0c180831c7a020c12893b50de216fc68a418381aa3f7c99e8ce101aa48747ef83d100060fd4155826d0d3a1c946758cf519e2060c6718c0b03fe04dc1e192db0596086c1498f8d0765060e0248451091a46fc01a8133117222fc42588c51f862bc467d83c321560b2c0c18cf2842716042818178830713bca554179891a00d446e40d582f2060c06a90d7042509e62f18fbd05ce346a109c00307ea10b4155822d04e6084c25b8b1104a209146f242138426023c6738cf519d6095c13c421389ea33a42218d591ac635146af8251042509e621e959e8433086461b417981aa4ce40bc80d521ae060c550827909ea000c25b8cef1aba352c6908d8904b213f417381a7287a456a169c08f1a8909e6139827884ff137c67a42798d2247bc28e851b1f6a49cc10ccc0b011e309a0c1d3cd01ab0354001933d1fce060c1fa82ab043212dc216822d030234840d4813302722a9a10cd3a5023710f408d832b1a1d046e21e80891ac6351408d8d1a8307035485d933c81ab03547f38183000609e41fa82ab1a9634246c68cef1ada09340d38449043109e6001818301aa3f9c5a983f505560a9c13c8d0119c238f41268d0b1a0a04d404b427986d60fd4155808319ce33d4675824b0467069c10c40d580060fd40c1842d054e24d406a826f25f63ed499194d904661d143de861707864b6c39082cb22fa0a3c117936b06160d2411a84cb09f508d63489215045507fe3788cfa81ab000c1fa8183085a0aac0ff80d5046a33ba0ffc00307ea060c15582a703fe020c1288d0119fa38f4682812f012d07fe2338ce719c633d408d8cea8307460c8dd800303fe060c67782511b1a13f46a58d2105ce069c8608d89089a456c47188470cb631e20c1ccef04a23424690812f1a9636340d38183089a43046c441ffa376000c0ff8413193d07fe00182790106110c6808cfd1a1e2e640ff884684f3000c8dd82a7126a339c67091bb07aa1a440248c0b19ea338c0d3803304f643046798cf10a0615fc21f81330de2062c67d886d10e623144168fc326ce024c29b853309661e6c24286af2a5249e43e692d8846b0944690812f1a96363417381a7030611346c48513027613e456642338e1a1c62108d4d909321f8c749420991e207fe43a818b834e092c173803303fd03566db8e431ca638c470c8251025e03520c1c2e70066017c4718847107e21d4462820881f304ec07c411b8bc60b9c125943081ab104404bc5e3002711243aa400380263f7c300800304f2065a001c0130c023f7c34880031cde4e3455082350776025c89c933901aa046c6ac8173811e33aa08dc45123460894185840f223a05540648077237e011c91488b915de23148e7867a81ab357c0478cf0812f1a440098003271a3f7c7378aa1046a0eec89c93391b1235b47ef8cef1cde357412391a3044a0c2c3bd8b07081a44746568d208007004c7ef80030c824cf490e82331a11004e04b801324fa09bc7da85d50072060c11d800301aa0c9c6808d0519fa069c125843d2ad5035604b80130476046a009c013012e0a9c49a83f50d2214ac14a90990316064c03d92c5009e0ea47c482cd26060354075808d19e2149c4728cf323de0f6c0b940d58a560a5403d92c507520a9c49a81932132013c7c482cd26064534120818b1a6e33bc6a58d891b2604a4017844d00be21147e183910a4e362a009c09703e6000c3488097054e24d427f8d010422004c13f869111661e6c13d84ff0d6e0cdc6708d0d089a04d44528fc503e9004e04b82a7126a1a4413f918b0bfe22cc009830d25d603540c9427f812e084434882a7126a13fc001864104670c9c10bcce105a23412108c691012e0a9c49a84ff0237000c68440138d2204ec2898013070e4dc204bc097032e0fd4348869d042e1c941088091184e046c6af92a504f6346c4a68d611ab2189466a42179aba1a4404b819704f64a940018d0926220adc9c682450a3a146c4a68c331a6e352c6908d8b1b1235b483a83ad05ce11140f7c6af0f3607020cbc23316422d240488cee812f025c7f3933d2672025c0bcc3dd221a036204bc0030d22025c86b813904f6018c7f78017005603e468493a5064e33f40cb8e3902f238ea0cbc59f1a1a05e609981ee8193346c0478ce2812f) (q (ReplayFast.packedGroup 6 0x21c281857f1ab603ac13791bb241e3f9c6b58121170e347a0e7c6910456006c137938d039d06ce04c823b00ae000c6ad809121ae03aa02bc2b500ad046e6af81331a350456912851b0a3a1a44316938d28b641d40d986ae80af04540fa869d0e4a015c10b811a80af1a4431680572509046e08a81f501324e94952811b053610540448d0e841b0b7c048820e83f748b4a28910c83671ec40d991d8822b527c49c81f50132489486b92a502223fbc08a963929e208346ac8d1b1ac234c414d8cd4822b026491289390222435ca4f822d022a000c0fd91d10796170c58f8aad06b62caa0fdd225127204440338fef0d3a1c9495290d70a36527c34882b30d5e45f411a81fb08dd08d689c92e7127244d43bc83230222527c0298e99265e0b1431986c523b2208c3a690cf08de11a411a84d505a604b469886f51a790b4e5548a8d154a2ba455542c580a60b1214cc12d0266345a0ffd2250a361474973869123d218b483a829926161abc638910d03fe0acc25442c5965241a2159d22503fe1a4435687b105650a6e6ac84151ac508d65978aa7167214bc23740e1827a03820e7c235039d015e02b829a839f1ac482894dc81af00e406b40e1a5ce014c07091d9280238fc26e84cf17b9038604e80392416073c2e880e0857f04cc0bc41b38c66174c0d9829a85674e348ec86331902174a0ffc111127107d604c92250d220a9c13786b129ba1d1414587bd241e019401580151fa6048434e87250d224e3411a86b1244a53743a2879b0a021adc8ec81390b9607d460a80871a7107d6204840d0d22071c0fa8bbf11d235c446a845303fd07d621f8537038f1634aa940f3887e07d204cc0f31a96026407980031af50266159933d038e03cc04c8c670d2218b4832938d00a90acea4f8098838f0264a4f933d293e0a9c49a86910c5a4194638938d1fe619040798d6d05a210348bc95bd0ada4f1a04cc0f319de026499e80f30132071c6ae4099813203cc6b682a7126a085e20d8691271a12ec8f786af07de0fac00a8747081218cc8ec4099963203cc67780f30132357499e81c7a7c6568a04cc0f31b1a178c6c483e1282e14ac12680991a424bbc07994170a56362c08288ad1b2604dc1d940f389ea03ca0dcc6090bee101c15140f3800603cc6a48ce705a6339ca0b942881e70b1407981b90d6e023c0418c1500a6342a0dcc2b3267a03cc0418217056603cc16281c71a0a06e4686857f0a061a449c6869d0e4a49b467e82510e1212ec8db41c7805e110c2f180fb118222fc43a88351f86023467f82bf1a1a1bc40e38d14857f02348368cfe842f0acc99e82b301e60b140418691271a1a743928d0f23d23fcc3168293042e10344a4938b24463e24ac542b381e60b14a0b808f27c62d2211cc08f1ac503ce0798cf083ff31c41cb840a81e70b14079805321324f8c0cb40f381e64cf202ad28500aa07fa117c1332bcd03ce16280f319e614ac11794a119e908be37890ab19f506e6348938d0d3a1c949ed841b002a2fda079c2c50d3a1c9434881b919d603cc9c6840d082a33d4856862d12920a4c9c581ffa4463e243bd909c81e714ac670808719d6140c2bf855308ae1a449c6843f0d3a07fc67a90ad0c5a09f41498c71045e1fa499087e30efe069c01b83d3180a302412587a322e24fb4346848b090e123441e8ce3020a108c42f80f3152908be67a872529d233ea0ffcceb006e10fc07d85e3118222fc43a88351f861bc467d81c7834e10fc12581c70392082c8ae827d04720d8c1b081f4837314ac23482c51fe633d40ff857f0d3a1c941e181b919c60b9c20d85bf1736547c41341b98d223fcc67a938d045e12ec348938d1f6a1abc8ac82bf0f56457c31981b918e108be0208ff30d224e3436486cb22ba18d431987cd045e4dac19d915f01960acc1f942c586620b1419b8342870f47bc280838e8687000c0478d5a866f0a54046807b02aa03aa198c00319d90bd6153933c858b000c13ccff919d908de11b9152837711140dd420985ce049456541bba2a623bc0f64183891a2da20bfd0330d9902ae0558e4b1e1902ae0558db50112378a055c08f015502fe22984571c99000e34880bf0306000c7ef8197054e09b414a893502b74e345814003800606ec0ad817f09ea0fd415584b082ff13d40ad80bf032e3fbc0c182b702fe044403b417f83761a4400180bf02b6065c15b8d5d096e34dc6c48d4b045a011c61b8d8d186600f49528519097634846c5817f07de0d0c22c8583081a231c9698b3e82b706ec0c180bf00060fd411d815b055634dc677812904a2352c6c680971ad9056e001818322720fd444982a7126a08ec84c801520660a54962807b0d2206ec05f91ef02b646841f986af0a0215bc12084850f3614fc5b6820919de34846c58d890b061c22104cec51b9a0b142268dc2837702fc00183f501d6024417a81971a8a358c20981bb1ab210f40d3824b254a09e20ddc0bf032e0adc1fa80eb0122000c6b18c270d3a1c9434881bb1abe163494f8d5f087e1404613869d0e4a346c93c820924d10bd605f83f501d6023422881832272000c44990990476339c30e9033008e33d420983fd118e21bc45d82f519d610f4aa042f599ea339c8d0818b19c5060e05f81831fbe14aa0c1c0bf000614ac0c182f505f308a468442f5800602fc295818307ea) (ReplayFast.packedGroup 6 0x1ef2072c6910bf2182c10e40d38006007c055805704da026434e8003003e0f6c1e0869106fe10b419d80d301ca32fc16195de81a7026434e8003003e0f6c1e0817f264203f406982c30d9903f600f869d00060f6c1e0809900ae0dfc19d842d04da2df414780b88133015c7ef80990d3a000c00f83db0782015c07e801b0562139a07ec099056203f4001801f085a0e2434e8003003e0f6c1e083730132075421d938483ab1cfc00d87bc81fb0264348938d00ae09b434e8003003e0f6c0ea829511260b3c0fe87dd044203f20eac01f00060eac00f805706e609b4216800306fe0cec072869d07b60f04815809903aa169c29541d58c962f2436282ca81cb079449693848133015c7ef80570132451c02b8099236a1a74001801f07b60f0482c878b056d026634e8003003e0f6c1e0831706e6015c34880991f460aec1d4902b17c24c845e440998d3a000c00f83db07820c5c1b980570d220264072824103aa0ea41cb80ab03d20ada072c0990d3a000c00f83db07820c5c02b83a9048a40ac1bf842d17c22dbc5b193210fea2dc204cc01f00ae1a44136837f085a119c07282950b8602643658b6b178640c41ac8ba688cf007c18b8057085a0dfc1b9869d00060f6c1e0902b067610ee325907908271c4438e87bc862f0c5c34e8003003e0f6c1e08057069746d415b828b0a7e139a18bc3730006007c18b842d270a360218bc69d0006007c1ed83c10d2241bc39f830b06960adc145842d0f7a0aec287853f062d0dce34e8003003e0f6c02b86910bf2182c10e837287bf40c41cf86cc85a7091416943dd8d223a4a1edc72519810a3e14782c8873b169c965417f862a0e741cc817e87830f6c9094113997e4e341e0811287b7015c34885f90c160adc9c691d887a3027c8fd4245848a09446f143af8eb61e44393847f08fa13ea1d5cf4f1bf2020c727434389020d0a1d4cf4f1bf2023c6b443979bee3d447a988ad1e450e260708f4886ff10348f182aa86e7007c1b0c69106bb126405d8e928663256c198434381c6132a19dcdf705a23c8a00fcb19003d026604c833b06863d6c763435b806a00c46714357964a317416f40998132127476743438b121604762433b8b22322c2c28ed0866341c4167432b9ada362c6c482131a410c8e496908103c90c6e1628d92860f0dfc6c942dfa4464a9c190401f80ae3f7c00f42d396c62d441ab8b5c85672ecc1af8b9e855b2ed41af8ba0822b005ca76405d97c20d0402e401f803e04540cb81552679097621d8dc50266381211dcae115be1fac56e423995ce56dc56d42178816135420441f597122b0c5c541e3875202ea0c4c0312471060e3af8c2282af014c0fa9068822b24e499e4113a272468a070c23919e9017618d805d0461026e1d483a50d9501767cc805c80d720dc5658ad106ba2b2200fc05704da007c04d806b022a0ab4159409b803e015c0c1826d01ca085c04d40a9815237ec0998dc0815304d40978e8e813709b416986b480d7007c02b81830d224e34153893504da026c08282eb244602a416f81d901c201ac16440e183120b3a054c2a7126a1a449c68057003e09b493f80e0814313ac6fe401f8306015c136832b00ae060c1368691271a0a9c49a801f0152028412e823a8153015c15389350226055c054411382ae09b434894dd060e4e34916811317b60974a668fa682af09b446880c507860dc2054c26d29ba028408c401f803e015c0c182a7126a055a00fc057030609b4348938d054e24d404d80a905be041412e803f054e24d40f182cf0592007c1de818900d50c1e050811c80d7465403542ed88860f42062c28b20a102a601f82a7126a026c06280a9164a3e3216fcfa300ad0b4e3a4904317c6088474342c5998e33ea156c293258a1f5445a409b807e0074011809b0b8e078c175832100d6455a0abc691271a055c16282ac837f06fc5ab8373172a0d7c5d242c7a6622bfc5fc87fd17a50b161368307022a2f8c159c1d90d690ab613686b52616413411a82ce84bb0884911825c84770b3c16483bd031206441479223232a0c820abc0a10d224e3413686b52616079411a829302ae48bc96242358b8e234424140a18d224e3413680170046028405181e303d6502411085c700d61aa210bc26d0c16076482182ce822b0a4c08a41bf87562e3c5ab4183a82e14aa08ad2c5073a0b1a070c09d05da0bac8ec8ad526e2488c15686b48133161c0df405780ae000c6bd8b19013203840c186910c5a41949128519022a0c448b7418381c218b43489065271a0a9c49a805481c3015c10b818301c208d404c4217830646ec04c418380ae36346c48d4b1ada060c6ae8237042e348211bc5e3046d060e02b8d8d1a9635b42f18d8901324894280826f2646483c3cd812101ae060c690420f8bc606ea070c0e100ae30cc04c8c37244a147428d820e81c3015c6a58099034e30cc11d8d5d04ae36346c492251ada3ebc2f188751182454c0708d20846b3fbc09c82f8842f4a9404c420f8836499202bc4f500ad07fe01e926e83eb133c20541cf89b6102a0d9c1270375015e00180571a92026402b81b31a02021c0448d2f03e635120d9c0570132014c11d8d45012201dc0aa8d2e822b07fc08a40bf881a3f8202bc69d0e4a02640018057036602fc0e78d070112356a05fc0bf1afa341c6bf843f0112))) (q (ReplayFast.packedGroup 6 0x1b7c0304117881a52a431241158262456c7e281ec80c3045c03080570006435c071c08f19f101860018d9100ae000c0308d6700ae000c62880758b6601d2030c00301c635dc08a8f1b00c2435c6f5411588a6161408a8cf91b363f9c907826f0a0634ac090817e822b01846cd40e3800635dc0718f1b1dce02647ef8dea81c7038c67c8fd11aa9038e04c8d9a80af045437080e300ae357208ac11701c71b7c02b80031a26000c0448d6680af07cc02b40cd8a0605fa050c0031c021b646fe405780ae33bc02b80030dbe33e202bc0a10fd20a9c49a8057019a038c6a58d8b00061fa4153893500ae060c72b87c70b66063c70c82e7025e43b482e81148307045c0c1818f8b660ee20c1c4491a4205161318b99108e20d48b241158276144c08a41178006364208ac4f915a5044e1738b991f3e0712071cd6d019b028480287e9054e24d402b85850dbe000c6aa80030b660ee469582e7025e04ec28984f9159d030601782630f0502860508cef0142362c6c480a11ada1fa4153893500ae01846a540a1815202846758cf119e6140c1e987e9054e24d402b8ce70006338404f8cf881431fa4153893500ae020c6808d051a1a0184685409f88c6069c3458289049645c2030c2631159015e7ef80572679017625f840480af000c02b905d022e028401f81450006060c136831b018201743108105258d017601f87b70f5e09b4198805d2812038c0a292c7013e126c03080cc81c70b3c0ec80e2818330dc055cc0b0106304a050c0570006060c08b91470f6e1ebc136905d0636063c35883230d2604540ca904d03ca4cec10d8f8f0226030432580ab01410306060842c832b0b3c071822117c5063e02b811706360d2400180ab030709b430082231da64ba4ae082c9231e450a08bc11700ae060c136930b031e3004a3c418f84da4c2c16591c928f1060e13681172616015c0c183bd076e41340f2821b1802120c11a90210e1a1ef20c1c057000609b408b930b05960b3c10d8221054a0e7c1d2811f002e008c5f181ea822f015c30584b4822710341bf8c5d0226101208ac7b72b620c641d083930545044e25f82a281c70dc42a28bc880bb1ebc02e88d0818318e40c194db081502ae37886df1b51015e02b93e504e2561499e40a98e160b941768dec80bb0c64170405780ae16cc87640579fbe4cf40018057116e09b435a85d50c1a02f402e82c51eea3dc472c8e031e62187c024870b006210448c8405d80ae09b435a860d00ba02a41bf80a08153000c36c8d9080bb09b435a86f10fb6020c68740579fbe038c00180ab00ba1ad402b87170306007405480c1262e0bdc62a9565022606540c7811682272ddc08991d1186d044e3ae81f505660ab435e864919b502a61868319078e0c7400182a50591015e35a85f90156000c0548fd9076e015a054d33d01560ef41db92230d6a182c05481e103a2130c82140a981560ef41db92230d6a17e4306800300ba559408a82c9269a321410b8409098a1034140803f01520b146b683331c0502a635a8b770226097437880a88227183419586f104a21f6a02ec92d12b61c4430586b504da1dcc7ec863924520172055c0ab0eb21d6c1638c8281cf0d5411540ab8156038e136933c81574cf435a85f900060b3c0608057037e0e7c165405d8816136c2044057839a08847c785c703b6038c642401f8b4a5572001c05d00ae007c34e800307b602ac07393ff032e1a44122801f0d3a000c1ed80ab022608fa122c05d0d2202ac11f8cbf00ae007c34e800307b6039c1e583c7067218041a09229224108fe02b805d0156007c34e800307b61a449c693ff01ce065ca9d8225267233b417f83bb17821dec7b58b0705d610341b583011ad507b622281ec843b04bc24a41fd8b620bca0a4c44b0291008619f802083d3005c1a14189889206220eac44d072106be288843681f710f407d40b38ebe02ca0bfc445170d056e211892081fb4b9c87440e5849e08fa069c41d188102e6231927a8157000c00f805d00ae4ffc05e409984a222b202ec69d0006007c1ed80570d220f0404c80e50156204c05c80430c1a1b1c284920900ba560a05cc01f01321a7400183db078202ac40986911d262df407280d28157000c00f869d07b6026434880570172537c07280ab271a56640cb40ab8006007c34880570172537c05540b980ae3f7c348801f01321a7400183db07821ab402b860d01ca02e40ec80fd222623441bf842d05a503f600f80030157039405540b98d22007c04c80570d3a000c1ed83c108021ab430687ab085a360405c880f1d25039602b8fdf00ae09b434e8003003e0f6c1e080990f621a440728813077e03f436392c524120b0c8a140fd8132039434e8003003e0f6c1e0881307b9039602b826d01ca0a5416540e58006007c05ec2791af5026602b8fdf0d3a000c00f83db0782015c1a5801f0d3a000c1ed83c1017a0394158836100ae02640ad8b7d0d22034e216817f1b0102f607282b101a502e65ec80b9166e502418481af07a202f2072c0570d3a000c00f83db078203f40f480e503a907a600f869d00060f6c1e080fd06c2015c0eac09902b62df4348842d071205fe02e938482b71a44136829502b503f6001801f0156034c34e8003003e0f6c1e0809916fa015c1bf842d067603949c2864b0586086c83c83f70e22) (q (ReplayFast.packedGroup 6 0x88c5838aef21410aee3d384450bce4ab415d88c10862542215dc44526be4ab2159c5810a061e7c38442b1a5560ab641f9434854b0434014419188a6064212ccfa922b503a632b841701d108d69bb916d26cd08663158734840b148c1f941e18afe140c207817883b300bc12c805e8323115c72f41478afe140c15f40df882246fc8cb941a816721449cc40198032359406f819124d608140ec819101be051c00c8d6903c202cc10641e18882114c7f7812101d6357ca87850307aa1b9c6b18429299612148cc92ab11d102ce059841b043208d20c8c019060600640a3820d1e0601cc17c414781be42ec0ec80191ad2037c0f0814721863c120a3c2b11aba24d40a382d300760ab20a3c5bf081a309c14d8d5f028e064415292c10daa47741ab8d6683c3076400c80df056235740d489350566147c6b4840d184e0a6cab782090eea16fc0f0862d164a19e4851962f226e209a158c2b1057600ec169d0b51abd0aee6ae901503520ace11f8fe71a350ac66ae901503520ab64678d44840b00646ae4187883652a206fc0191ad20764294819701be43046ac40e1805a252a06fc19719d2037c6ae82691ab2357c28187a70afe1c2458080c881bf357437380e08033081400c80df03be00641028d6c81bf037c8618186840b01cc10282f083231dd42118190840b1bbc10242a588461dd433f95c70b6a18ac9ce420580e60be406f807321864cf20c8c2050bea18ac33c40df8032064406f8d74851f049c10740df8322037a0d4d0d72749064637780191ada01cc0d4807305f2061c0c882818076434a0f0c62d1f0e108c104877502b601745928679044a18140f0423f900a23bc8df419180e634240ec84610a06352c2f38037088e0f4c0c841c18d0e4bc208ec47f090204720c3c1870032023c2948cea830f00642948d6c80330a0400c8281047e061c6d7841b299622843a5803d03820ae20d7c41d24de101c24f85b1035e01b462d4281830e08fc139c08f19ed00660c390bb0031091668785df1a0108fe37781868433106c02183ef07da183c0e040dd9056037441441879b1e061ca9941c1a5ce409c02993c520d2454426684d30b96070407a40b3807a409c0594187830e3fec2f8818683231a1c99b885c830f06440c341e18b7e3174393823f05bd064620e933d128252a20c3c197030e2c0418341878852448c214819703b24cf4550830704321dd42df81e1093e4fd418f83ed225e17cc00a810922660814a9d90c9030e064403e91ad2b410786183821915424cf469081e1085209cc24b8245061604241b7427384322a8499e81e1225e0424122d53b19de35ec6c482451b2109768cd912e847f428c11f42458a06112ca97883f22b508fe3e8882883c3096c1308dda83b335846c5808903b2078486b8d0c846b2284a6590690b96184a10dc41b265e085e59e8fcf20d108262118101098a45a20f0c08f19e507666c580911a7502ce20e94cb1142014c204862b278a02cc26986030c622504ad481c185161334410878f075e08aa087c7c10c36183c1f940c1889a0302071c6930d2a0e32062c2730d6902a60718d668143138c27694ca813357bc67c40098012000c6c586df1b4501860048d8b00120184679400980ae1fa400181d90436026400480a107960bbc289814124223f5427c80a90dc23b841048e8081533bcc1048e948143002402b819680130264989821b03b2015c11a80031b220784141800904da33bc1208449006204a402f8847106a35eca7b8d4a8013026402b81d9043608d40f080031b220a9c49a80a918d200241f88621055e0282054c7e900062b1c3e383b107a616242248031025202a406281c102d209445b38ac1238e15140878b5917060d8c5b040fd894603f20e0c251161503165638217179a2bec586810f19862ee41af8ba2815304a43f48003158e1f1c1d88589029a42e4054845f0f8e0944560805f0a8a20fc3598b830d061ff442a8b810ab6135c5ba40a980062b1c5e6907702ee2a5a04cc21b0b12076402b87e90006170c1d88099079602a43d18bcb20ba57245e640a99ec21b847874099846a086c0ec80570fd2170c2c48003013209bc0548f610f8e085c7e8824b1dd502a613787e900062b1c1e98589088a140c09687a32bce23a405487c708be2fcc42a8683018a1ac2054c7a30762000c7e8927d1de600e41258e9505ce070204cc235043607640548d8901320f4c09687a32c1102660018f610132380211ac1d91ad9086e02b81d91a6d085e5638b7883eb58f43ef87910455076637b81d883d312b411541e5854e065a0f0c0570a5507660ec806100061b7c6b386df2626000c67c41db83a235020ecc05700c2000c36f81d91ace1b7c229858503b611a467c8d9b24fa335401c8d2a83b7375476a826f24fa019c01c8121019a39ca0ecc6df1aed07460438d12839b023469940618dbe01820dfc08d19fd018602b8003011a350202bc0571b16015c36f8060832b09bc0bf40618006368a02bc0610dc2015a0c1c0310f51015e0c181bf00ae357497d8cee80af015c0308183032a06fc9f183d30f8e1fa400184490062073422f868b04a204ecabc815511fe498401181e91d021e4c097805f15e62a8c4aa883e839b422c02b41bf8306015c0df90d719dd0716b1d88e8837f060c0ca8251115a36220cacd6d0307) (ReplayFast.packedGroup 6 0x3d1c14a91bb1f9a24d493a92a502d2018c6218da11a9e34943d381d30bbe367c3758f89260a3692031c43f08ca0a0c0be8f47007a018c088822b0d064a9414a91bb1f9a24d40e781930215073e21f951b087e369c6a98d29291a21b40c5417da37636b493a86872a36368a080d1bb087e30bc6c190bb01d60d1417486d50dce1bac6c28d8125e6361a000c09502020f542288001279a02de075808d052a01ec05b816b060102de232800319ee10fca0a400182020254232800105064092000c101012a05f4152800104d2073c03ec15523a61e5c06c4001812a0a941ea80011b5a368418587a8800302541528155000209b48f1860d236a142427484e1034202dc918933b058601f2000c13502aa10fc000857f03a2368a000c13502aa10fc49a800118a235546d181a7114a140c41f8845291a3f0c34185370f361abc2ea86090bee238c1798d2a8003094409a815508a20f5421f81d10a061a2c07a87a923e2000401688c728e6460c1ca8d2683a303d46a741cf8f4e1b546d18d2b0a0615fc384417d99f210fc34582a519e615fca4688e90db633d41d385032bce14dc0e78cfa820302546768337012a361408086d51b05040667681351b0a10fc04680eb02aa03d46a4817d0db6360207ac251114a3ea4b09409588ca025407a80031f9a10fc85d92a501d60d14025824508520ba207ac095217603ac0e8808723760ab204ac095126a03d413c84650006020c688852b050a0404686428588ca000c0418d110a5611441ea843f0a060954955883f22b6460c67e4101a1561bac16240f5820211940018cf70a561bac07a82c4820311940018308812b119449a80950a56040404c8083050a0ab636a8d10850b4bbc0418cfd02620a144238843106a43e436d869d25de33f401681590a32343c1bd84891a020944af182e7069e047c00b809321b60fca142d2ef19fa0866128915a812b24d40808cf919da0254888415199ee052e3688cf4812b119429583d519c2012460d92ef19c6056404385190aa6122467382e70066069c1258133048602e4444888b10e220c445381c30126025408f834f06fa0e041c5832d0f46054425583b4820311942958465013202f405583d50202020c6868503230633f4098802d029634449c082ac829715fc1ea843f0db6343c10c883311d104060558099087e3384679857f0a06460c36d8cf5222210a4244830719cd03a6079810104ba03cc080941701d1047667b800719c903a649a80f302024f8c81286d529224f8c16d93e3038e147c936814b16da014c97383f5265e3a64073841b20d24f1417c811d09a2134c266828515ee2a3c57180e915e90c06679808d1a750b6e5ff8cf68203119449a8101060200f41868003039a3f3403190bb009604f4122c43f062e021c680824505b633f218bcd3d1a5e345c3d385df03a50c360e890bb1a810c060808935060202640e6830d0106429c688430d99f20734184430b805a460c694430999ee0c0e3738cf4860311940018098820304048dd90bb05a71b540254101926a0402006c6850512093c0d39171001a3e82080c465015614ac936843f05a6020c67e802d0daa344436f86db08d60b14687810106ee147c10e88f304a212149be42d3a22211949368ce302663384295843f0db611ac1808cf519e6107447982d30a061214673853304960c0a183d19d01c609041c78303a5fa4592180cc0b0dbe1b6c67d810119e90bfe62e828484bb106c12e42f98d123f3c1f5406b86e21aac03542858c120a12073d10d0f2a039a179d1d922cd0bb620d845a8203056408042e19fe2419a152c51910d648b41ce4285a40212ea12ed06900a600f47e680630ba20a9449c42198852038c1c341cb839622220b1c41b278904062d6841d0a324d8c0b185770992131c7c487cf22921a0410c867c81eb16fc1e1891908521dd4ad087d50f9a09742f980f502024bdc7c4862f2a0109761e195a10f9a1f543ba84290b7e24642018679020218a412e41f188ca14aa0e6c41b18ba18b423d906500a9040ea5082e081e7040c49a80f3039a04e490786d51ae907361768465050635ac997827d1272014c3458d330b1a30ac22a86b7087e147c17e87051ae2140c36a8d7504de035c7ef80671a3a351c0908111034e08ac173850b04961a54445917126323f0c4f389db0a6e170ca2083390f36208a079c465020607346bb82ed02ea000c6ba8d05087e0e146a387a705f20d1c16f8d7105e61e9c12781a700660b9c09980f311e221d441a88a9038654f41c186eb03e20a149a142f9870a351c0e982f39fce3472176cd0505cb021c69942e18526108c62e42df8272056428c9347245a4612149c62d250a0154a74801d05260f7c83286cd08724f5a0e6cd771e8e07340b58d70839b11940018d75282e35ac86b8d330d0e10fca8d410399d6040c49a8d4720f600bc0e68d77026a10fc4528847106a098cb08808d265e34cc6b594cf07aa1ea46b841cda0f6073461584650006475c6ba86e71ae5073e3cd8368820724d46758465011a020c6998c2b1a0a09440e78d1d007e4f346bb86d51aea09b47378d7302060aac2168d6b0bae3e920e7c251087e456c9f1883f1ad623141ea93cd1aee1b544198d751ae239bc9718d73008e51ca081c26d00a64eb4a60932f077a088408182eb1f9e0d340e7906885a7))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc28180c904ca179c07a40c987a6032468c40f58f4e0f4c076c687255652ea05ecd251a9e179c0e94083a1ae0e1421e83d31b42312c6a98d110afe140c04f8dad1fce34a409981e1041e360c1498da680fb0b7c012c06100a20004041802500fa024c679846919ee08fc6718137020a0ecc04cc6eb19f501f60008051004a0f8423293e3013233dc67982a1047e01f4671409980a205547a3800107a600c40af8da10f5236b2012c43d07c2119497782a5004a33dc67187a70266123483682a1237e22fc7e1846b0a7500960af920320da0092049c15f0239020e678815f1b31018603081f300a10186232800300a2000421e83e107a624d40498415017a020c6788cf9054233cc67a93e30a0633840308cfb07864ba408b408388ca000402889350126103c05e80ed178a11940008051126a024c20780bd01da000c04c809308ca103c076803107a6020c08d40ed8062000c1e993e31afa009c3d48d84817b000449a805101260a94207846520da02f2055c0610589024e2328003012602ac0768cf119f233cc2bf8503057e338c09b810507664a5a076c2d108ca000c36d80988157024c9f1807d06b602ac6788cf319c633b409981e081570554b3393e308ca000c21e83e10156366c6be80f504a23534737826d1b2e10b431e8fa4815701f410e8465000602ac058cda32b5a06f2055c3d301561ea436f8da4815705541e185bf1232068408491a481271194001843d25de056428c835b054a0264055814719e2338c8df8133091a1b7c45f8cfb10b60f0c2d681a101da239c05882e70126339c08f826d059e0b2c0fc839f25ed051e0418d0b25de020c10f8cfc82371ea46864117813e339a06ed3af0a71018e1688cf480a3037402880632622083206ec0510302018a064c48d0381018e0648d6500c6119400080c900e6083406e846500020324039820d1abe4bbc68d91bf117e3f0c6af80011a36123423280c900e608346b2843d02361e9c36a853b06da359a064cd5f00a2000421e83d308ca000c7ef8d671a8a03246b08503022e027c681411788ca000c0008069022e058468d80c91ac200040288d5f028e33546984161a54a0142064c4650006359c0288fdf1a8a000402b820d1fce046c68d82e70192037683686248193357c000848d00a210f436f88e71ad203b42d692f480af0ca40b5886b24b601ea028c465032e0004232852908ca000c064933d00a200041f080dd00ae35a206ec0c9019f1ed42dc90ec80a34b8c57594cf00a2432a064c4650006359c0b084650006359c6af80cf267a309c00083e1126a03242068625053641a49978775041216fc31890a301b903266af84650006359c0678d610a0615fc99e800103a207dc0bc80c883a316fc082813725d9072612085d50d69033e22a80cf02c31b7c6b440cf88ca4cf4971804700020f849ee90151ab6058461389350b5a4fa408280c9237e22e446280cf0ae906fe289813f03d256aa0a3cfe721ae38ec0a38e1683271ed43d285b10d66537458a85490b9a11da051c0a3284903de125888480db014c973870500a600e409e809d105e130c2e88156800301b40008d5f01ee49ac6ac410b86f2072207bc06d08ca065c07b80012b2d03de07b806d800201b46b7810b262201b468280011ade042c17d82e4821700040368d6f19d6020c682808d211634ca036c00100da042c935800100da042c232893503a2000c86080eb032602341844193837e0a540c99099002a10a41cd41d1800201b40858465037e0744075849120490746000806d2182042a0dfc465042d06be09d85a102b24d1cac09088823b020c688410b88ca24d408e80031b3206fc08586e71b2d042e0d78d0b187e042a0dfccf10106023468593cd1a7104766be84651b3604740d78d0b21760a0a0d7c087217634e208ecd9b19e204046cc84430106342c0468d39023a1b6c6cb411d9cde353407ac15500fa087407a41018daa366a036c06d000207fc12e90bb012b34e40438d0a80db0004036941708ca0912036c9350002074413c811d00da02549738100812b06fc04a406d80da047604a90c103e2086c0d78c351b5a1bac6d840e184d2038204acc0b19c202540808cf6812b33e4232869d023a0254181427980d21194000824583a2085e860852a8403338408e8cf883a333c40e88d0b011a4f8c69c41d1810633c20dcc891216905f60a0851307e213042cd925126aa42c49469286820349bc20d81b91679034e20d8216812b1074834862b0c624b9c06991ef278a3e741fd8053275a48cc1de82270d360a2c25785b304023daa036d26f08362cf42d984070bee182424f806d263a49ca000c0011ab20254080817d01d2073e0b5886b00f60e7c073417d88ca000c0318d648203000404a8d5919d211940018d65087e147c07b819702aa24e403d8d5b04fa0f5422882a504aa1a1c6b08503291a45c441f80052866460c0fb40958002356404a8d6702021b546b241019ace1b6c4a68d6281d342ec106409580020254ab78d64812b000407b8465032e03a40b0809481d300046ac80f71ace03a46b040f39a8a12148da40e98a0615fc2328197087e147c0aa89391ab60f548c181f7106623a436d853311b6358a04ad4cf064a21aa031c4650dd60062000c93501e603a404a8001020242ec075843f08ca0a0c0be9099009e) (q (ReplayFast.packedGroup 6 0x92c05c4125824a0b9c0e5824283db175401240b9834e02e2000c001096d07a6000822883c3000414b41df800230ca0eec001186d076e0008dfe83a3000464a41c7800232620e1c0010b2d07060008d8e837f000477841bd80023d9a0ddc0011d9506d60008f148367000478141b180023c3a0d7c0011ebd06a60008f5c834300047b1419980023b1a0c8c0011b1506360008d6c830f000465b418580023cb20b9c0011e5105be0008f2a82c3000475d415780023a120a3c0011d2104b60008e94823b0004690411b800239aa08cc0011d01045e0008f68822300046c8410b80023d82084c0011e21040e0008d8c8203000476440fd800235ea07dc0011b1103d60008d9281d7000469b40e980023572072c0011dd103360008eec817f000477a40bd8002352a05bc0011d5102c60008eea8153000473c40a38002395a04ac0011a11024e16782e1059502460008cee811f0a248f886c10aba4e62046c1b1054502262f18024810f144c87940838a0606ca03ec265091a04cc15d402b8942556a012c243294e0612000c02500021bbc015401f8a2a007a015c025000200ac03e80910572023c07590d719ed01f6015802500020244075807d21760094000808308ca000c6bb86dd1ae5020e015802500020244075807d129a009400082a7035101f6012800108ca000c371807c80db1b7467a402b80da00ac041802500020a9c07440838056009400082a7274901b6232802b004a0bd4000402b8056009400094fb21ae01b2015c06d0e4a020c01e802a810701b4012800121ae077a036c025000209cc03684650006009400082a7030d01b601281730001012e15385f08057106c9e284bf05fe0fba012c04b0056119401282a700e61bbc68840458b4e42ac28c81590272441a015c04500da1194001802b00fa009404490d71a2501f605482a7004901b60758091004901ae8f888c680a301dc00a8198808b1194001802b008a344c025c08900490116015846500060094048893902aa3502015c6e3004b01440008935004a00ac0228513009603ac04683e108ca14ac67682a118160a0c8128003052a44e467b807b226a233c343825319ce0884035835b0dce077467a406ba49210d491687950d95011602880250056000449a8513008a012e0a09299002e046497c83a101cd011628983e108ca14ac0348053282e4cbc49c8e99204a0a34036808d04020aa411580e700960114244829102ae1b7c96b8aba808b1a4c671851319ce01140da824b05ce506408684f900d60b0455b406d88ca14ac997827d282e4094973843d19ca01b469780fd244212245db8d3d0de22aea036c03104a2144c6068889106a21c442388a502424c5447a957d037e020c69f40618486529c2f38184809704a40928ce2805700940288001126a01840158c3f012a012c6cd833d282e35f420788cf02de3532025cc3f08ca0a0c3458d7d00a601b499787051a4609f402586d51b31012e01a8fdf1a9a0b9c12581a70a16222443888bd030a070c07d85d50416365c3bd94ae805701840128051000224d4015807d254a1194001804b014616340438cfd0f4e2cc420a840f0126341a051c0eb02061b9c69e407d88ca00ac001843d07a6505c84c8f47017a44e4075801d002a05ac228840f025a028c03e826b031901f61e9941500f9028e0b583e11896124c6d09135027a20bc8c484851aa600dc94a402b87a602fc0e3802b03b6064495282990146012c055808712223432051c1c704de028c04380b719f9028e69d80cd1a2d00ae0e3802b0f4e4a9436a843d07a656b46d18687014500ae0e3846501ca0a64055802b1b5a34a404c8da08057071c14c80ab08ca09bc93e802b01ea483408081091b0a103c0584109838e119414180cd1afd040669582831a3d03d693e801504de019c7ef843d07a64b9c99789390e0a3a6413e8165022208ac341869301ea04046aa8da306ca069c229917482034cbc14692e708ca115436d81010c72367c834840d19a904061f094a3001205fc1df85031b4903d66928d19266a20d428540ab9a8234ec0558d1681cb01a401c806d24fa039205fd2a52486076c169843d07c209bc7ef927d002a02fc2c6808719fa340436d824b034e0b9c68792831a0e0c9c59893af1f7902fe67f80eb1a5e345c1218889117a02fc8df40e585aa360a064c5e7037502f62328003282e3d1c0758d8302d61a1c66792e11afd02de0668d0c8157140cb1d88e903d9028e229935080db002c0364099ac7623a495d4061804a0184012805100020f4c23289350a560264a0b8295016e01ec0b58cce81331194295843d07a6409422a82830132302c6728ced0d161634096805312720bf4382814d0602140cb0493790f361e8c47b8abb0aca0efc3e28779104502661e98031011a03ac02987a92499024e0818d0e80c334e40468cf0804b01440008935004a018417d83e1211611940558099082a024c67b82a119ea040c05e40998156422c9018cf7013202ac845920319ee233c6738c0b0276144c1e185b9017a1b9c0318f8722520da40519370817b1b5467c40aba116144c09d920708ca0f8405540838bce069c08580e480fb36844678d4e80c306bc012c02500c20144000893500fa0e140418c3f1b32353437388cf1b2e103c6be82930201020e1c2843d01061e9c7f380bd08a6) (ReplayFast.packedGroup 6 0x1a44238826f1fa210ac20f893104223ed2172c4f5005502ee05d82b5005502ee015832b005602ec27a80031a2e0b94196c9312932219c0fd40bb817600ac195c003065316f41464315881a0a1205dc02b000602ec2d1828c817700ac00180bb09ea0a14206841f1afe34d466a8d7c817700ac001869107ea0a141468931085616bc115835d05321abc20996190c760c5405d41b5888e06d41f2416782ce51b20e1c5e50bb2070a193d4a10f361e7ca8a82488387087c29c81c30a0e141494042f980fa033216bc2d724050b560428d58842747ac0c640458dd235ca015c02b1aea0634238842b126235cc3728d7880570114109802a846b021469f4213a3d60702015c0451b4200ac6b282f9008a36840158d65038234a411a8d99010a34fc2de90572baa36bc6d390fb042646fc09088c12ca2019c43a8d53272a090449442358382020e2d79372805700ac0228d83038201a40418cf72ada01fca178da6810707046948fd108e2219c6a9840d08e6369c898857d0bc6366404182ca808b0114040804500560c9c11a82d5008a01a42ce83291a3655b47fa8d26865301fc1948d5f1fea358c208826919590ca6034956d02be3fd469e4235846a011216ac04501020114015823505aa0c9e6ad815f060f01fc69a42d585aa0c1c68d431dabaa358a183c8671ac65344461884901c10b56034815f2406103418c815f08ba00c422383d326a601fc69d8d390a0604c41584235860e03a2022c2d5008a08d418e8ff50b521ba4192c6ed1b550c767fa8d630b521b946b442d5808a08d401582d51ab6219c18dc6e91b010b56022823505aa346c1728d172baa0c2e3748d2685ab011411a82d508ba0c2c04288670636111c1e986870dd2367c4518d968637104487d85bd1a790c2e6b08d5f0616517c698430bac62335216ad131008908d6022802b046a11cc2d1913108e611c42068fd105aa347c6be8d7f19aa0b2a16ac471081a3f4422382d51a32219c1198d2685ab44c42398471081a3f4416a82cb8b7a16ec1658d3885ab05d401a845d08e6111c1e988670b7656fc06d83e7117222fc4628fc326ee187414c822b0d06215416a848d0a06049c9498da485ab111c1198d96846b33b467182d519e61674678823521ca339211ac5a30616231487d8127091a46fc11a88bf19f63f0c949430b8b4622e487d91be85ab44c467886870615011604882d5063603ac02282d506190c6e16a808501d10b5608e82d501f63f4403e80bc85ab04742238fd1017a179c05e81d326e61e842d880f48527160c598425b8d0e0b52111c07f27be16f4699402ba93200aa06dcd2f1a9a355c093848d044500ae06d81c1023a00ac074825b29420bfa12dc0bd038203a40c685e7023a00d4000825a8057077c0ee82930382063405e85e7006a040c01580fb22a6230443a824f2c06233a015c1df03ba0fc428990f100561b9407a42e18dd2365a06dc0db06360b8418e8d5929720214699431da9720c74a5c841f27ce1a1c192841f27ce02143768d42864b11141e98d311a3635a4093848d252623a4476891f117a35848a994a10bba358a191cce9063f021467242e181b60b8418d431d9a7e02146b242e1a9724fc41708d388637036c07481c106365284374810286370704186c2ff01d1088e8a981b591de4a4a0adc0850369036e15388d902b60c3420f936501b6088c18bc07f1a65088e11180db062e0c6603f8d16862f57dcaff85dd29fd088e186831701b5056e111815a862f01a420f93531b3235bc0af8214861b036c183c20d0345036e18380db1fa2338c6758cf7083e1a1c18593fd19e50c2e22283d3123e22e44749153257617746728309abaa33d206dc3070382063408e868706120644a5084c102061b9406d80f4861312341e9844703ba0a9c49a891f117223a48a991bf17ca177420680f52b7a040a183c3071fa24fc467843079fa202420e5d483002a109c0e5949726b90c0e12881888603366c695807d1aa907ee348830103f50b6e16d8d5e8603104cb0c8e6d26410bfe376801883431e843d381a082df56fc0b785df01c90be60408cf683ff109c236862d03fd081e2ef826505ce081a17acfc50291096e12d81a71eb2529c94e42cb9a7e345c6978d430d0e00d42f3824f0f3e55d215ec2cb05790bce2258fcd016e177c3d381d3254a046a178c51304550b960428d1a81a3034435741fb8d2250fc10886ae81a33a4c3f18299062a40ca04ec6910456147415a809d027a07ec06842e1810a357a068d4f30136034216dc08119e10b56129957085a7108458e4233849e08ca087c28b021d0b2e28d851d28124c2a162c5e904a64c0447842c39a7e0b063688d3c857f01249df42bb85e206d215cc5e7255a09947ed42ad841a0242154d58d04790a8e32090fb05a10a4ea508292801b118c006410f8086043a150c44b2c190a6e2dc833483ff10640ff402b8b6200aa14cc43928b50a5e5848002851b11cc001428588e2000a13ccc5d235109ce225951a84b3012468f41e783ce46f40f54245843a345a11fc0811abd08a63688d7484430204074421f8a7610bc29a421d849a09648fb421b8102359210bc0811a6108360e0815f0319082e0408d628413020468d40e1889e0382100c5df004a04720ffc40926ae00549f041f980de318a0f8c08519d1072e21385e08173))) (q (ReplayFast.packedGroup 6 0x3e4a4c807f01f2008c0348d35003635040c580a51a7e08546978267058605b40f38d3282db1a1422783d51fea34ec0b68d390af6456a10ac07f0046029469f801b1a8203e410a8d33291e0b0210ac02300fe006c6a080a51a7e062c07c806903cf480c0d1c40d27ce1b4c6a140a580fe008c69a818b0036350402480f9014a01a40d18d2f164e12246998d3d050644c410a41a381f2008c00d8d41009202940f38d33162634f421581a283cf03e4011801b1a82029421281a388ea16bc1228d388317008c10b416d8b5e2aca07cc1a30047079c011402b884a4462011c023005635dc6148c2b01f205b412882891d3a57549b294991ae610346b5941b2c02231c8ad886f1ade1b640c58d79176e351a0f3d2b702db008c0c680f9000604440b691e3236a0eec206841b093e040c07e80fb2836231c420821882db03e4011818d02da521c08180030222077c0ee8c170db203d20b6c0bd0006044410e80fa81f303e4011818d02da03e40f3828701f2008c0f3822104f2063415183f90da603d2151c0f903ce09e4368810284f303e40e041e781f2051600d811081f3008c0a2801b01f235da0a2c145004635d407cc42501f1051601195d501f21094097c6d11ae503e6871802301f24adc6b740f9a23203e4097814503ce0836aea8da683cf04c422686852baa16f46d58b8d11d24f7ca468d80828b006caea8da8825f44640978145003607663728db0828b006c6d6412f80461b4495b8d7481f316ac88c8da11b4a57543728d9e804701a413c815f004607640e0402381f2517c07d85b32bc2008c097830281f3517c034827900460b4410691bf11722314a0d846308920f4c07e91f30a0641b40c84023881a4d94011814507c20aac106802d01f1037645c88e901ba0fa207cc3d320da1ea40c84023828a09e41538935041a02940ee810301f616cc09d930701f2005c01181e70112570a0f3c26d2396079a0a2c40d04f2083422480a52baa0a8c07d84b9028a02f2151c2792baa08340528489050f087405e4279810209e407485bd27be57546ad84111ac509e604082791abe03a42de820d237e22e49ef95d5118a356ca0d8d628507531420883c484f3020407485bd025e04ec983848504a243ec0c4424f857e5342089c4490bc6098c089420d87c200aca2f811083b316f49ef82a30669073609a8158800f0704003811082cf044414180fc82b30bd4a1a410f9f623ea40ec408da92a064200fc08d03cd006e015801b256e007a02ec24f01d9007e034827900b64cf413c800327e6043c00d81590b4e14642bb87d9216600ac02e9363097a12cc0b390ab20da09e4860918301f603d408e825501fa456c22e8049107e23141ff861d003e0a9c02c8f8922924812087c27900064fcc015810f08360832087c27900064fcc087802b054e016413c801b2182460c15985bf078609a407d811d22b6211c48e8287039a0b4c413420d80364304106827885a71e6c22780bd0206177cafd42b384f200ac00d918302da064408e8255056603d20b6d0c101f5043e13c800327e600ac153805900364304001828702da16fc1e1810f104d05b6143802b054e01640e6816c850f09e400d802b218208368c180fb01fa064408e8503005a04c410642798056006c85d809080bb1464870401b80ba00acb05801b03d1083622783d508ba0ac200dc02b00ba582c0d1801a82db03d400fc6e50205006e015805d2c16007c001802b054e016402e80c704f6006c0b68697023a3f340ee81c1017a466c22587a7251e074a00fc02b054e016407d800300ba00ac2cd850d093e499c8588091050e4f4c00d8697227e1d1400f872683f734fc60e8c190d2212ea02ec05d28ee00aa02ec1a300560174253888f018d017602e8003005607ec20d8c5d012203ac0ef81c1032203ec08e803d29962284093844b08c2053c1768485094a466487888e911aa158caf984b304f107ee02e800301d607040c880fb019703f405dc68704e50176015926b018d01561f192928057083401594b900060cc2015c0bb062e02ec183802b041a0b9405d9649054e01bc02a805d00fe07ec69f405d81760b5c1834055883e3174a22862d22f2015400e801500ba4194877935d05a61dc426c86790e9a032a16bc0bb05ca083419980690d3a0b5c20f8d391a764f9c6a1826911590b6e2088da6841b083400182b50652083419581fb817607ec183420d8176083474e820d065602ec19b8339043616f402d90f701020b6c23a8d63081a577219cc22101750cde05d830780fe085a106c30728be083405d433582be480c20693651e950cce03f80ba860f0cac05d831700d2480c18384112bed0cae1958867066302ec02d8069267a02ec10682e5834602ea13fc27f19d102ee05d945f05c90b5607d81c1017a1e9c34382b8817702ec01592a519d502ee05d82b505a90cb6a0494de85ab0b5405d832d012216a467a8cf70dca33ea196c0bb1fea02420fdc003051a16bc0018931293207ea195c867000507c61e9844522c502ee05d81f1005601a404ec03901ae09c404e41f18176339427a81f1065a000a05dc02b254a02ec1e98cf719e6339467884470a06546423092aa85cb024416ad2a5005502ee898802b1faa0242015c02b056a00ac001945f017600ac00182e5050a24c4a4c842b1a6607ec16a42118006) (q (ReplayFast.packedGroup 6 0x484406b9117024215f42dd80891d5e05fc73340898dc2350a015c00508564ff469d402180363502008d2a51ce1003e0118005001e00447fa8cf28023008c002800f2baa33940088ceb07a6008400d8cf90d0a112c48f9518801f008c007801b0055020636981d48057054467c4021801e008c67b40118046003c67b801b004633e4002960b00460044002842519ca44641eb4011804633cc0a7850308c60014212922b00464f9c6718cfb024e023c336400f80360044007802319e5003e0078023025e0c8a008c021004600ac67d80890a06020400280232c6e33b43458011061100ae010802319f602240118ceb00560012010c0810dc2160404087c70fd202242818553001e001401185bd0f4600846f08445013e14c429b822f090a04846df8105129e067470f803f0fca10ac116827f1685027e0e28080804316f46308c2524562c9c6df8dd705ce0084116827f1636547c5a04021964e10942de81cb0bfe038c01086af20ba2e8a044c00f0112008c674408980460c7a040c02319f1003e00780718046006c67c401187aa118c22292a91b79003e00291eb004633cc007814f000a008ca2f8ce4801f003c281828908c6008c9d48c0b19da01c4040884d088a221c67588030486339a007d499000b05b4008800503e6003c04481bd0a0602bc054844507a6027c0a240af802200140f9800f000a42ec0c240a9802200141c28011000a003c0f981be801f001416f800f01ba05143428463016e02d43d3844b028e02a428180ae816b1e9c00780dd028a1a142258011000a118c0a18105076602d428180af0da602fa05acb4f0199003e0028fe701ba003c2258005028a42ec07282df013e140c063400f802200141c280051fce001485d83d301ca1e9c0ab82e7026604e44ce951f13110016007800501de02d40c681910022160c8dd81c10896032c20d82e881df4a9408e4005a54a0474044800501ba112c34e851f031a123416a40dd9fa20042002c14501ba10a400240dd820602249528011028a3f4410080bc818f05cc17c8146816f01f401c80cc801f003c0b092a5023600440a291bb037602dc1798100816f10a47fd88a103da02da007d2a5023604cc008814508c6111401a848d001e06642818039037609bcb1d80dc8073140c22283d30d0a00e2007d2a5023607440e380890f4e154c2468133028a094c002800f081a46fa05ac145088a0f4c093848d032220ccb0340af87a64abc07c401180223f9c0f4401183d20514034801105761b5c034801105760514342844b08c6046416f81090a0604e47f781b307a600e6938880480233f7c05e801105be04242818139028a3fbc0d983d3088a027a008cfdf017a051423182df0322140c09c8fef031a0f4c22291ae800b00e40088005109a0a2423180890896031c0c7807102f605dc05782e9031902be0938289091a00d415082c510b223b201cc0c708c60a24002884d023a4bfc0a6818f00e1004609780ea801f1a1422588c1117e24747e186d303861a9a002c28901121a14063812f110e003c00280ea801f146401c9247027a0d3c1544005823a031c04489170512221ca9e812510ae1a14231844b0f4e021412986a7253608f4a6485d5000a003c00881a5035606b41a983512542141405e80af05c6060a057c127016a02bc246848f01de03c40c38faa830700ec0f5826b01d10496342844b1142175412987a70d4d02260e0801b030604440638fdf025e07a493e801500720474092818d017a03f494180890205049607580490d160a24231818d017a12340d3824b024a05dc7d0418f808e01247f080fc8307031c8dd812f03d1031e09780c682db008c048412f85be008c872809081f30994ada40c5929a029636e810280c72abc0814023804647ac0314023804640ec031805b00d20292059d4d70ef6100a052d2ef0a55023e944807e81030a24059831280430084a2b8bfb018901fe281936e80c7018c0348023023a20940c780a501f606448c1806b831a0f4c0c14063842a01fc0358063293234d2035c08100d600c41e98063014a52e40c787a91af9020603180231a3e107c07c406b80460204031922b044635aa031c02300c601ac0478d75245634a2047c06b011e48ac18b806b011e029491595d5025d023e0358023010305b468e406b814a079c03480630102023c168806b00fe068a0f3c06b00c657fa047c30700d70294031806b010301a4127956d043501ae031802300d60824031806b04360414052806300d6082c22483d508c61a140408d61011e227c47b818f047e04dc2de908d033635a40a6936e83ab42346b4408f8a064acc11f406b82be0832031c049014a016c034806b109e232404794c503aa079c153806283cf020418e41d5860e01ac42788c9014a012404794c5109a01a4168840d26a62d14224807f1a72140c8f8418b9a7207546a1408f811e062c18b408f831601ac42788c9014a4d94aea840d283635ca035c1e7031602940478d7100fe34cc0c793652baa35bc2068d73089a140c035941a811f023c10ac07f28be34ea047c449014a0204024846300fe517c69888671a7a187c58994c5082234bc46388cb04da22ec4918cdf0baa1ac4341808e80c757546b18b4d00c5079e011807f28be345a0c5c023245605b621280f9a6ca0c62052c01b022201fca2f8d408047) (ReplayFast.packedGroup 6 0x1260118005001a17540ae816e804b009400c402b80460014a708fd1004600140c6859b001a0064342805d017900862d493ef045600ac2678021248100ae015822a804705b4008802319e6006400680231fea052a010c28b27790066038801b1ace001400c93f100320014008801b126a05f408b4019800a006449b814480330014008800d0036006408b8f551efa4d647e88f3b1df610444674019803604442ce8005803600146cd8011001a00146ca80fb0b46445c3688d96802300649528010803300140118cf100224acc0b640118032004404180208033004400c908d0092003400d80050da2366a024c0051b2d006600c801b000a366a00cc00d000a1b4c6ce4011800a03ec00680490042004400d8019022205048c480610179017622393d5010e12143cd82b8803300640f44049804249ac0c640198042006c00c804900ba00f408840498042006402482fb070a01a417d81a1001901a600280b1001a006c5a7810a80bb003409c869d000a06c42d9930921da128484992f9002e42d2024c0492182063200cc55300320082024c00501f500663f48139001a006c34e800500320bec1e1810b0da216fc0d494b32b9d00860b68005004633c40108937002201c49f893e7001a008c206842519ea33b4675941b088e00d42ee92b88043006c0118cf9004633ec369800c8023008c671804900223f4468d40119a32017408e801126b2008202ec0051a45004600885af222e4fc4006844704b2347c8c98d2680230034223801b0b5e4fc488b80111d1900862d7800d003600847454049803634ac01ec6d70019008688b86d11d110046751841104650036010800d000a00f469c400d800a0044a4c8d7d009247ac6ca814f0036366c05c800c807b517c0084021a26200460b68005038203ec0c0931303d1003600680110042008c0ed803b00ca00440068021007a06ec01181db04d6056a01ec011001a008c01081db000a591c0d740219fbe05b2008c00d00223f7c0088fd1000a36646b29647046900460118cf7000a008c6788011004633a46038071004207f436e87da8043008c008807119d21b8467d401180e216bc5938023054e09b40fc9117032633d4007c6d919f5003605e8c21000b003c02e92a51fa2003468c803d001a003c002805d1fa200842318011024e01a421291bb2c16532c9f38ef9090a3bfc2c1814f0f4601fc944821e80d300f4006800f000a0174010846300223f448f58d47024e3f446a78d530a06160c0ca403d801a003c002805d1fa24a9400881750a3e00f42d4960b10ce34646a395bf01b500f6010868508960034007800500ba3f449528011007a39ec0348e7707a651d4a8c4069884a4f9c3698e7c807b0084342844b001e0014008803d0b0601a421282dc80d30034007805d1fa2008423180391a8d00f6006800f00ba3f446a7400d800a003c9528021001a02a401e84252c160fbc9f385d500d2112c36987a703a63a82034c005001e02a4b05800d254a00f421283ef0baa01a401080251d3d02a60348005004202a405580af0b464f7c6ba84451b0624bc6d340af815200340348da0815702a40068069000a10ac9fe8da08153003400280a9015610ac9fe8d71000a003c9fe800d254a02bc01040ab80421b4405540af80fa3a843cf8b4e815702a40068005004202ac9fe840d1ae6003c9528021006e02bc3698ea4815f0044093848d036a36aa055c6d31efd02a60068005004216a4846809f8da2367a006c00d000a003c04f8425007a0fbc2ea80250041003600792a500d234a4008814f0a060084225800c813f00440a78069000a003c952802108c6027c2818d291a3a112c34285e707a600dc44f885511ee22e403f83e7285a34b204fc0110b06140c03480050042049c04f93e7211a10340bc82291ae5027e04f8011024e160c28180691b5e03246bc409f8022049c0a7850300d20084231807f11ee23ac95d866d1ae9024e6b986d91af1023e69386d91a5901a60478005001e017400d801102ea01a41378fd1012602a416483411fe2027a054cc890732027e49883c8811f219c002405d8022021400291eb1ac20044042806900360a7c008858300420014007805d1ab210944508289011e35a42dd908d2c6e358ca098d5b0c3e2e12047c6d30db20dd202ec00f00ba02269528d1a80bb008404c80108043008400d8d67000a003c008801b23d6017400792a5003634ac0088127001e00147e8801b23d6368c6aa85030b06083c4338da88103103466a8da280bb368c6bb8583084a46ec6d6844b05d100ae61e85730a2e1e3c1154021810a0046008945f00090046015801105820082015c02b00220084002800f1a7e34c469e92a52376345c699949901be34d2015c02100221b7469e4011811200ac002842b0042003c95294c3211a4ff4047801107a60f842228d3f0d0a017448f88b90da6020202ec5e71a5d0046281800f254a00442ea88a11d7e3b047348eb9089654bc474822e8023003c02e8eab004a004202ec7a70896140c23186d31d5a3b0c1ea805c811f3b643698eda81130014215801b001e50ec7fa808908ea15f469892a5241e04840558d3281130014010908d0111020676091531ce900ae010802b01021b5c69f4081805600140078fd10042020475a402b8056140c002800f1fa2523c010846304e2)))) (q (q (ReplayFast.packedGroup 6 0x1a4413d80a90456146c28e82f1271a027405f806b00c201a400c807f065a111401c8211010a054c498808c816702fc05840a9817e517c035409d817e02c405f806b013a02cca2f80a8813b01540ba809c80d7000c03540bf8042517c05f9131004102fe05f80212376031403180a3012a02648f5805c818b4a9402a40bf815e008437086dd004a423402440b980fa015200fc01f015d02ce7f38094803f3f4404f40138a06160c147400782ea007c0c68021016602f405f80e91fa2024422480310252004c05c81c1000e09a40269435282e211ca7a891d0d0e574458240b9804207740ef800304da059c49c914f29d605940b591350b8e002416783bf01e9004e01080b3017a02fc0748fd1012204a40ba801f031a07740ef879b01720704001826d2b0a059c35986b516060a4412885d520d2103400940b9804202cc05e80bf01d23f440ee81df0d3a1e8400380b901e902fe0108175003e06341538073016602f47ef81e4803f077c0ee80b3017a007c0058c310206000c0e080bf0dd203a205fc1dd03be002c05980bd215e010c00f849f07e617ec8998c310206000c0e08fd1012209a434380bf194a047205fc44f00161b9407080f5108e16c448e8204803f02cc05e8043001642bc01081dd03be02fc7e88007236a0f6490d860d04da007a05fc0b3017a05d4021800b2532065a059c00b01664c4401040b3801605d40598129012102ce0ef802103ba065c05f800302ce4cbc05982f1031a038c06940bf812200bc13181dd0042077c0e08007286a0a5489c9099108e01ec89a801d002a21d44548169017e0474251813f105d02fe0109099009e0a540ee81df05ce329c07a93031f960b3410381028167014c9738939265e0fc41788e9902ca02fca4f8b5b084618c49e280c5053a0a9c49a82af016503160038072817f0a44834840d0206035404840b9852a426403d9303009e05a45bf40b781fe0cba002c005182902d60028d108163001468940af800a340a055c00518f902a60028e14814b001468340a3800a342a04fc0051a0102560028cfe811b00147164085800a388a03fc0051c4901c60028ce080d700140514069800a389a031c0051a0901860028e2880bb00146864055800a33f2024c0051a1d00e60028e20804b001468a4023800a303a010c005012900660028c768017001400c81c1012a00840c6807303ba077c07d800b023a1234012803922a622fc7e1804901d6049c95d9293032203d4aa6802302cd012600290d7012900e600280950042063400c807301f6002c08e81c103be17542ee85e7020602f45828111009215e40c8845f007101260028111012a03ac0b3809929360642012c005031a12340e0809500e60244156813104aa03ac95e95fd000e17542ee80bd160a040a005c0050032070434380950042063403980fb088a077c024800b01220ab4026803104aa03ac206800702560a54a05943301fa211c41f8845291a24747e1819105b20c9c07a80550d4d002e002801903820254010818d00e603ec01285e7001602f2012c005038202540c682530f4e1a1c22280250d4e03ac48d8fc327f60232024c0050382063404a8073009202f402e804d0016024202ec005009202f40c6802501d6025403982ab0016001404a805d00e5012602481c080bb505c0034049831a00dc08185dd088a1e9c4678661173900960028095031a01cc86b82ac8033001404a8019032205ac28c8025003a047c0738005012a00640c8816b004a007428c811f00570e7c03d4025800a0bf404a4019804203ec00c811d004a4a940484025800601ac08840198006044422f80fb0a0600840c6844507a6123400c8091026258ec345883f117210cc8ad91530f36072200cc021031a03ec00280030222025404c8018804300ac0e08025023a00840c880fb007a0244016803d0122000c088804901fa0f543d44049800a000c088868b007a024422f8095265e24e420d816327c609f40a691e3096603ac05e8563034e0934ae988f6807b000c08891bb018a03a2015c00501f6112c012811d0042064428180950056024401680e1039a20fc2c180eb0d0e52349f180fc805700140c8809500564fec00c402b889606444748687291a03f4002869d012a09741864025804203ec8c18005004a025401581c1000649b40b3402b800a03ac0c88025253e025434e8687000e001404a8273282e03f2012c0e9004a000c17f81c0804b044407492bf01490086002809503be0084a48802b004a001404a94952306065a012c00503be02540109491005603a408880250dae0702012c005023a077c04a8021292200ac012809101f603a40888131089a03f4123810f22b602f41dd837f24a6040a015c57902cd0096010811101d2031403186dd0221008e89c82952636505c981807b21be173c166924f044e18ea010c021000a000c0e080e9012a547437680f48043001404a801b852a54e200cd0d701d500461e582ef1799003607d847301f611c42dd842b1b3a1b646cb4005801a006c088801b0022439400280851a810046008801b1b46003601e8005800a00440108d60800b0094010801100460014a70893702e600640068fd51fa2051c03080cc804b008400c8011013e0032010c005001a006c34e859b0a1a008407480231fa202f40158049000a008c85f80250239) (q (ReplayFast.packedGroup 6 0x4c2228037a8ee0112009c51f00163f449528005006e011400988670096354c6948da70076178c8a9404b8a3e002c00c8867002600dc022914f1fa24a94a2f847304de11c48f580610b76534c206806904fa353c07b8d9e8077001400c88b92c76073c6d04013806e147c0058867008a147c0058471081a3f449528019000a00ec14b8d531a52369c23985a30596004c6d0403b8a3e002c695945f23d6020403040378a3e02e2014d2b701190016014800b28ee0012014d26b000b005c0148005006b359c07486d110ce358a014c01f00163f449528005001a011418080291a32477c82b85a900c202646a740298d0a1e9c005844707a600dc2f3807d04ca03e4aba8915081a55cc9fe8d24802b006486b8026800b006434e8017000a002c00380e903720232002c0190d6e011400b8015213201e403b827d0112005c00c801f000a01f42468d452ca200ec86b81cf021a01846b080290b060694162401fa622006200ac0170032011400a805300ca0904343801f1ab6219c6b185dd08224a9468d80352aea1e9c8988d5e803f019412092a51fa211c420688cf1a3200d400f88672b7d007e46786872aea096c3d38d57227a353200cc017003202d4010801f08e2103402588cf0089012ea3b8020802f005ca92804a80ab018c0304017802e012c89880bc8097005c005804b1fbe01544988d5680ab012c7ef80170016219c3798d508097005c02580551a9a354c030800b054e097c3d383ad00cd012e005804b1b3224c43768d9c8097002c7ee805500c20a9c05f83ad018a36842c189311b5e1efc1e587a31796012c6ba842500d60284a448bc71b4e2f440eb86631659012e00580bf293224c46d787a3018a368402a8061254a012cb188292818b073c06240bf8016526402a80610d0e02fc49886ed1b4a09cc6c340c5801602d4498805b8dda009202ac01721ae0a0404f404b80aa34a46918d1f039e1a1c1398d24802f016c025801722620702025c05b009603149a98020818b012c02d8017054e51fc022935300e5012e0258045006e1034aab8fc080b7016c061c4710015016e02d80171b32002c21582e080b7002c00b805b017201142228471081a10ac8148da6817351dc0054033a66e1ba40198d268097005c0db804a80b7005c0db82a700b617c4022405b801624c415381b7002e002c02d8061075a1e9c1f085e70f7e0f2c5e78867079d019e49882750f7e0f2c5b2405b8016016c86b80a280b73f9c00b81b7054e17c4022805b017202d202dc2a7002e06dc13a806700ca00548688076802f0a9c02d8087007a011400b80c3018a0a34a4c85a3014d0316061801710ce003486b92a500ae01840628da91b3e026469340c5888a069c12b92c9082208dc20694a91a3d030e8988016817f47ac00540b3816a057c02240ab80620112054c0c301ce0e84a15409da1ca0a940104095a29e4ce414a86990d2e1f8c31d86cc80c744c40034045831a11cc2d7809d012a35dc0318d6f008a35d40c68213014f0adc23891390a3a10ac34880391262034204ed499031901160c684730afa02740228d6a813b112c34382131ae2140c0318273291a018447490d7029233aa022c0951aee06340319417298601146ac4095831a02542dd818d1af211c421586d91ae50256239818c812705c4a5a408f81160182043c01900e101860758473010e03ac0308d410b7610ac6a186d91a79023669f80611a8203ac043842b0581021e23880ea80c3018469e886701d501860438d3100c21ba469f408780c234fc34380eb012a0a54a0b807b1a6a05ac69d808d1a72112ca4688b9011e34f40498ce529a21b940438d328127023c69e8095052a01ec0b58d3b00c234fc343808d1a72112ca0b8d35291a21b47e892a504a634bc1b38d16811f0254075829500f605ac69d80611a7e1a1c0468d390896505c69a948d11d205a403c804f183a3064b1a8fcb1a664c0c402818b1a2e4a94672408d812a0a540758079002a01eca0b914f00c234fc94c913d08e211cc1788ce5081a522c34b804d0c7658d46994087815a350a030c095056e1a4407584f5010e01843574087812a13d469c82b70a36147414b8d310d3a03ac60e8c1903f6502483a8d331a5e34f4222963120510216226949c80ff041c1904059a3d6517c4338059054e01fc391871f0e2a0c44187830508e644c42388931293208c421284ed0fc60f3431d96190d221ee430882c7168e3372037c4590561016603f872306220164612806f01560a54997808510ce18ea042cc2500fe016403780ab052a1c7c18786cd12621f8a03fc47328ee01fc2dd8c5280ff23643708c4e80d7181c02191b2804f001c075401780164c4c0a08513004e4dc400b9298804f006486b806b1faa0504908851309f200f40c6950d004e021a035c0570031009e272851300063fdc27084e3099a07841e593c5004e030c9c89502804f01ac0138b91172a2e5c5c987eb0491009e1bc8bc717aa2a4c1248027014e1f1c096406b847208ec124403da8ee00f2034c08f19aa024a006c00d1b35018613d9139050a526421580399262104c31d82988033006405980bf00d61094142401981661a4413d82111fbe02bc059869105e2028c04f801900c6095c04e82e7075a02cc348822b0a36147413d938d088a08dc024802300ba41d40f740198166) (ReplayFast.packedGroup 6 0xdc0088251002a01842428009000611240188017081a4d4c00c8d611abe04aca728c028033004400a808e802f000c0c4812b0246022c6af92b31a35005602c8011090a4ce495b85bd22725754022801525ee44840aa805303360484128800103124af400b82db1b05005e00185dd064a358a00ac0030002312c62386e9184d0046002800319d2000467b86ed0dd233ec67a8005211a0242007c08b015d000e00080030382003c4338da6801f000400181c1001e44c46cc400f8002000c05a81c1001e3684008937f1b0500460008003016a07048a7800f1b424ad46258c4901260c840028cf7026a11343208011118e210445d960b008a02ac16d918d00be337c8df8d5304821754a738d288023000c000800f1b4202d40e0960b008a0044a7e8dac80230004001801b0169003e3208001000602d40e08553001e36b414a9417213201ec6c1804708b2004402282db002a231c1fe861d0d9a24c40f140158002000c0028cf7016a003c6d694171b060044022864105b611641ea9099009e007414a807b0a0611348a78c4b189222ec44f918d237e4fdc3418d531a52121404d807e8023000400194770381003e0008003038224c436c8dae8007001400780150006505c0088cf50da233e2008c011001e002c0019417001a112c00a8009002e36a46cf845f0a06524c02280ab07a6057c158812b00c1005e00780110016000ca0b9493008a013420684750da216ec0ec4003802a00440058005000633c46cb801f1af9000e0118017002a003c008800b003231146d48d81000602ec03040198032008c00b800f000200146768cf9052a01ec343827302aa023200cc02700320112013c0110016013458b840d0dca4f9c6c34023802a00440058009000a33cc6bf8d9f003f2c5c01b4017802e0066008800b084a00440614017802200540058045002e0134369840d27ce3cd200bc015000200140a840158022002c8468005002a33ec00b86d319f1005e0028011002a33c467d879f001233cc2818c0b0016003cb1a804507a632a415388d9282e4534676824108b203b42ea85e7160a339a00ac011001658d4022963100990046898800f0002001c04681dd00e9003e0108011015a003a009c49f00890046010800f000a01c40008045285a480a007c025001e1b94024400f8012017400280710042004404f802f001e028c2818135222a0562008c00500e2002402e80210002523c05580b300c204a4a1a88451f864fec051800f926e0082004c09d0031000e14a807b282e02741d1905703c602543654001800601840038009000209b400a886700220014007806d19f1003e00180610012000413680128003000404f800300c2003c00340098006018400380010012027c007c0171aaa11cc43385bb1aa21b646ab4009800601840038009002a0044002910b001200440018061000e219c002808b00d900260018061000e11c4004800f001a007c0118045088a0f4c15388d9000601840038005081a107c013879b00561a2c01c8583013258245d48121025612140388c0b19c6453ca7580b68073000c03080070856007c6cf84730b761b646d2402b888a000c030800519f2368c6c2812b0062160c2818085177e23a4341948c804f000c0308007083e1034004800f001a007c0118045088a001435a86b30baa1a0c0138cf91b463614b198cde804f1ad430586b329ba0a9c004800f003e008c46c8045001a009c0018061000e00146058cf308e6480404c84e109aa479c67140278006018400386b50baa10ac2068009001e007c0118045001a337c45c84732c7616ec6d286d91b3d008e0018061164e001a00fc003003301848f58006801f000c03080070d22005c9c68fa3276e008c15e400980aa000ea2f800b019e517c07a945f0006044400486e100210026a2f800b21160082000c00f000e018400580210002002402285ff24c22eac1cf95b08013003c000800700c202740ef800b07c2002407a813b0535003e4338001836e006400780210016040c013801f008a422c47f80010226047200fc00f004e4304005400f8032098c0078049003e415c0308129005602b4022402b812e1044b1b80a4803f003c0128019003e1a4401582f1014500ae06082b500b9007e007802500921b640584019800a01c40078090802f0a5c00a400f806e001400b8cf5001e004400a86dd19f1003e00b800519ea11cc14b8cf90b76003a00bc01728be006200bd45f002d00660308263025211c4206809723d6367a00bc0610252098c047801108e60a5c2389131081a003404b85bb115a36aa00ac867002a0adc3489499051a44e449885a30b5e0d7401c86ae802b0044043808b051a16f40304013811600460088d5f015e03a40028ce904a2004c4358d61002a415c95b8d69115a011200ac0af01d2004c435801100c20054142841f014d00560088d5f000a33a409a8015089a02bc6b3868b24963584a3a87a911d200c4017919901e6356200ac0e907a60f546ac94931ab5004e07381690055004605780e9227a13d400880a910d5004605780e921fa01846b38d691ac207d42c487c70b5e0042002c017002a004c0448017002a004c00c80051aca007c6af803d008a435c02b80611ac2026466a83151acd004e009801900760a5c9078141001900ee009800501063662009c51f0016))) (q (ReplayFast.packedGroup 5 0x2c00e86870022001c00c804504a2004c016915b108e10941f683eb0086175401380150015009e36b95111aa90076005801104a20024001801d004e04c48ad88451f862e343768d60804f002c00c8045000e000c68d96350615007600c8045000e00740568d2c8047000c68d8007291e0c2a00ec00700320114056800b0d0e0044128915b107e211c2278007003201140098009000636946b4948d084a361c1f683eb03fe010c2ea80331aad002e0038019008a002c0084019804a004412880070012000400c8da11b3234a42818cad022a10342be847480330064011802500390066013801880470044014825122b621147e18cad081a20fc098801908920f4c0038687004644640159475171a52346c3940b1b6100ae00480031ac21bb46d2402380520044128915b108a3f0c03092bb0045006601480110892009412880090032018442988451f8600ac6cb92bb1b3d00ae012801104a2000c01a4019802200c422482510d0e00ac02f883f108622f400c93e3005d00d62ee86e90b6e357a00cc0110892009400494d10032365a017c0030636356a015c02900220094001800502620b840fb40298006346c18580031a3600440478027abaa001a012d131000d008e00480031ac2022c0084021884e01041f6401d800600141014019a91a367a00ac0030069002e000800300463592003c00b0002001c04685b30026002c000800726120232009c013003a000400a90f70119005600a808b003100560028014803b00140108015802a33e4000801d19ed00860058021008a00640008023811600a2010c015001a006424280090002001422280211b5a368c67c803104c2022c046802300be21147e187a70a41008e058800519f200340018131003634aa010c015001a000c0008005003a33dc05a802300420014000801d19ee0944000801d0016001467b8019090a0624045840d26ca0232011c001003a00540068d290d1600140008cf70012368422283d328ea20fc10c40218256006c046401f826a003200ec6d70031006e06c912102aa48ea00cc015090a00240018001000a35846748d651ace1a1422f8019001a007402281350035007600180e900123584281800519d200046b2844f015e4adc21280611806160c47488d5291a50846ad401b8a06117c342844f07a600c40f895730866212445c805f0d4a0fa200cc019081a000c9a980e880331214001849f008a0064030800519d24fdc46188490036128c68d401b800600046b2800508f233a200cc00321fa02ba00bc15500a1005600989310029004e00180010042002c0398012802b00540128001016a000c37680ae802b) (q (ReplayFast.packedGroup 3 0x340088013001200046b08d650a06160c3438273039a356c9d580aa802f006c87f8155026e0144a9d40158022002c003800300021c5c6258c270dda022c62a808d0b82055406c813705ee067a006c025000600140008013001630ec61f800d002a36646af8045002e211c17080110156538c6a68203178200fc99c953b04ee3e3411282eb279d005e0008011002a02ac012800d187e30ec6cc800b00060014a1a82030242005ca9d4015800200946cc80031abe002c003801300420b82005c025000e000c0028019008a002c95b820280170044005844f003201140128003003a007c00a8d1b1a56008c0878d18802b) (ReplayFast.packedGroup 2 0x2c00080b5000602bc02d800100160094051800d011a001403881350012017428180b5089e000c05780070b821ba4024935d290a029405583d500dd003600580050006003c038400b8022000c0058015002e01840458003000e002c00a801700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41191 : (runProg 6 (evenMask 217) (s41191,get4 s41191 0) p41191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h77 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s41191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z4396,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z5946,Z1799,Z1799⟩,⟨Z2580,Z7014,Z2580,Z2580⟩⟩,⟨⟨(R u8 Z356 8),Z3514,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1152 21),Z4700,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2106 121),Z6140,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2699 u120 120),Z7230,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3764,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1374 27),Z5181,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2276,(R (R Z6734 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u56 Z2885 56),Z7643,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u8 Z794 8),Z4124,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1525 30),Z5507,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2438,(R (R Z6852 u4 4) u68 68),Z2438,Z2438⟩,⟨(R u57 Z3106 57),Z7847,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3311 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z4468,Z1026,Z1026⟩,⟨Z1850,(R (R Z5976 u4 4) u68 68),Z1850,Z1850⟩,⟨Z2606,Z7068,Z2606,Z2606⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3575,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1198 u85 85),Z5071,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2155 108),Z6341,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u56 Z2766 56),Z7286,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z671,Z3823,Z671,Z671⟩,⟨(R u91 Z1393 91),Z5357,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2330,(R (R Z6756 u4 4) u68 68),Z2330,Z2330⟩,⟨(R u121 Z2942 121),Z7685,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4188,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z5635,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,(R (R Z6875 u4 4) u68 68),Z2465,Z2465⟩,(R u30 Z3173 30)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u37 Z1908 37),(R (R Z6010 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2647,Z7116,Z2647,Z2647⟩⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,⟨Z1229,Z5101,Z1229,Z1229⟩,⟨(R u108 Z2201 108),Z6570,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2832,Z7452,Z2832,Z2832⟩⟩,⟨⟨(R u77 Z706 77),Z3861,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1425 91),Z5401,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R (R Z6791 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2974 121),Z7765,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z901,Z4264,Z901,Z901⟩,⟨Z1651,Z5708,Z1651,Z1651⟩,⟨Z2481,Z6909,Z2481,Z2481⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3433,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1111,Z4616,Z1111,Z1111⟩,⟨(R u37 Z1973 37),Z6056,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2666 56),Z7168,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3719,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5147,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u56 Z2868 56),Z7504,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z759,Z4056,Z759,Z759⟩,⟨(R u30 Z1506 30),Z5453,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2403,(R (R Z6824 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3052,Z7806,Z3052,Z3052⟩⟩,⟨⟨Z929,Z4328,Z929,Z929⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨Z2556,Z6972,Z2556,Z2556⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3282 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z4416,Z985,Z985⟩,⟨(R Z1814 u103 103),(R (R Z5955 u4 4) u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2584,Z7026,Z2584,Z2584⟩⟩,⟨⟨(R u8 Z363 8),Z3521,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u21 Z1164 21),Z4728,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2126,Z6197,Z2126,Z2126⟩,⟨(R u37 Z2714 37),Z7253,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z610 108),Z3780,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z5205,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),(R (R Z6740 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2925 57),Z7649,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z806,Z4139,Z806,Z806⟩,⟨(R u27 Z1558 27),Z5570,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,(R (R Z6857 u4 4) u68 68),Z2445,Z2445⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3315 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1036 u68 68),Z4484,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1858 108),(R (R Z5990 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2621,Z7077,Z2621,Z2621⟩⟩,⟨⟨Z472,Z3603,Z472,Z472⟩,⟨(R u8 Z1204 8),Z5079,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2160,Z6454,Z2160,Z2160⟩,⟨Z2784,Z7403,Z2784,Z2784⟩⟩,⟨⟨(R u30 Z685 30),Z3830,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1397 27),Z5363,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R Z6761 u4 4) u68 68),Z2341,Z2341⟩,⟨Z2946,Z7743,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z840 1),Z4204,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5673,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R (R Z6879 u4 4) u68 68),Z2469,Z2469⟩,Z3179⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1099 21),Z4556,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1912 37),(R (R Z6018 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u56 Z2652 56),Z7135,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z508,Z3645,Z508,Z508⟩,⟨(R (R Z1250 u72 72) u120 120),Z5115,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2214,Z6614,Z2214,Z2214⟩,⟨(R (R Z2855 u103 103) u120 120),Z7464,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z715,Z3866,Z715,Z715⟩,⟨(R u91 Z1429 91),Z5406,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2376 u102 102),(R (R Z6797 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2979 121),Z7772,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z908,Z4280,Z908,Z908⟩,⟨(R Z1655 u94 94),Z5735,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2511,Z6916,Z2511,Z2511⟩,Z3233⟩⟩,⟨⟨⟨Z300,Z3439,Z300,Z300⟩,⟨(R u30 Z1115 30),Z4640,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z6072,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨Z2677,Z7192,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z558 91),Z3742,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1331,Z5158,Z1331,Z1331⟩,⟨(R u108 Z2264 108),(R (R Z6719 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u56 Z2872 56),Z7523,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u77 Z764 77),Z4072,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u30 Z1510 30),Z5464,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2414,(R (R Z6828 u4 4) u68 68),Z2414,Z2414⟩,⟨(R Z3076 u44 44),Z7810,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z933,Z4344,Z933,Z933⟩,⟨Z1737,Z5814,Z1737,Z1737⟩,⟨Z2561,Z6979,Z2561,Z2561⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1011,Z4432,Z1011,Z1011⟩,⟨Z1821,(R (R Z5959 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2588,Z7032,Z2588,Z2588⟩⟩,⟨⟨(R u8 Z373 8),Z3536,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1182,Z4988,Z1182,Z1182⟩,⟨(R Z2138 u44 44),Z6301,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 Z2729 101),Z7267,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u77 Z648 77),Z3789,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1384 91),Z5317,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R (R Z6745 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2932 121),Z7662,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z815,Z4152,Z815,Z815⟩,⟨(R u27 Z1566 27),Z5598,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,(R (R Z6861 u4 4) u68 68),Z2455,Z2455⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u68 68),Z4504,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1885 37),(R (R Z5997 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2630,Z7087,Z2630,Z2630⟩⟩,⟨⟨Z481,Z3616,Z481,Z481⟩,⟨(R u56 Z1210 56),Z5083,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2168,Z6464,Z2168,Z2168⟩,⟨(R (R Z2802 u102 102) u120 120),Z7426,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z689,Z3837,Z689,Z689⟩,⟨(R u27 Z1401 27),Z5375,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2350,(R (R Z6781 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u57 Z2950 57),Z7747,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4228,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1622 30),Z5678,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u108 Z2473 108),(R (R Z6883 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4580,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1959 37),(R (R Z6024 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2658 56),Z7146,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z512,Z3663,Z512,Z512⟩,⟨Z1254,Z5125,Z1254,Z1254⟩,⟨(R u108 Z2252 108),Z6622,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 Z2860 56),Z7474,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z747 u13 13),Z3875,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5433,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R Z2381 u102 102),(R (R Z6802 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7783,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z918,Z4296,Z918,Z918⟩,⟨Z1659,Z5750,Z1659,Z1659⟩,⟨(R u121 Z2529 121),Z6942,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3241⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3491,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6094,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2687,Z7199,Z2687,Z2687⟩⟩,⟨⟨Z577,Z3747,Z577,Z577⟩,⟨(R Z1355 u94 94),Z5165,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2268 108),(R (R Z6725 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u56 Z2876 56),Z7543,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z770,Z4088,Z770,Z770⟩,⟨(R u30 Z1514 30),Z5472,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2427,(R (R Z6843 u4 4) u68 68),Z2427,Z2427⟩,⟨(R u108 Z3092 108),Z7814,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u27 Z941 27),Z4364,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1762,Z5851,Z1762,Z1762⟩,⟨Z2568,Z6997,Z2568,Z2568⟩,(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u4 4),Z4448,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1845,(R (R Z5970 u4 4) u68 68),Z1845,Z1845⟩,⟨Z2592,Z7045,Z2592,Z2592⟩⟩,⟨⟨(R Z429 u13 13),Z3564,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1194,Z5065,Z1194,Z1194⟩,⟨Z2148,Z6319,Z2148,Z2148⟩,⟨(R u101 Z2740 101),Z7279,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3813,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1389 91),Z5342,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z6750 u4 4) u68 68),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2936 121),Z7674,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4172,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),Z5608,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2461 u44 44),(R (R Z6871 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4520,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6005 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2642,Z7112,Z2642,Z2642⟩⟩,⟨⟨Z488,Z3632,Z488,Z488⟩,⟨(R u56 Z1219 56),Z5090,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2193 u44 44),Z6540,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u56 Z2808 56),Z7444,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u77 Z699 77),Z3854,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1421 91),Z5380,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2354,(R (R Z6787 u4 4) u68 68),Z2354,Z2354⟩,⟨(R u57 Z2954 57),Z7759,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z894,Z4248,Z894,Z894⟩,⟨Z1641,Z5692,Z1641,Z1641⟩,⟨Z2477,Z6895,Z2477,Z2477⟩,Z3205⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3415,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1107,Z4596,Z1107,Z1107⟩,⟨(R u37 Z1969 37),Z6032,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2662,Z7151,Z2662,Z2662⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5136,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2256 108),Z6692,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u56 Z2864 56),Z7480,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u77 Z754 77),Z3884,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1502 30),Z5442,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2392,(R (R Z6819 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7792,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z924,Z4316,Z924,Z924⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5758,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2547,Z6949,Z2547,Z2547⟩,Z3251⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3508,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4676,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u57 Z2070 57),Z6122,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2694 u120 120),Z7207,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3753,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z5176,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2272 108),(R (R Z6729 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u56 Z2880 56),Z7558,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u8 Z785 8),Z4104,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1519 30),Z5493,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2433 u103 103),(R (R Z6847 u4 4) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u108 Z3097 108),Z7839,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z967 91),Z4380,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z5872,Z1786,Z1786⟩,⟨Z2574,Z7008,Z2574,Z2574⟩,(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3278 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z4400,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z5950,Z1801,Z1801⟩,⟨Z2581,Z7015,Z2581,Z2581⟩⟩,⟨⟨(R u8 Z357 8),Z3515,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1161 21),Z4704,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2112,Z6168,Z2112,Z2112⟩,⟨Z2700,Z7232,Z2700,Z2700⟩⟩,⟨⟨Z603,Z3774,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5184,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R (R Z6736 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2915 57),Z7644,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4128,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1526 30),Z5508,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2439,(R (R Z6853 u4 4) u68 68),Z2439,Z2439⟩,⟨(R u57 Z3110 57),Z7849,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3312 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z4472,Z1028,Z1028⟩,⟨(R u108 Z1852 108),(R (R Z5981 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2616,Z7070,Z2616,Z2616⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3577,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1199,Z5072,Z1199,Z1199⟩,⟨(R u108 Z2156 108),Z6362,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u56 Z2768 56),Z7288,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨Z2335,(R (R Z6758 u4 4) u68 68),Z2335,Z2335⟩,⟨(R u121 Z2943 121),Z7737,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4192,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),Z5637,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2466 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2466 108),(R u108 Z2466 108)⟩,(R u30 Z3174 30)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1096 21),Z4544,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1909 37),(R (R Z6012 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u56 Z2648 56),Z7129,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z504,Z3641,Z504,Z504⟩,⟨Z1232,Z5109,Z1232,Z1232⟩,⟨(R u108 Z2203 108),Z6605,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2845,Z7460,Z2845,Z2845⟩⟩,⟨⟨Z708,Z3862,Z708,Z708⟩,⟨(R u91 Z1426 91),Z5402,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R (R Z6792 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u121 Z2976 121),Z7766,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z904,Z4268,Z904,Z904⟩,⟨Z1652,Z5710,Z1652,Z1652⟩,⟨Z2485,Z6911,Z2485,Z2485⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3434,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1112 30),Z4620,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1974 37),Z6062,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2667,Z7170,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z554 91),Z3721,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z5150,Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u56 Z2869 56),Z7506,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,⟨(R u30 Z1507 30),Z5454,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2404,(R (R Z6825 u4 4) u68 68),Z2404,Z2404⟩,⟨(R Z3073 u44 44),Z7807,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z930,Z4332,Z930,Z930⟩,⟨Z1726,Z5780,Z1726,Z1726⟩,⟨Z2557,Z6973,Z2557,Z2557⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z4420,Z989,Z989⟩,⟨(R Z1817 u103 103),(R (R Z5956 u4 4) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2585,Z7027,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z367 8),Z3522,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1173,Z4732,Z1173,Z1173⟩,⟨Z2134,Z6201,Z2134,Z2134⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7255,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z612 u68 68),Z3784,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1381 91),Z5221,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R (R Z6742 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2929 57),Z7650,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z807,Z4140,Z807,Z807⟩,⟨(R u27 Z1559 27),Z5571,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,(R (R Z6858 u4 4) u68 68),Z2449,Z2449⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z35,(R Z3316 u120 120),Z35,Z35⟩,⟨Z1037,Z4488,Z1037,Z1037⟩,⟨(R u108 Z1861 108),(R (R Z5992 u4 4) u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2623,Z7078,Z2623,Z2623⟩⟩,⟨⟨Z475,Z3604,Z475,Z475⟩,⟨(R u8 Z1207 8),Z5080,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2161,Z6456,Z2161,Z2161⟩,⟨Z2788,Z7408,Z2788,Z2788⟩⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,⟨(R u27 Z1398 27),Z5366,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z6762 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u57 Z2947 57),Z7744,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4208,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨Z2470,(R (R Z6880 u4 4) u68 68),Z2470,Z2470⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4564,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1913 37),(R (R Z6020 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2653 56),Z7137,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z509,Z3649,Z509,Z509⟩,⟨(R (R Z1251 u72 72) u120 120),Z5116,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2222,Z6616,Z2222,Z2222⟩,⟨(R (R Z2856 u103 103) u120 120),Z7465,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z723 u94 94),Z3868,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1430 91),Z5409,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2377 u102 102),(R (R Z6798 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2980 121),Z7773,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z909,Z4284,Z909,Z909⟩,⟨(R Z1656 u94 94),Z5736,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2516 121),Z6937,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3234⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3465,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1133,Z4644,Z1133,Z1133⟩,⟨(R u56 (R u8 Z2031 8) 56),Z6080,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨Z2681,Z7194,Z2681,Z2681⟩⟩,⟨⟨Z560,Z3743,Z560,Z560⟩,⟨Z1347,Z5159,Z1347,Z1347⟩,⟨(R u108 Z2265 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u56 Z2873 56),Z7540,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u77 Z765 77),Z4076,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u30 Z1511 30),Z5466,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2418,(R (R Z6839 u4 4) u68 68),Z2418,Z2418⟩,⟨(R Z3077 u44 44),Z7811,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z934,Z4348,Z934,Z934⟩,⟨(R Z1759 u102 102),Z5838,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2562,Z6980,Z2562,Z2562⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1012 u4 4),Z4436,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1824,(R (R Z5960 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2589,Z7035,Z2589,Z2589⟩⟩,⟨⟨Z406,Z3538,Z406,Z406⟩,⟨Z1183,Z5010,Z1183,Z1183⟩,⟨(R Z2140 u44 44),Z6304,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u101 Z2732 101),Z7268,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u77 Z656 77),Z3792,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1385 91),Z5322,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R Z6746 u4 4) u68 68),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z2933 121),Z7663,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z816,Z4156,Z816,Z816⟩,⟨(R u27 Z1571 27),Z5605,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2456 u44 44),(R (R Z6862 u4 4) u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u68 68),Z4508,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z5998 u4 4) u68 68),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2632,Z7108,Z2632,Z2632⟩⟩,⟨⟨Z482,Z3618,Z482,Z482⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5085,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2170,Z6480,Z2170,Z2170⟩,⟨(R (R Z2803 u102 102) u120 120),Z7430,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z690 30),Z3839,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1402 27),Z5376,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2351,(R (R Z6783 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u57 Z2951 57),Z7755,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4232,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1626,Z5688,Z1626,Z1626⟩,⟨(R u108 Z2474 108),Z6891,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3408,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4584,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1960 37),(R (R Z6026 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2659 56),Z7148,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3665,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5126,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),Z6624,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 Z2861 56),Z7475,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u77 Z751 77),Z3880,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5434,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2382,(R (R Z6803 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7787,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z920,Z4304,Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5751,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,Z6943,Z2537,Z2537⟩,Z3245⟩⟩,⟨⟨⟨Z343,Z3493,Z343,Z343⟩,⟨(R (R Z1142 u85 85) u94 94),Z4664,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6096,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2688,Z7200,Z2688,Z2688⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3749,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1356 u94 94),Z5171,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2269 108),(R (R Z6726 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u56 Z2877 56),Z7544,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,⟨(R u30 Z1515 30),Z5479,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2429 u103 103),(R (R Z6844 u4 4) u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u108 Z3094 108),Z7815,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u27 Z945 27),Z4368,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1763 u102 102),Z5852,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2570,Z7000,Z2570,Z2570⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,Z4452,Z1016,Z1016⟩,⟨(R u108 Z1846 108),(R (R Z5971 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2593,Z7047,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z434 65),Z3568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z5066,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2150,Z6320,Z2150,Z2150⟩,⟨(R Z2748 u85 85),Z7280,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z3814,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1390 91),Z5345,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z6752 u4 4) u68 68),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2938 121),Z7676,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4180,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),Z5610,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4524,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6006 u4 4) u68 68),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2644,Z7113,Z2644,Z2644⟩⟩,⟨⟨Z497,Z3633,Z497,Z497⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5091,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R Z2194 u44 44),Z6556,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u56 Z2811 56),Z7445,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u77 Z701 77),Z3858,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1422 91),Z5383,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2355,(R (R Z6788 u4 4) u68 68),Z2355,Z2355⟩,⟨(R u57 Z2955 57),Z7761,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z896,Z4252,Z896,Z896⟩,⟨Z1642,Z5695,Z1642,Z1642⟩,⟨(R u108 Z2478 108),Z6898,(R u108 Z2478 108),(R u108 Z2478 108)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨Z247,Z3417,Z247,Z247⟩,⟨Z1108,Z4600,Z1108,Z1108⟩,⟨(R u37 Z1970 37),Z6044,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2663,Z7159,Z2663,Z2663⟩⟩,⟨⟨Z534,Z3707,Z534,Z534⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5138,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),Z6696,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u56 Z2865 56),Z7482,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z755,Z3885,Z755,Z755⟩,⟨(R u30 Z1503 30),Z5443,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2395,(R (R Z6820 u4 4) u68 68),Z2395,Z2395⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7803,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z925,Z4319,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5769,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2551,Z6951,Z2551,Z2551⟩,Z3252⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3509,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1147 u94 94),Z4684,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u121 Z2093 121),Z6124,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2695 u120 120),Z7210,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3756,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1367 27),Z5177,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2273 108),(R (R Z6730 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u56 Z2881 56),Z7559,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u8 Z786 8),Z4112,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1520 30),Z5494,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2434 u103 103),(R (R Z6848 u4 4) u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u108 Z3098 108),Z7841,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u91 Z970 91),Z4384,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,(R (R Z5874 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2577,Z7010,Z2577,Z2577⟩,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3279 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z4404,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u103 103),(R (R Z5953 u4 4) u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2582,Z7023,Z2582,Z2582⟩⟩,⟨⟨(R u8 Z361 8),Z3517,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1162 21),Z4708,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2117,Z6173,Z2117,Z2117⟩,⟨(R u37 Z2703 37),Z7249,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z604 108),Z3775,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),Z5190,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2281 37),(R (R Z6738 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2918 57),Z7646,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4132,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1553,Z5567,Z1553,Z1553⟩,⟨Z2443,(R (R Z6854 u4 4) u68 68),Z2443,Z2443⟩,⟨(R u57 Z3118 57),Z7850,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3313,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z4476,Z1030,Z1030⟩,⟨(R u108 Z1855 108),(R (R Z5982 u4 4) u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2618,Z7072,Z2618,Z2618⟩⟩,⟨⟨Z459,Z3579,Z459,Z459⟩,⟨(R Z1200 u85 85),Z5075,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2157 108),Z6370,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2771,Z7289,Z2771,Z2771⟩⟩,⟨⟨(R u30 Z683 30),Z3828,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1395 27),Z5360,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,(R (R Z6759 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u121 Z2944 121),Z7739,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z830,Z4196,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5661,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3376,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4548,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1910 37),(R (R Z6014 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2649,Z7131,Z2649,Z2649⟩⟩,⟨⟨Z506,Z3642,Z506,Z506⟩,⟨Z1238,Z5112,Z1238,Z1238⟩,⟨(R u108 Z2205 108),Z6606,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2850,Z7462,Z2850,Z2850⟩⟩,⟨⟨Z710,Z3863,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5403,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R (R Z6794 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u121 Z2977 121),Z7767,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z905,Z4272,Z905,Z905⟩,⟨(R Z1653 u94 94),Z5712,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2490 57),Z6913,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3211⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3436,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1113 30),Z4624,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2011,Z6066,Z2011,Z2011⟩,⟨Z2675,Z7188,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z555 91),Z3722,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1321,Z5154,Z1321,Z1321⟩,⟨(R u108 Z2262 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u56 Z2870 56),Z7509,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u77 Z761 77),Z4064,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1508 30),Z5462,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2406,(R (R Z6826 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3074,Z7808,Z3074,Z3074⟩⟩,⟨⟨Z931,Z4336,Z931,Z931⟩,⟨Z1734,Z5800,Z1734,Z1734⟩,⟨Z2558,Z6974,Z2558,Z2558⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z3284 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1002,Z4424,Z1002,Z1002⟩,⟨Z1818,(R (R Z5957 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2586,Z7030,Z2586,Z2586⟩⟩,⟨⟨(R u8 Z368 8),Z3524,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1180,Z4905,Z1180,Z1180⟩,⟨Z2135,Z6225,Z2135,Z2135⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7263,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u77 Z645 77),Z3786,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1382 91),Z5297,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),(R (R Z6743 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2930 121),Z7652,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z809,Z4144,Z809,Z809⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2450,(R (R Z6859 u4 4) u68 68),Z2450,Z2450⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u68 68),Z4492,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1867 u68 68),(R (R Z5994 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2626,Z7081,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨(R u56 Z1208 56),Z5081,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2162,Z6461,Z2162,Z2162⟩,⟨Z2797,Z7410,Z2797,Z2797⟩⟩,⟨⟨(R u30 Z687 30),Z3833,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1399 27),Z5371,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R (R Z6763 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u57 Z2948 57),Z7745,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4212,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u30 Z1620 30),Z5675,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2471,(R (R Z6881 u4 4) u68 68),Z2471,Z2471⟩,Z3187⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1101 21),Z4568,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1914 37),(R (R Z6021 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u56 Z2654 56),Z7140,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z510,Z3658,Z510,Z510⟩,⟨(R (R Z1252 u72 72) u120 120),Z5117,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2250 108),Z6618,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7466,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z724,Z3873,Z724,Z724⟩,⟨Z1446,Z5431,Z1446,Z1446⟩,⟨(R Z2379 u102 102),(R (R Z6800 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2981 121),Z7774,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z913,Z4288,Z913,Z913⟩,⟨Z1657,Z5737,Z1657,Z1657⟩,⟨(R u121 Z2519 121),Z6938,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3239⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3488,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1134,Z4648,Z1134,Z1134⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6086,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2682,Z7196,Z2682,Z2682⟩⟩,⟨⟨Z565,Z3745,Z565,Z565⟩,⟨Z1353,Z5162,Z1353,Z1353⟩,⟨(R u108 Z2266 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u56 Z2874 56),Z7541,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u77 Z766 77),Z4080,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1512 30),Z5468,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2420,(R (R Z6840 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3089,Z7812,Z3089,Z3089⟩⟩,⟨⟨Z935,Z4352,Z935,Z935⟩,⟨(R Z1760 u102 102),Z5841,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2563,Z6993,Z2563,Z2563⟩,(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1013 u4 4),Z4440,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1830,(R (R Z5962 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2590,Z7038,Z2590,Z2590⟩⟩,⟨⟨(R u1 Z408 1),Z3539,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,Z5019,Z1184,Z1184⟩,⟨(R u108 Z2144 108),Z6317,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u101 Z2734 101),Z7270,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u77 Z660 77),Z3810,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1387 91),Z5324,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R (R Z6747 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2934 121),Z7664,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z819,Z4164,Z819,Z819⟩,⟨(R u27 Z1572 27),Z5606,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2457 u44 44),(R (R Z6869 u4 4) u68 68),(R Z2457 u44 44),(R Z2457 u44 44)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),Z4512,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),(R (R Z5999 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2639,Z7109,Z2639,Z2639⟩⟩,⟨⟨Z484,Z3619,Z484,Z484⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5086,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2188,Z6538,Z2188,Z2188⟩,⟨(R (R Z2805 u102 102) u120 120),Z7431,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z691 30),Z3840,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1403 27),Z5377,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2352,(R (R Z6784 u4 4) u68 68),Z2352,Z2352⟩,⟨(R u57 Z2952 57),Z7756,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4236,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z5690,Z1631,Z1631⟩,⟨Z2475,Z6892,Z2475,Z2475⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1105 21),Z4588,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1961 37),(R (R Z6028 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2660 56),Z7149,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3666,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),Z6628,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2862 56),Z7477,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u77 Z752 77),Z3881,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5440,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2388,(R (R Z6804 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7789,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z921,Z4308,Z921,Z921⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5752,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,Z6944,Z2541,Z2541⟩,Z3246⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3495,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4668,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6100,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2689,Z7201,Z2689,Z2689⟩⟩,⟨⟨(R Z588 u44 44),Z3750,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1358 u94 94),Z5172,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z6727 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u56 Z2878 56),Z7545,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z777,Z4096,Z777,Z777⟩,⟨(R u30 Z1517 30),Z5487,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2430 u103 103),(R (R Z6845 u4 4) u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u108 Z3095 108),Z7817,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u27 Z954 27),Z4372,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨Z2571,Z7001,Z2571,Z2571⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4460,Z1019,Z1019⟩,⟨Z1847,(R (R Z5972 u4 4) u68 68),Z1847,Z1847⟩,⟨Z2594,Z7049,Z2594,Z2594⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3572,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1196 u85 85),Z5067,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2152,Z6325,Z2152,Z2152⟩,⟨Z2753,Z7282,Z2753,Z2753⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3816,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1391 91),Z5354,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z6754 u4 4) u68 68),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2939 121),Z7682,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z826,Z4183,Z826,Z826⟩,⟨(R u91 Z1586 91),Z5612,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,(R (R Z6873 u4 4) u68 68),Z2463,Z2463⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3341,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4528,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1906 37),(R (R Z6007 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2645,Z7114,Z2645,Z2645⟩⟩,⟨⟨Z498,Z3635,Z498,Z498⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5093,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u108 Z2197 108),Z6560,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u56 Z2813 56),Z7447,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u77 Z702 77),Z3859,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,(R (R Z6789 u4 4) u68 68),Z2358,Z2358⟩,⟨(R u57 Z2956 57),Z7762,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z897,Z4256,Z897,Z897⟩,⟨Z1649,Z5699,Z1649,Z1649⟩,⟨(R u108 Z2479 108),Z6902,(R u108 Z2479 108),(R u108 Z2479 108)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3425,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1109 30),Z4604,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1971 37),Z6046,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2664 56),Z7162,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3715,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5145,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),Z6698,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u56 Z2866 56),Z7487,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z757,Z3886,Z757,Z757⟩,⟨(R u30 Z1504 30),Z5444,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2398,(R (R Z6821 u4 4) u68 68),Z2398,Z2398⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7804,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z926,Z4320,Z926,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5772,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2553,Z6956,Z2553,Z2553⟩,Z3257⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z3510,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6130,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2696 u120 120),Z7214,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z592,Z3762,Z592,Z592⟩,⟨(R u27 Z1368 27),Z5178,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2274 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u56 Z2882 56),Z7563,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u8 Z788 8),Z4116,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1521 30),Z5496,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2435,(R (R Z6850 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3100,Z7844,Z3100,Z3100⟩⟩,⟨⟨(R u91 Z971 91),Z4388,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z5894,Z1788,Z1788⟩,⟨Z2578,Z7012,Z2578,Z2578⟩,(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3281 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z4412,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u103 103),(R (R Z5954 u4 4) u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2583,Z7024,Z2583,Z2583⟩⟩,⟨⟨(R u8 Z362 8),Z3519,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u21 Z1163 21),Z4724,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2122,Z6185,Z2122,Z2122⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7251,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u108 Z607 108),Z3776,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),Z5192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),(R (R Z6739 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2923 57),Z7648,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z804,Z4136,Z804,Z804⟩,⟨(R u27 Z1554 27),Z5569,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2444,(R (R Z6855 u4 4) u68 68),Z2444,Z2444⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3314 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1033,Z4480,Z1033,Z1033⟩,⟨Z1856,(R (R Z5984 u4 4) u68 68),Z1856,Z1856⟩,⟨Z2619,Z7076,Z2619,Z2619⟩⟩,⟨⟨Z471,Z3602,Z471,Z471⟩,⟨Z1201,Z5078,Z1201,Z1201⟩,⟨(R u108 Z2158 108),Z6372,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2778,Z7291,Z2778,Z2778⟩⟩,⟨⟨Z684,Z3829,Z684,Z684⟩,⟨(R u27 Z1396 27),Z5361,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2340,(R (R Z6760 u4 4) u68 68),Z2340,Z2340⟩,⟨(R u121 Z2945 121),Z7742,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4200,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),Z5665,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),(R (R Z6878 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R u21 Z1098 21),Z4552,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1911 37),(R (R Z6016 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2651,Z7133,Z2651,Z2651⟩⟩,⟨⟨Z507,Z3644,Z507,Z507⟩,⟨(R Z1249 u120 120),Z5113,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2207,Z6610,Z2207,Z2207⟩,⟨(R (R Z2853 u103 103) u120 120),Z7463,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z712,Z3864,Z712,Z712⟩,⟨(R u91 Z1428 91),Z5405,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,(R (R Z6796 u4 4) u68 68),Z2374,Z2374⟩,⟨(R u121 Z2978 121),Z7771,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z906,Z4276,Z906,Z906⟩,⟨(R Z1654 u94 94),Z5715,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2493 57),Z6915,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3219⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3437,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1114,Z4628,Z1114,Z1114⟩,⟨(R u56 (R u8 Z2027 8) 56),Z6070,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨Z2676,Z7190,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z557 91),Z3724,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1324 30),Z5155,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2263 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u56 Z2871 56),Z7510,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u77 Z763 77),Z4068,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1509 30),Z5463,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2411,(R (R Z6827 u4 4) u68 68),Z2411,Z2411⟩,⟨(R Z3075 u44 44),Z7809,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z932,Z4343,Z932,Z932⟩,⟨Z1735,Z5805,Z1735,Z1735⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1010 u4 4),Z4428,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1819,(R (R Z5958 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2587,Z7031,Z2587,Z2587⟩⟩,⟨⟨(R u8 Z369 8),Z3525,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1181,Z4914,Z1181,Z1181⟩,⟨Z2136,Z6293,Z2136,Z2136⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7266,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u77 Z647 77),Z3787,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1383 91),Z5315,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R (R Z6744 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2931 121),Z7661,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z813,Z4148,Z813,Z813⟩,⟨(R u27 Z1564 27),Z5596,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2451,(R (R Z6860 u4 4) u68 68),Z2451,Z2451⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u68 68),Z4496,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1875 37),(R (R Z5996 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2627,Z7083,Z2627,Z2627⟩⟩,⟨⟨Z480,Z3614,Z480,Z480⟩,⟨(R u8 Z1209 8),Z5082,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2163,Z6462,Z2163,Z2163⟩,⟨(R (R Z2800 u102 102) u120 120),Z7424,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z688 30),Z3835,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1400 27),Z5373,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R Z6779 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u57 Z2949 57),Z7746,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4220,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1621 30),Z5677,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u108 Z2472 108),(R (R Z6882 u4 4) u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1102 21),Z4572,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1915 37),(R (R Z6022 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2656,Z7144,Z2656,Z2656⟩⟩,⟨⟨Z511,Z3661,Z511,Z511⟩,⟨(R (R Z1253 u72 72) u120 120),Z5120,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2251 108),Z6621,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2858 u103 103),Z7467,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z733,Z3874,Z733,Z733⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R Z2380 u102 102),(R (R Z6801 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2982 121),Z7775,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z914,Z4292,Z914,Z914⟩,⟨(R Z1658 u94 94),Z5741,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2525 121),Z6940,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3240⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3489,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1137,Z4652,Z1137,Z1137⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6088,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2683,Z7198,Z2683,Z2683⟩⟩,⟨⟨Z566,Z3746,Z566,Z566⟩,⟨(R Z1354 u94 94),Z5163,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2267 108),(R (R Z6723 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u56 Z2875 56),Z7542,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z768,Z4084,Z768,Z768⟩,⟨(R u30 Z1513 30),Z5470,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2424,(R (R Z6842 u4 4) u68 68),Z2424,Z2424⟩,⟨(R u108 Z3090 108),Z7813,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z936,Z4360,Z936,Z936⟩,⟨(R Z1761 u102 102),Z5850,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2565,Z6995,Z2565,Z2565⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u4 4),Z4444,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z5969 u4 4) u68 68),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2591,Z7041,Z2591,Z2591⟩⟩,⟨⟨(R u1 Z415 1),Z3543,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z5041,Z1193,Z1193⟩,⟨(R u108 Z2145 108),Z6318,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u101 Z2738 101),Z7271,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3811,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1388 91),Z5328,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R (R Z6749 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2935 121),Z7665,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z822,Z4168,Z822,Z822⟩,⟨(R u91 Z1580 91),Z5607,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),(R (R Z6870 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1057 21),Z4516,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1899 101),(R (R Z6000 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2641,Z7110,Z2641,Z2641⟩⟩,⟨⟨Z485,Z3620,Z485,Z485⟩,⟨(R u8 Z1218 8),Z5089,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2191 u44 44),Z6539,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2806,Z7432,Z2806,Z2806⟩⟩,⟨⟨(R u77 Z698 77),Z3841,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1404 27),Z5379,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2353,(R (R Z6785 u4 4) u68 68),Z2353,Z2353⟩,⟨(R u57 Z2953 57),Z7758,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z883,Z4244,Z883,Z883⟩,⟨Z1640,Z5691,Z1640,Z1640⟩,⟨Z2476,Z6893,Z2476,Z2476⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1106 30),Z4592,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1962 37),Z6030,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2661,Z7150,Z2661,Z2661⟩⟩,⟨⟨(R u27 Z528 27),Z3668,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5129,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2255 108),Z6660,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u56 Z2863 56),Z7478,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u77 Z753 77),Z3883,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1501 30),Z5441,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2389,(R (R Z6805 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7791,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5756,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2545,Z6947,Z2545,Z2545⟩,Z3247⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3496,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4672,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u57 Z2067 57),Z6110,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2693,Z7205,Z2693,Z2693⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3752,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z5175,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2271 108),(R (R Z6728 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u56 Z2879 56),Z7556,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u8 Z782 8),Z4100,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1518 30),Z5491,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2432 u103 103),(R (R Z6846 u4 4) u68 68),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3096,Z7836,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z964 91),Z4376,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z5860,Z1773,Z1773⟩,⟨Z2573,Z7005,Z2573,Z2573⟩,(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3309,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4464,Z1022,Z1022⟩,⟨(R u108 Z1849 108),(R (R Z5974 u4 4) u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2600,Z7052,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1197 u85 85),Z5070,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2154 108),Z6328,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u56 Z2764 56),Z7284,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3817,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1392 91),Z5356,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,(R (R Z6755 u4 4) u68 68),Z2329,Z2329⟩,⟨(R u121 Z2941 121),Z7683,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4184,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z5633,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,(R (R Z6874 u4 4) u68 68),Z2464,Z2464⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4532,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1907 37),(R (R Z6008 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2646,Z7115,Z2646,Z2646⟩⟩,⟨⟨Z499,Z3637,Z499,Z499⟩,⟨Z1228,Z5100,Z1228,Z1228⟩,⟨(R u108 Z2198 108),Z6564,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u56 Z2815 56),Z7450,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u77 Z704 77),Z3860,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1424 91),Z5397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,(R (R Z6790 u4 4) u68 68),Z2361,Z2361⟩,⟨(R u121 Z2973 121),Z7764,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z898,Z4260,Z898,Z898⟩,⟨Z1650,Z5705,Z1650,Z1650⟩,⟨(R u108 Z2480 108),Z6905,(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3432,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u30 Z1110 30),Z4612,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1972 37),Z6054,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2665 56),Z7165,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3716,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5146,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),Z6700,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u56 Z2867 56),Z7502,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z758,Z4052,Z758,Z758⟩,⟨(R u30 Z1505 30),Z5452,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2401,(R (R Z6823 u4 4) u68 68),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7805,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z927,Z4324,Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5774,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2554,Z6957,Z2554,Z2554⟩,Z3258⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3512,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1151 21),Z4692,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2102 121),Z6138,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2698 u120 120),Z7228,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3763,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1371 27),Z5180,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2275 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u56 Z2884 56),Z7565,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u8 Z791 8),Z4120,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1524 30),Z5500,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2437,(R (R Z6851 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3105,Z7845,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z973 91),Z4392,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1791,Z5938,Z1791,Z1791⟩,⟨Z2579,Z7013,Z2579,Z2579⟩,Z3276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41191 ok41191)
