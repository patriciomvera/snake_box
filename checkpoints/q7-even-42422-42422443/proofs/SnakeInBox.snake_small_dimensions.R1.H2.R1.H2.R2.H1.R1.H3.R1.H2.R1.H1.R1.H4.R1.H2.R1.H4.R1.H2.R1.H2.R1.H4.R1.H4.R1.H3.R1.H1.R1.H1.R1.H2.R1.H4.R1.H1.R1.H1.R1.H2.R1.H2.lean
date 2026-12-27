import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s17751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140749300564016) (lf 57349) (lf 57349)) (lf 1532083) (lf 140752589668572) (lf 3383707)) (node (lf 7600770206283894702214) (lf 139100906021021) (lf 9372026984762097385646) (lf 1144046259633373248)) (node (lf 51129237069837) (lf 1925327) (lf 141304224653501) (lf 8781289765007005958152)) (node (lf 97318121824421) (lf 123159665344664) (lf 3178773) (lf 990868890010124300))) (node (node (node (lf 1335443) (lf 17180917840) (lf 1335443) (lf 1335443)) (lf 1515687) (lf 1892455) (lf 1008898685172187176)) (node (lf 10403094675) (lf 17114341567) (lf 2056419) (lf 135799081926668)) (node (lf 8117414155484147122316) (lf 5302181903) (lf 141304358887647) (lf 122054918258696)) (node (lf 3288703013) (lf 14698569883) (lf 3309867) (lf 122055320911886))) (node (node (node (lf 13355786375) (lf 999895880608383024) (lf 13355786375) (lf 13355786375)) (lf 12953526453) (lf 893035) (lf 1008892084880769052)) (node (lf 14429659287) (lf 141300197728441) (lf 974951) (lf 1466448)) (node (lf 11208532131) (lf 14698569875) (lf 141304359002361) (lf 8191345235418162102280)) (node (lf 33538124849165) (lf 123709890928845) (lf 3293515) (lf 129752305074196))) (node (node (lf 1155085) (lf 35738222026805) (lf 1080994218402152652) (lf 1117024660258488360)) (node (lf 10404224882845128286226) (lf 126458200121478) (lf 17114816699) (lf 5239505895649074839560)) (node (lf 125356406538405) (lf 14967038163) (lf 3318163) (lf 103363488743436)) (node (lf 855780697969049742) (lf 122610245099679) (lf 3178861) (lf 140747824168986)))) (node (node (node (node (lf 155655) (lf 122058407919676) (lf 155655) (lf 155655)) (lf 103916265447589) (lf 15772475619) (lf 9664225324)) (node (lf 79724190736521) (lf 864795044787683484) (lf 141303419363505) (lf 1117024664419237990)) (node (lf 51131384569877) (lf 1941709) (lf 139104127525053) (lf 8707529810309797806088)) (node (lf 97318121808009) (lf 136354475966616) (lf 3162395) (lf 1152998479011381260))) (node (node (node (lf 2483101701) (lf 140752253354076) (lf 2483101701) (lf 2483101701)) (lf 1466535) (lf 1108016365720846502) (lf 131956428898400)) (node (lf 14161240211) (lf 12819226783) (lf 1859763) (lf 12013748250)) (node (lf 52231030431759) (lf 14966972615) (lf 9445881521099734106334) (lf 6936714436824497684488)) (node (lf 4094009381) (lf 68725987057755) (lf 3244337) (lf 8191246159524894654478))) (node (node (node (lf 13355901063) (lf 999907975236288582) (lf 13355901063) (lf 13355901063)) (lf 12416524441) (lf 16846266603) (lf 8264952078723155656732)) (node (lf 14429708439) (lf 1153027620231151792) (lf 2023639) (lf 14765416540)) (node (lf 88253503491431971867082756) (lf 1745107) (lf 141304358772929) (lf 8707863076682223829000)) (node (lf 1433647) (lf 8265136760400524181660) (lf 3293521) (lf 1071938082557263892))) (node (node (lf 1206988891270258692) (lf 33539064504349) (lf 13503584176538450182222) (lf 864793387331960876)) (node (lf 10404369013426501148690) (lf 663561) (lf 2072701) (lf 8117197971152999383048)) (node (lf 15503532199) (lf 14967038103) (lf 3178765) (lf 122055186694156)) (node (lf 1450033) (lf 9371954918371161194654) (lf 3342701) (lf 11006509092)))) (node (node (node (node (lf 548883) (lf 122059079008326) (lf 548883) (lf 548883)) (lf 134702859460757) (lf 1876069) (lf 92368305225768)) (node (lf 79724123619464) (lf 1135011022429913244) (lf 132507124990128) (lf 806222407751811080)) (node (lf 121506572230805) (lf 15906480269) (lf 9445872513899808129212) (lf 8191047997842755108872)) (node (lf 792726454291169416) (lf 6376087579) (lf 3326235) (lf 8781650055176219508748))) (node (node (node (lf 1105927) (lf 130857722298476) (lf 1105927) (lf 1105927)) (lf 2023615) (lf 843817) (lf 1080987066072563736)) (node (lf 83418980840616371454885892) (lf 1581121) (lf 16712114405) (lf 12013830180)) (node (lf 122606218043535) (lf 14966972559) (lf 2105473) (lf 8781388844198808289288)) (node (lf 7315365933) (lf 68725718556701) (lf 3424567) (lf 693635711844433940))) (node (node (node (lf 9740061028098481635332) (lf 8781650087062056714310) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4094124059) (lf 68726792478765) (lf 1080969474154692636)) (node (lf 84122774184073) (lf 1736908) (lf 2056315) (lf 16577708126)) (node (lf 88255274414894044227608580) (lf 1810645) (lf 141303956250849) (lf 639588118269378572)) (node (lf 7449468943) (lf 69825498701855) (lf 3277149) (lf 96767358402586))) (node (node (lf 1171471) (lf 35738221977629) (lf 140203907735783) (lf 1080969475362652206)) (node (lf 8043492070650799079562) (lf 876611) (lf 141304224768189) (lf 78074452492296)) (node (lf 15503581351) (lf 15101255893) (lf 3293453) (lf 738667310071709708)) (node (lf 1369129474381430828) (lf 1843297) (lf 3309935) (lf 130852890460196)))) (node (node (node (node (lf 1204359) (lf 14764703824) (lf 1204359) (lf 1204359)) (lf 9002857884217955877012) (lf 16443613413) (lf 1008892088102420508)) (node (lf 96766755176584) (lf 8523341855) (lf 2056437) (lf 16577003528)) (node (lf 121508719730829) (lf 7449747535) (lf 115457138711704186634747966) (lf 103363220307976)) (node (lf 1342104577880981538) (lf 14832853147) (lf 3309861) (lf 103363622961166))) (node (node (node (lf 4764852231) (lf 8707655926492527198244) (lf 4764852231) (lf 4764852231)) (lf 9076653869361316282518) (lf 1621361843396968488) (lf 1080956280014962716)) (node (lf 954862087250813074) (lf 106115691421873) (lf 16443547829) (lf 13288128563)) (node (lf 999903581552459918) (lf 14698586323) (lf 70927023808577) (lf 8191201120230085984264)) (node (lf 59926672416805) (lf 12839492372788973043740) (lf 3162443) (lf 108861583835156))) (node (node (node (lf 92369178460297) (lf 1153043558988234832) (lf 92369178460297) (lf 92369178460297)) (lf 855787295844221082) (lf 13429788191944845590572) (lf 1117024659453181980)) (node (lf 10268876937) (lf 1630279) (lf 16980599003) (lf 806241101328810020)) (node (lf 98967322140834) (lf 16443482325) (lf 9482770506746634698944) (lf 84671790792716)) (node (lf 131404458762415) (lf 105785658228184424664121374) (lf 3211615) (lf 120956614574106))) (node (node (lf 9961593105864873598982) (lf 106115557187765) (lf 9372026984762366017742) (lf 7084387492795500675124)) (node (lf 1286173) (lf 1794253) (lf 141304224719085) (lf 639585919246123016)) (node (lf 26940786647049) (lf 15101255833) (lf 3244303) (lf 8707655913298387664908)) (node (lf 132503030849681) (lf 70925010313297) (lf 3449251) (lf 120958090969136))))) (node (node (node (node (node (lf 155653) (lf 108864268189756) (lf 155653) (lf 155653)) (lf 1466531) (lf 15504023779) (lf 3441023)) (node (lf 7600842263877932630150) (lf 106115557138589) (lf 9372022478413690945710) (lf 1117024664016584800)) (node (lf 51131384569883) (lf 1925339) (lf 139104664527069) (lf 81372987424776)) (node (lf 92919941079177) (lf 1117015867253227672) (lf 3227925) (lf 999876089399083020))) (node (node (node (lf 89070240874630) (lf 122060555403356) (lf 89070240874630) (lf 89070240874630)) (lf 1515671) (lf 7449927751) (lf 131952670801960)) (node (lf 14161191059) (lf 12819325103) (lf 2056403) (lf 1062947927746248716)) (node (lf 990895282651824268) (lf 7449862223) (lf 141304358887615) (lf 129751499767816)) (node (lf 4094042157) (lf 16846119067) (lf 3326251) (lf 129751902421006))) (node (node (node (lf 10134610055) (lf 1062946276331094064) (lf 10134610055) (lf 10134610055)) (lf 12416622761) (lf 909419) (lf 1134992876326191132)) (node (lf 10671546515) (lf 141300197728433) (lf 2040055) (lf 974928)) (node (lf 15235063971) (lf 981902380739747986) (lf 141304358969585) (lf 8707854069482969071624)) (node (lf 59927477723173) (lf 123709890928797) (lf 3342667) (lf 130851816718356))) (node (node (lf 147336437276676) (lf 35738222026797) (lf 1135039063399416012) (lf 131953072652332)) (node (lf 10404368998033204142098) (lf 1035945575865442438) (lf 16846250171) (lf 76974940848136)) (node (lf 11342766243) (lf 14430134471) (lf 3326211) (lf 108861046964236)) (node (lf 1071961176731410598) (lf 140202699579551) (lf 3195245) (lf 792718202181648410)))) (node (node (node (node (lf 286727) (lf 129754989428796) (lf 286727) (lf 286727)) (lf 103916265447573) (lf 15504007331) (lf 16107307075)) (node (lf 97316511015053) (lf 1135012671898730676) (lf 141303419347121) (lf 1135043461646352504)) (node (lf 51131384569869) (lf 1679501) (lf 9445872513900345131228) (lf 8781316786604770230280)) (node (lf 101716168319113) (lf 1794139) (lf 3195163) (lf 8191345237617185357836))) (node (node (node (lf 1409392645) (lf 129757271130206) (lf 1409392645) (lf 1409392645)) (lf 1466519) (lf 1108012517094375590) (lf 1117015862554853472)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 9224480056518695862450) (lf 16577151002)) (node (lf 87421577519247) (lf 16040714439) (lf 9445881521099734106302) (lf 8117306057544056471560)) (node (lf 3020201997) (lf 68725718605853) (lf 3309873) (lf 1152999578523009038))) (node (node (node (lf 13356032135) (lf 1062958370958999622) (lf 13356032135) (lf 13356032135)) (lf 16711622825) (lf 16040943843) (lf 7084387479601361141788)) (node (lf 14429642887) (lf 1153027620231119024) (lf 13872528070710259515448) (lf 16577691740)) (node (lf 88255274414894044227608610) (lf 14295916693) (lf 141304224751857) (lf 8781650052977196253192)) (node (lf 3288719375) (lf 9298167940976811278492) (lf 3342673) (lf 8191345242015231868948))) (node (node (lf 918820095555379338) (lf 68723570860085) (lf 13503516619794991923246) (lf 131955623100460)) (node (lf 87421711769747) (lf 745551) (lf 70926889492573) (lf 8190984947447971807240)) (node (lf 11745419427) (lf 14430036119) (lf 3195149) (lf 129751768203276)) (node (lf 35737416605737) (lf 9371954918371161129118) (lf 3162479) (lf 120957285662756)))) (node (node (node (node (lf 548899) (lf 129755660517446) (lf 548899) (lf 548899)) (lf 9002857885867424759972) (lf 7315693605) (lf 16106676268)) (node (lf 792713258540826760) (lf 1135012671898681500) (lf 140753663541424) (lf 1112467182413004808)) (node (lf 103914386186381) (lf 1695823) (lf 9445872510601273245884) (lf 8707556831907562078216)) (node (lf 828759099802157192) (lf 14967087323) (lf 3178789) (lf 81373390077966))) (node (node (node (lf 1006706695) (lf 140753327095916) (lf 1006706695) (lf 1006706695)) (lf 1368215) (lf 991333) (lf 756690502258327580)) (node (lf 99516339626131) (lf 35738222010417) (lf 16980549861) (lf 12013928496)) (node (lf 122608365592719) (lf 16040714383) (lf 70927023841401) (lf 8117360100739585015816)) (node (lf 7315234829) (lf 12839492374438441861204) (lf 3350935) (lf 90169885884436))) (node (node (node (lf 83572548509830) (lf 1062970465587003472) (lf 83572548509830) (lf 83572548509830)) (lf 105016045559963) (lf 1639378441399517284) (lf 8412724189696705167388)) (node (lf 10268893333) (lf 1867980) (lf 8523833435) (lf 15839158380)) (node (lf 125905424130211) (lf 16443482325) (lf 9482770506747171700960) (lf 8190993956846249820172)) (node (lf 97318524477583) (lf 69825364451359) (lf 3293533) (lf 103364428267546))) (node (node (lf 1216014782356905990) (lf 68723839311925) (lf 132507192058031) (lf 8265096203806836424750)) (node (lf 8043618172539944263818) (lf 876635) (lf 139105067180253) (lf 6051171642093026263048)) (node (lf 8486285992611741450374) (lf 16711868629) (lf 3326221) (lf 8117306059743079727116)) (node (lf 1369129474381414440) (lf 53332690051153) (lf 3252619) (lf 103365904662576)))) (node (node (node (node (lf 1335431) (lf 14898937936) (lf 1335431) (lf 1335431)) (lf 93696104730989123072213014) (lf 15906676901) (lf 131951865495580)) (node (lf 1204243) (lf 12953575611) (lf 2056439) (lf 12013633548)) (node (lf 990878240020267148) (lf 5436465167) (lf 115457138711704186634616894) (lf 108860778528776)) (node (lf 1342130966160048162) (lf 14967070931) (lf 3326245) (lf 108861181181966))) (node (node (node (lf 9597689991) (lf 990882084149657636) (lf 9597689991) (lf 9597689991)) (lf 4362543145) (lf 1925227) (lf 810733698323677212)) (node (lf 954862087519248530) (lf 141300197744829) (lf 16443416757) (lf 13289021510)) (node (lf 999903581552427150) (lf 14295916691) (lf 70927023611969) (lf 8117459179931387346952)) (node (lf 33538393350157) (lf 12839492374438441811996) (lf 3195211) (lf 9932767252))) (node (node (node (lf 1155211) (lf 1071986461069115472) (lf 1155211) (lf 1155211)) (lf 1126004373065261234) (lf 1639378441399468076) (lf 864783491727196200)) (node (lf 12416393365) (lf 126458200178887) (lf 16980598971) (lf 135801497845808)) (node (lf 125355601207458) (lf 14832803989) (lf 9482770504547611443392) (lf 693631313797922828)) (node (lf 131403519221903) (lf 105785658228184424395685918) (lf 3277151) (lf 122056126218266))) (node (node (lf 87420906365063) (lf 106115557187741) (lf 9372026984762366017710) (lf 1080987068756918336)) (node (lf 15944730714125) (lf 1925325) (lf 141304224719069) (lf 8117206978352254140424)) (node (lf 3288670245) (lf 16711868569) (lf 3260687) (lf 7305757406889440149516)) (node (lf 132503030800529) (lf 15101321437) (lf 3187075) (lf 122057602613296))))) (node (node (node (node (node (lf 286725) (lf 12617121852) (lf 286725) (lf 286725)) (lf 1466515) (lf 15772459235) (lf 92368641548328)) (node (lf 7600842271574581174410) (lf 139101174472861) (lf 141303419363565) (lf 1135039062526099552)) (node (lf 33537050976269) (lf 1053962173398220938) (lf 139104664527037) (lf 6051198663690790535176)) (node (lf 97318121824393) (lf 136353804877976) (lf 3293461) (lf 1062926485121794060))) (node (node (node (lf 872488965) (lf 129757136912476) (lf 872488965) (lf 872488965)) (lf 2023609) (lf 131407143526599) (lf 95667175669804)) (node (lf 10403111059) (lf 12819325087) (lf 2056371) (lf 12013649934)) (node (lf 1302559) (lf 6375989263) (lf 140204578824415) (lf 130851011411976)) (node (lf 3288702989) (lf 9224371956933029675162) (lf 3178801) (lf 130851414065166))) (node (node (node (lf 11208351879) (lf 8781650074967428808752) (lf 11208351879) (lf 11208351879)) (lf 12953526441) (lf 16040960235) (lf 6862999529118679597084)) (node (lf 14429642899) (lf 141300197695665) (lf 2089207) (lf 2023504)) (node (lf 1017911383462019235) (lf 1744981) (lf 141304358969569) (lf 8781641045777941495816)) (node (lf 59926403915789) (lf 139103053717661) (lf 3178833) (lf 738671708118220820))) (node (node (lf 147337511018500) (lf 35738222026781) (lf 1135037413930598604) (lf 837768490630152236)) (node (lf 10404369013426501156891) (lf 663623) (lf 16846119099) (lf 6051162634893771505672)) (node (lf 11745435815) (lf 14430134423) (lf 3178761) (lf 9395896332)) (node (lf 1071953480082833550) (lf 9371954918371161194702) (lf 3260781) (lf 1062934181703188506)))) (node (node (node (node (lf 548871) (lf 13288210502) (lf 548871) (lf 548871)) (lf 103915996881045) (lf 15772442787) (lf 810733704162213916)) (node (lf 97316511015049) (lf 9298023808194401697948) (lf 140753663541484) (lf 1144050660901109880)) (node (lf 86322065875085) (lf 15906611405) (lf 9445872513900345131196) (lf 84671522357256)) (node (lf 101716705222793) (lf 6376104027) (lf 3277083) (lf 8707854071681992327180))) (node (node (node (lf 2483134469) (lf 130856782774366) (lf 2483134469) (lf 2483134469)) (lf 1564839) (lf 6913040425) (lf 1135030261064368224)) (node (lf 29138736029715) (lf 17114325151) (lf 8389599349) (lf 98416626106394)) (node (lf 105014032031887) (lf 13893165199) (lf 9445881521099733975230) (lf 8191093033839028895752)) (node (lf 7315234853) (lf 53332555767837) (lf 3326257) (lf 8781650056275731136526))) (node (node (node (lf 7305658333200028598407) (lf 1071965570347958342) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9150449853405299277976) (lf 16846282987) (lf 8264979100320919928860)) (node (lf 7895918115861830975622) (lf 1153027620096901296) (lf 17249018041) (lf 14898937907)) (node (lf 88255274378863047984037892) (lf 14832804051) (lf 141304224751841) (lf 9445732839631948070920)) (node (lf 7449485359) (lf 9298154428528259072156) (lf 3178845) (lf 8781641052375011262484))) (node (node (lf 112159850864778) (lf 33539064438813) (lf 13503584176538449985582) (lf 131956428505132)) (node (lf 102815008776339) (lf 876623) (lf 68726792364093) (lf 8781280757807751200776)) (node (lf 15503515811) (lf 122609976533143) (lf 3244301) (lf 130851279847436)) (node (lf 11215908654132681343016) (lf 9371954918370892693662) (lf 3211631) (lf 122056797306916)))) (node (node (node (node (lf 9518817198302440767492) (lf 130855172161606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 9002857885867424759956) (lf 15906676963) (lf 1144037459110920259)) (node (lf 96766755192972) (lf 4362592303) (lf 140753663525040) (lf 1112470480947937288)) (node (lf 121508719730843) (lf 5436465223) (lf 2089087) (lf 90169080578056)) (node (lf 7181131821) (lf 14832853203) (lf 3195173) (lf 84671925010446))) (node (node (node (lf 1543626759) (lf 792723699739787300) (lf 1543626759) (lf 1543626759)) (lf 2023591) (lf 827433) (lf 7084306414808068325404)) (node (lf 810733705035423890) (lf 70922862567473) (lf 16980549845) (lf 12617932860)) (node (lf 999886538786652302) (lf 184724396580942) (lf 70927023841345) (lf 8191147077034557440008)) (node (lf 33538393350181) (lf 12839366271999406669852) (lf 3375425) (lf 96766955749396))) (node (node (node (lf 92368641532038) (lf 1071977664975962192) (lf 92368641532038) (lf 92368641532038)) (lf 138001528627387) (lf 1639370194860933164) (lf 9150593952646429409308)) (node (lf 10268893321) (lf 1867988) (lf 17114833147) (lf 15973376110)) (node (lf 125906229436579) (lf 2007253) (lf 9482770506747171700928) (lf 81373255860236)) (node (lf 131403519221927) (lf 105785658228184424664186958) (lf 3342685) (lf 108861986488346))) (node (node (lf 1216014783430647814) (lf 35738221912093) (lf 140203907735727) (lf 9298113871936450363438)) (node (lf 8043618171440365453450) (lf 1486246157188972610) (lf 139105067180221) (lf 6936615357632695353352)) (node (lf 1384489) (lf 14430150809) (lf 3162383) (lf 8707601870102859120652)) (node (lf 97318524493969) (lf 70925010329693) (lf 3375481) (lf 108863462883376)))) (node (node (node (node (lf 1204363) (lf 15838576720) (lf 1204363) (lf 1204363)) (lf 1515699) (lf 16443547813) (lf 131951999713310)) (node (lf 1812111379) (lf 12953575599) (lf 2023651) (lf 16577036300)) (node (lf 990895282651873428) (lf 6375989319) (lf 141304358985967) (lf 9127460872)) (node (lf 1342130966965370924) (lf 16846151899) (lf 3162411) (lf 9530114062))) (node (node (node (lf 10134560903) (lf 1071946878650286116) (lf 10134560903) (lf 10134560903)) (lf 8120705081) (lf 7449976939) (lf 837755296490553372)) (node (lf 954862087519273109) (lf 141300197744817) (lf 991351) (lf 16577511494)) (node (lf 1335331) (lf 14698602707) (lf 70926889590849) (lf 8781541966586139164680)) (node (lf 59927477755949) (lf 123709890978005) (lf 3244363) (lf 120956211920916))) (node (node (node (lf 1171595) (lf 8781650099156684619868) (lf 1171595) (lf 1171595)) (lf 1126004372998078618) (lf 132507057873125) (lf 1080987067146305576)) (node (lf 12416393353) (lf 117661570228358) (lf 17114816747) (lf 129754385449040)) (node (lf 1026919682362613922) (lf 16443416725) (lf 9482761497348356702400) (lf 90169349013516)) (node (lf 131403384938639) (lf 140202833862815) (lf 3318163) (lf 129752707727386))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 8855513644349823500462) (lf 1117024661869101120)) (node (lf 51129237069845) (lf 1679499) (lf 141304224719037) (lf 8190993954647226564616)) (node (lf 2751766537) (lf 15101239449) (lf 3293455) (lf 891789697402585100)) (node (lf 1080969475564880040) (lf 17248821471) (lf 3219847) (lf 129754184122416))))) (node (node (node (node (node (lf 548869) (lf 120958896275516) (lf 548869) (lf 548869)) (lf 33538661720085) (lf 15369789603) (lf 92368640958504)) (node (lf 7600842271574514024582) (lf 139100905971869) (lf 132507192107185) (lf 1144046261780856928)) (node (lf 51129237020685) (lf 1810637) (lf 139104664395965) (lf 8191020976244990836744)) (node (lf 101716705222821) (lf 136354475983000) (lf 3375385) (lf 1071933684510752780))) (node (node (node (lf 1409359877) (lf 130856648556636) (lf 1409359877) (lf 1409359877)) (lf 1564851) (lf 131407143297191) (lf 16107307052)) (node (lf 14161207443) (lf 17114325179) (lf 1859795) (lf 12013699092)) (node (lf 52228882915343) (lf 7449731087) (lf 140204578824383) (lf 140746616209416)) (node (lf 7315267629) (lf 1810525) (lf 3211569) (lf 891790796914212878))) (node (node (node (lf 13355835527) (lf 990900775847329862) (lf 13355835527) (lf 13355835527)) (lf 12953526425) (lf 15906726115) (lf 7084360458003596869660)) (node (lf 10671546503) (lf 1153027620231151800) (lf 2023655) (lf 14764703795)) (node (lf 1351717) (lf 14832804051) (lf 141304358904033) (lf 9445723832432693313544)) (node (lf 59927477723149) (lf 9298167940976811344076) (lf 3211601) (lf 990873288056635412))) (node (node (lf 147337511141389) (lf 33539064504365) (lf 1957999) (lf 864790088797028396)) (node (lf 10404369013426366930962) (lf 581641) (lf 9372081034554964132026) (lf 630578719991365640)) (node (lf 11342766215) (lf 14967038151) (lf 3211529) (lf 120955675049996)) (node (lf 1071961176731410574) (lf 8265145767599913156766) (lf 3309933) (lf 108862657576996)))) (node (node (node (node (lf 286739) (lf 120959567364166) (lf 286739) (lf 286739)) (lf 134702859460773) (lf 1053968771944571042) (lf 131951865454620)) (node (lf 97316510998665) (lf 1135012671898730652) (lf 1153054011731837104) (lf 1144052859924365436)) (node (lf 103914386186389) (lf 14832738445) (lf 9445872513900345000124) (lf 693629114774667272)) (node (lf 828759099802173604) (lf 6241869851) (lf 3293467) (lf 8781641047976964751372))) (node (node (node (lf 2483200005) (lf 140752387571806) (lf 2483200005) (lf 2483200005)) (lf 1564823) (lf 991335) (lf 1144037460319125600)) (node (lf 83417800140907063963435012) (lf 9371810785588751483038) (lf 16980582645) (lf 135800021450778)) (node (lf 122606218076303) (lf 16040845519) (lf 9445881518900173848766) (lf 8707601867903835865096)) (node (lf 4094009357) (lf 68725987057693) (lf 3359031) (lf 84672327663636))) (node (node (node (lf 1122313) (lf 1153030364848586822) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 1941613) (lf 8265006121918684200988)) (node (lf 1261038683667218440) (lf 581699) (lf 1153058410315284664) (lf 14899634270)) (node (lf 88255274414894044026257412) (lf 14295916693) (lf 141304224686305) (lf 78074720927756)) (node (lf 61026184060943) (lf 1826911) (lf 3195229) (lf 90170288537626))) (node (node (lf 112160656171146) (lf 35738221977645) (lf 13503584176538181550126) (lf 1135043453861691436)) (node (lf 6862900449933387776138) (lf 745539) (lf 141304224768221) (lf 5460875831733246869512)) (node (lf 11745419399) (lf 9076798001593970114710) (lf 3260685) (lf 6493992581253686394892)) (node (lf 1369121227842879528) (lf 9371950412022486253726) (lf 3285391) (lf 129753378816036)))) (node (node (node (node (lf 1138823) (lf 140750776959046) (lf 1138823) (lf 1138823)) (lf 9002839869819446395028) (lf 15369789605) (lf 85771571003420)) (node (lf 96766755192968) (lf 8523358271) (lf 2023669) (lf 12013600776)) (node (lf 103914386137229) (lf 6376005711) (lf 70927023726687) (lf 96766150443016)) (node (lf 3959808035) (lf 16846135515) (lf 3227941) (lf 96766553096206))) (node (node (node (lf 2617368583) (lf 8117360116132747804708) (lf 2617368583) (lf 2617368583)) (lf 2023575) (lf 991273) (lf 8264898035527627112476)) (node (lf 954848893111279762) (lf 11806492703664705601592) (lf 16443547861) (lf 16577429564)) (node (lf 999903581552459926) (lf 14430150867) (lf 70927023808609) (lf 8117414143935113560072)) (node (lf 26941055082509) (lf 12839492374438441861148) (lf 3440961) (lf 103364025614356))) (node (node (node (lf 92369178402950) (lf 1071978764487606352) (lf 92369178402950) (lf 92369178402950)) (lf 138001394393243) (lf 1639378441399517228) (lf 9298167905236374257692)) (node (lf 101715094446217) (lf 15302557900) (lf 16980599019) (lf 17181335680)) (node (lf 125906229469349) (lf 1745045) (lf 9482770506747171569856) (lf 666609716033650700)) (node (lf 105015240155279) (lf 105784551419033653416149022) (lf 3162463) (lf 10335420442))) (node (node (lf 1216014783430770703) (lf 33538661785629) (lf 140203773452463) (lf 9298167915131978907694)) (node (lf 8043618172539877081226) (lf 1695949) (lf 139105067049149) (lf 7305550239107557474312)) (node (lf 31339370061861) (lf 16711950551) (lf 3211535) (lf 792710505600253964)) (node (lf 106114751783057) (lf 70925010329681) (lf 3424633) (lf 11811815472)))) (node (node (node (node (lf 1335435) (lf 15972810832) (lf 1335435) (lf 1335435)) (lf 1564857) (lf 1099008066820260004) (lf 92368640770088)) (node (lf 10134659219) (lf 12953575583) (lf 2023603) (lf 98415686582284)) (node (lf 990895282651873420) (lf 7449731143) (lf 141304358985951) (lf 120955406614536)) (node (lf 1342130966965354530) (lf 14967070875) (lf 3195179) (lf 120955809267726))) (node (node (node (lf 11208302727) (lf 8707854084876131860516) (lf 11208302727) (lf 11208302727)) (lf 8120639513) (lf 8255283307) (lf 864776894657429532)) (node (lf 10671562903) (lf 106115557171377) (lf 1040503) (lf 655411)) (node (lf 303139) (lf 14430134419) (lf 70926620958785) (lf 999873890375827464)) (node (lf 59926672416781) (lf 121510733455517) (lf 3260747) (lf 122055723565076))) (node (node (lf 1269899) (lf 1548349) (lf 9298240007368016167116) (lf 1080990365681238056)) (node (lf 828746454143238280) (lf 126457663250566) (lf 17114816731) (lf 140754065293392)) (node (lf 125356406513826) (lf 1761367) (lf 3227907) (lf 96766418878476)) (node (lf 131404458745999) (lf 140202699612375) (lf 3211625) (lf 130852219371546))) (node (node (lf 6420178585566483398790) (lf 139100906021045) (lf 9372026984762365821102) (lf 1135039060378615872)) (node (lf 33537051025421) (lf 1794255) (lf 141304224653533) (lf 8707502788712033533960)) (node (lf 3288670217) (lf 136354475983060) (lf 3326223) (lf 8707754992490189996044)) (node (lf 1482931) (lf 17248821469) (lf 3359103) (lf 130853695766576))))))
set_option maxRecDepth 524288 in
private def p17751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc20f4977805e05440588411068a0b5a4bac041004525ce1ba82dc92df069c4b7497186ce0b6a4b7c1cb12de15dc03a496f8b3e11040e585b90026066a00ac441027e00542e1496d888216e24b5c5630bc125a60cd85a30b85259e019888692cb0404033496383a2066a4b0c56900cd257e19680470392021a4aec38f01c9256e1a784aa92b3041c015806892af0bcc1db4955882e107425549538962100c20f4951808201524a7c345076925361c78902929714542344949814203c24a3c02500c52516183835b05ad250e220856292830e442f9493f806601ca49ec32b05b924ee01981d100e9244e01980748cc70734331490f865a011c04348bb814202da450c4e1054e096a44ec1cf10c9224e09388bd001201ca43dc43d039e11b2428c185031a08e2426c32d008e020241cc0750016066a2fec1cb00e917ee01d88928bf3126c48745f3805622ea2f5c3331225175e0d0876e8b8303ec41c44cb8652228225ec4bd0995146e25f851a8a3312fc28c44db8402136a2d9c84d062a214210dc5f9043500562d980148b4716cc2d1459b8b66166a2c8c5b30b2115fe2d9857e8b7317f42dc45958bfa16522afc5f30abd158e2fd85628b7f17ec2f545bd8bf6175a17ac5bf05e916ee2de82f48b7316ec17a45b18b820bd22b1c5b905e9086e2d8821a802b158c00a455f8abe0052432c32110f50fb602d83ec83cb13140f2485f898e2272079c05f01e503be02f80ee81eb017c07a40f780be03da03fc05d00fd17be02e8864810f01740434529898a14a212ec20104b914ae262852a81e3017c078406f80b601ba297c4c50a5d02ae10280aa842b07fc10a442b898e10aa254c4c710bd10a62638428828b080c0a2408580ba0212040c05d010101b602d806c86df13241b7449f893e12a22edc5ef0bb522ee07d809d117601a249cc30706b2107416b493786560c1242bc39710ad23d618388f487cf0ca41f345f183a608e22eec5dd0be124d6183835105ad24ce22081b3119124c628b846c925b104c22d403d807a24b2497c1b300c924b601f8238925706cc034450d8966143209cc307027124a627683b6924f0ff42ad4925825608e242bc39509552136426831d063e215a491c76501fe1f5a490c5610b1d162e2fe858a923f206408187d6923b008405c47d38ec2201c08087d28ad717f42b548ef80be23ba48dc4df0a5924662768456922f22540f84915800a066a489c52303be11fa488c9110216040c3ac49118ece03fc3ec490f8942113421584828b5b16cc2d6490d866e12aa485c0e7001e067a484c3b5120f173c2e345e38bc617f42e34905860e0f1c1ac834d1201160e2f9858292070274073425b8402096a479c52111e5240618288ff889a112c255484d90a22134191884890a30c6418b885091fb069c22b48fb8a4211fa26dc4db04b523e61fa83b691ef0d141dc45738b6615ca47ac351079116762ce85fb0b49173e2fe85ce91e70ff41f548f180760262289c05f0142144a477c0a1073e03c2476c02500c923ae17688ce91d3132426283ee91cf132426283e4895308a4254842891cb062c02b458d8bde1632471c48908fd23861b383e489e313c427e84aa91bf010416f48dd83c2120a46dc17b113516d62da82b6919f233c03248d986ae02da46bc4ed038e042c22b886f00cd174e2f385d291ab0bf4469c2050406008a468c063119f21bc22b48cd8822232244cc02502fe22622d5c5dd0b55232e183835b05a12326015806910de11522f3c5dd0bcd0fb6185806e87d30fb417f83e88a5b131429648c7827e21b2462c75f02021fe2461c573088216cc2e1c5c305e9172e2b985b30b9523062bb88bf8bfa178a300c37907dd16d62da85ff8c0217fa45ec391024e038a45dc0e3117316242b448b78bae17ec2e248b590ea01ca459c0d900a522c6080870c87cf0d9c1f348af868e12aa456c2ab08f9133e261824b099d22ae26184ce8bef131426a85288b5f131c2d745b78b6e17e42fb48a98966143a10cc1ff043104e61a882d0826b04d41178138914f03f43ac45af880610aa2c3c21b0b5e161a252c4a50471229626a84aa914712e410b483982021ef2109c1ff0425085e0ff82168ef3036402b476f835606b43bc468b907206cc3b741e780ba016c04a41e589aa14aa0b9c1e5045a079a0a0c14102e5144e1cc80f08a23144c24c85108a6b128420f425984020962166c4c702da102c21442c9859a087c16442c58cfa1a2c29a868c80d7016c03542bd858a0af411c48a186ce0b7244fc05b062201b20c9c05b061601b20c8c1910442064a041c05d010522760b884030851226e01681b71133019444bc1ef112b15ac2fe85a691270174040808300aa014c06482a90492219a448c5fb0b39223e1db888d8ade17462f785d08b4312cc25545618ac21682445c445060916662ee859891130e6c255459f8bfa167a443c1cf00e921c6438859e910b0e7c182486d805a21b40324883888607340cd42cb8492063a123c2470595220622084548b5f18042d7487f8312015243ec59d0bf615a243dc03900e921e603a887785da066a43ac5690aeb17ec2ba45898bf61622439c58b10e317f42bb486f8bce17742b8486d829a21ae2b685978be6165a434c41308a9219e263816904712196199808690c7054c011486186160b4a42fc1690851) (ReplayFast.packedGroup 6 0x21de0e588770bf929b61c689e6890300ec0468a3c88f71204180847a8b9b0fcc52d85cd14d903be05080ee92230c2420f47d392221f4a151c05f05452a5e155852e916b25f40a6419d916a251a00ac02f002906664488589033a0664179800f01cd21ae435814e847b12b411e4a7789e2155a45cc38f14ee22e40334587890e28c210bc2430972055c10b421b806a00dc10d42c7853e0b1a067c587019d0a8e1518258952b14242314a93801a01d253dc107126522560f8889500d124861c7825114f62484519423b83de08ec0f84a918376042c0334a8f827e220a4e1c02d1385141e28384aa951b0dac545c427047116964b381cf0b4918ee192863a951317f42d2c5a503dd2a1e47f8a2e9467110c5194a85865a011c42682dd024a0d7c1eb4a83813216da540c1cb03dd29be02385c914de1774179846892e30ca44b84907920e0eda51ec1db147929fe00d82cd05bd29f62b88561136921f60d589b510fa25622c7c1ab00c90bc644b806685df0e3c2f9401185de00441788a7b04a2163c2b0819e94f7094408180e694f308340ac48ef821e23ba068c09f01a202e253bc10101c529d6446806694e70cc40404a71948e2902537c32d0b9217142ee85bd07b20f54092835f010e0b8c0e4842108dd290e1f983170669180e276843d11a116c61998047084a0b7a28dc3190669083e301851a82c3056c0b08143041e12aa17ac4410362094417a85b10b1a1584073800f148529b61c6892894d7069c22083350bc61152529c4e908a5288e0df8064931f06fc47545d5876e263c2ea49cf81520d0a49fc047099519e652980668cd30c3451140498092273a333c30b05a1199644985688c7f03641c4463d808e0cb416e463b824e24fa13bc1c100d109d618382d684e30ab4297426d861e0464037426984ea09dc136867884c309c4132863b04c218fa132c27104ca09a433342718c7a1994138866894d30c6c03a48938b1215d4192889294cf05ec103815094cb12145184657818a008a324c30305fe131c262848284d71924326826b0cad298e0bf817b0e5d298626384c508f1297e02482de917b26fc43988bc94bb00f402b4a5b887a0c642b148b5806622d2471c52111c50f6e092835f07b529660df845694af04041c780e294ab041c5208a53911a0ed2528c38d062e16e2527c37305b9078e15481e2949b00fc0f04a4b80a601540b282ca9493145c1ec4987871e261a523c5cb0669082e10580b4948b15c42be8065000201ca521c441033d2906015810700c528fe0298055017e214251ec333010527f618889fc9477015c1bd82dc947311cc0b88428946f05940c744d9873e03ca0b5c02311a605ac11c44d789ae13641824a358036057a519c1cd03392886016841314410a0e14182c68b6f011c1968082856f010416e837900a508f629e823d097a16dc15b4a31888a118a47cc38d11f128be1c9832f060928b601681c500c9288e1ff8a22945707442bb886493ff158c2f0845692b727fc4a4435d86ba256a4c4c32f131128a62248447115f0d644574015813a0e3c00a4a27835a11042098a2588aa05342cdc59b0bd10fa629083e8918f06ac4634a2389fe0f1a510c45510de019250fc38f0b71239601580648b4b15d42d240d781ae239250ec1cb0aea22444438a1b8016281250cc01900ad285e222847e8aff15fc2e148ef825e23ba2cac595029b04fc0a649dd8392277250ac4e908c926be18f89ae942704c40404a11880612aa507c39d073627da506c039064201ca505c36b05b928261958900940f073c03b4a058882069c0cd4a038882066a26dc0f509b603c22fdc32d00820b7c2fd82dc940301042654887864e221a270c1d110c90f2e1e583c9096a135c25542a789c20a9c29549ff854a03d24fec08f00d927ee1d183a113ed27e6225899093ef105420c84aa93eb11ac4f9c5dd0af927c60b6840b028927be1fd83c693db04944a449eb887a11524efc30905a60b4420a899313be26424f4c0dd01aa08e24f3c3230ac517c604085f1010527960ee81df0471278e005888293c304c409982388be30aa42f8487f8076023443f49df87460c124eec125010d05560aa802293b70ffc1e349d98086011411c49c986122722492c12d1249275e4dc830493ab0c244c649d391fe221245dc111117527460298057031202524e7c04b047127361b0834290eb01cc43a806293971114442c05f1109136e15284da9393106c4ca43b387ea0eca43cc1cb027e21e2056c13f03420524056855e938f0c4403749c5888a24da4e1c1b700c9270609385f2937f0c940938076937b06dc4ddc17b118d26e62248447095526de04e80fb117926d60d58963888604fc4b149b38b7217624d8c309060926be22185b8935b069403249ab874212aa4d4c50310ae0c124d3c2d305a20c1420a841906720e7425548398ae215a42b0857510712696005807493470c2420d82d2934315dc2b58066933f15a4034499d88360b5a4cdc99105ad266620184288a831504287493b864e24ea4cbc35705ad2656222848708c1259e193896693271124223899186920d54255498f8ae6018a4c6c35705a1262e0208052931314841f24987813a03f407140c78186031c01149858b1a15ec039498389d6116a4c0c01900a525fe09f819a910b0cbc442497d88220b4a4bdc2d112f3)) (q (ReplayFast.packedGroup 6 0xe545554081810e07d4040418d85ce0b9403f871c830b13ac590407f90fe01fc56986bd05ca1b1403f408d8bc227aa03fc03b00ba234c01d808d1166063403f8481030a1db20c6c07f09021fc403f84810f8606ac240807f005a00ec046813900aa014c4138175031a03544ac85f10ae20bdc2cc88b484ef10440a6407f95b601fc01d808d1165085e016827680ff01fc0c2c08d032501fe2fd875d0bf628940c2803b011a0bfc43380830b6e01fc17b877f00aa28fc169877b025a0a9414f821706010bfe2fd8a25030a0b9417f430185160a24284811a85ff00ec04687850612219c041807f05fe0c0416982d1147e10544c882a5055a2ce427a84e68bf7023459b8b3f0bf61f9a59fc2e50fd22cde0d58a25944a02342fd8b370ec5289604685fb00762cdc433808300fe0cc409287b91022250451287d4966f0b943b2803b011a219c03f812501060cc43dd881b147e04b44a087d690cf023401d81d303ae12920c2c185035a06cc3ae4185830a219c3f44a25825a28fa433c08d0bf60b943f344a593d2014a0c2c43d0076023459f818d030a219c2098a2508aa17842f488910ae62cdc03f8925094a0b943b144a5805a01a417284a4944b104c59f8175087a1d940168a24967f00ec04680548a0f104c283414f840e053a435c105040e21ac0344b3d8bc627aa59dc1ad0299284e1988a128ef706a43bd4b398352201224ec49d028923261f987688f330c6418b8790870713241c14507838a10f446444f789ee141a252c7d501f61ee224dc49b09490d1e523806481cb1e643cf40e181c2039400782f3033d0d0e1a383428303061c0c0823884f7202c085882482df09ec07b416b82d605bc11c4729835e1ca23a6c1af10090d961b283428e8f040444947418e9a1d041fb87468f33042c3cc47ad86321eb259bc1c912fd2cd641281010fb91ca60d58728966714241868464916322c438f4b2d80821de2150c2a108fd2b7656e880483ab07545964b31821e2522597c331025e0202596c1d904712cae1fe898896530b0c0fe4b27874a0c12592c3250ac52c8e02082e0964310f42294a8d804202ea39cc38d0e71269626184c50ab5267e195855d0ab21334291804905ba2a3416f483983a2180e41c8064898301942b885690ac215d44d28a02897f042c301419984a203fc0cc899e88d312fc2608468816b083405a45b5847616d40f84b07813e2c1a58fc107163b13ac4684b1b89e20a2a0a1c14300450fa61fe83e8849b08241264897912e288a58bc319162d078e023832d05be16dc0b881e29633002c5014a3384a228ca4b4c00f12d12c5e21e846a8ba7174c22d4b1586be04945244b13837a13b422d4b1189da040c1db4b0f89d2155a586c17d02992c2e15a882096130a842974a8789f62a1a583c0a1026d23f622088fc960b0d844c44b0387e61c82580c04706ce0b8a57fc1bd09da10f422b4afd8a4a139a578c1c915e12bee4488a048b9b0e342e64af98b3e280a0aec1ff0406057257bc4411539249e290892695eb108c56f4af38316060c11c40f5821e03d2076c411110102fe05f82388187030c0764af1888206b44bf4aef8bba2b7a17ac38f02060bd256fc44315bd2bb6092895e951700840ac436d85ba0b7c06b836d15152bae0ef890e95d32ba4487829f055a155a574c2ab053a155a569c32d15a52b06198812f158203da440c1a711012b9e0e6846c8163003c0584ae587f60c3c1c981190791029605280f695c722fc2d34ae18a2e1a0205ac0a1021e02d21e5c3cb0609078e42681e30b6d2b7e0e6846a81db0a9407681368cd719b41b8866a955f0c3c5574add820a1eea56dc05d0076234a2e0c5c115b6041c3ec4adb8b821eba56cc10b103112e609184b9023d223644680689427010c5094ad785f20c0c2314ad583ae0212569c4c70992011c17147b795a6042c08387b695a7201c08287bc8e230e3c1c6871095a30c6418b885c959f0c6418a873c8e9b0fcc1fc874c8e4f1c9c1fc871e959b0c6418a8814819b010c0988369013e034c066482f87e60fe44174acb898e0b8a433c08d0b6e075c426832d090200ec0c682df05ba127c0648866959300ec02e88d30bf50f1e186845f06060f1a4f3c38d0886279a563c205040203d2562c7eb158704043e74ac18032020255fc0a1021e083405d49ab874626aa55ec56b15712aee17c830308c92ae62e38a42956f291c03144b9814203da109c4b904252ad6122886694cf1324064823892630c8c4984603838e180a490c02f14cd15960d085649173068c4904269820222e2132c26904c928ee0208a3a93830e444e04a21838a2882008c01300210a0e1208282946f092c51b49cd873627324a6c0fd12992ace19881330556021a558c30b05ad03a643980e8952b0c3454a4aaf873224da522c125148929261c683d684170fd452440db81b6082a456c8ad08f112a620184a8955b023c0c945138222144a555c39713ed2aa60bd814893df0e4c4f74aa7873204541e64aa5871a295244dc1cf11352a8e4f4805693c7278c4434a1b8b8a15d42e3859f0396286c2fe4aa1882229aa513c029144d2a7e0e6814d120307bc2cb85a8877b0d341de8900953b0b3c1c6831d0ac52a6e20882d6944f05f45134a99871a0ee24cec309133921e61a886668acf0c9403945658aca15d42b3859f10f1) (ReplayFast.packedGroup 6 0x93c14687e10fb60c4c18a803b05760db43ea46778fb2199652182e50fb628043ea4657834a1a5c4d6434f86121b541a782d0817f0aa405f43e5873a0f92065c0cb0cad14ae05b80b9041a047a269c1d1005a06ac301446987fa23821e9c66500c9022e0458192852f26d4438893a847717842df852a8437073c1938a88841f03e40a84077863210f42f085bf08d217a42d68575039e21ec443807703e208ec14b8a2907a6086c269820e8ceb220446085fc8ce721c453446638396220457181ee8cb30c5c1fb8335116e0f5a2f1c5e30669128e1f182ad019214b4251836e8c5f10644eb462d87ea206a315c62b0c5a14cc317403f807e015231bc7fb16421fe222ec1a70cc510de32a84370c6d101622e84048c73196421b86388b830bdc16843b18b821d9c4538754875f069c33f43ad875e19dc1d68674875f0ec41d786728f1b20fc3c681b90ee52ce601d8086966f069433f4b278d7602ac19d837e8c0318042004b2187e61fda491c31108bd20e6412880b02061f72344c3f315810fae17b82f907d506660d781988cc30a7c09b465f864e10f441c443192462012166cb2305ba0cac166442f886210bc21b865e88631a2421886608d6f0ff42a94265838e13b4132469d8d3a1b2c08586b6961b00ac25f4167887a235a0b1c16702c52be60448ac8922324441684aef889a0c12563c4eb11f12b0618d8a1b0669222e2cf896d039a20de0098a048e730224036416382c6008a399c4dd0a511b6619484cb0db2012c20489708c7f0d5c31f453580ba0ccc44541518e72019a0a5c151000a052a253c4a7106e05fc39544a782f605f43994407893214d20a2c4070289128625384a107492abe0148b0c881b051425384a1081a2c9a555c117138d168e2d185e88b372cec2cd888093af283c4eb4aa5888a0cbc4d8442b88fe11e40b8842a953f03e41f649b786120b42101ca5b040521ce4db88730c751dbe59e851a86a70d4c4f7468f83be17ba345c47710bd07fe0ff8243047119fe3b7868a858b19fc162868f0d012a3e020898b00aa0dd42548b22950f025c44f46d586121b52537c04100ad19fe28a867e94cb017c5574a59821a0fb24d7c2cf135d21ee193887a92b7068454746dd8142256a205c31108150d0e1d083428d83013436043c1809a1b721dec3c1077928be0d08a9e82c30c8c537415d82ba058245ec09d01fa22f21b0c361150d1b261cf812f0d9128360e88a68940f2804404446b887a0c8c23548e3865e238a43bc001000a21da4efc0670756255a4e0caef0b9125ce16982d505ee25ca4d3c089113d103e212840e92d710f44b589ea923711e4456891a92f70dc431e4957887a2962485c1cf11b523ee20b899091e70c9c5034839836620e2447c107111e2562295c423087a0c7c23542ab855614aa41fc1b7037e20fa33fc2c50cfe1a3e29c868e8cff14cc33f468f8a7a1a3a478c127130e21cc50643c9873204441e440f5874603d2334c9f710c10f1e1a883c70832105442b8668883f0b4c16884b7080b101420f488388062642260c1bf03961302437c01311051b6600b89a6897312e426c464b80be277a323c12f07d519161cd839d06060cbc290848514ca118423c84f91421111e304856288171404532426f92f60b4a133c11300dd05b60b6840b0855099603385710ade179c2e8895708b10986130826504ce1914131864684cf09bc133864a82bf08340af440f888e103a36bcaf90aed1b564fb82d289ff0c3427f8a648da7025c0c946cf8202018a364c32f11e51aee19f80c50155159e01985668b4716442d1890a8d6b110446b46b1808e0cb416f40e38b16038a352c42115bd1a8e0e588da8d2f00144414625865e23ea0f3c05d03cd1676222830d145d08a62b88599027e21ac21a8148844f16740f7421d834a06ac36c420587e62a92026c04d15b62aaa0f3c04711a507862208a20809b1a9402681cb03ce1a5c02681e1034e069435141e1809a07a434b80950452089c0f08624810b0ccc2f788f10109079e02681e90452087417286bb1346063c5558041040a079c02a469785d21a5c34d82e50d751a9e17983b88d37016c10243e780b6234a115c3570ccd053e09f802f029d080e2e2851a8403080c0ff841b02bd013656086b30d36013436989fd1555013602d88d30d4a08a41158aad009a21842088667068a04e4364805b11a600c422083ed01f20804229831b0bc217942ba85d100e60eec1dc812507e20fcc1c583e70d9d080610081ff09d213b427586b50dae0b0c145469b95821a94359869b15561ac436982e50d7601041028a0111aa017c367898d0d521a9c0d989c08d6304e436483091346275416882d30d621a9c1a28411005a06ac09f886f148221ac2b8856f0d6a15842e889b50daa121c51884e90a020eec1fc86d695831acc03f8aab85d21a5a437c0f9020e03ec364886f0d51294e18689c492eb076c1998445090e11f2102c203040a25d251fc39f158121be1cc8ac68e7321bc4f547378e721cda514c00d14b52896208834505a903d6050825701e9265e42681f9121d1026204842886870d8c1a148b585ca1c7243fc57300cd219e20d8309132d0d0e05483428f872644168477f825e021a3bdc0a9139917ee17486e28be313a41dd43c787fe13fc18683c71452117a240c41114a50c06174871485ff))) (q (q (ReplayFast.packedGroup 6 0x25bc418431591ba016c02689c701f2044c0cf8315088a102c0de82e50d7a1e6c40b831b07f20cd42e385c50b9e224c2d285f0862b2aac17288150f72268c43087e7082200bc0bd8a2e80ef22744d7857680231aac008831500ee06f417a831b061601342bf82e50d7a200c47d84ed10c2199c20884b70bc6116c40b85e70b92290c19a881107e20e7c58289d28aff0b94409407785ea0b9435c88151006203c03b8812862b004446e8311062a11144e582e51006203c3cd881107e6290c2e385c90b9e16ac2bf87e7036a05ec540457f883617c218ac31105ea0b9440a8803039e268c430898d0fce10443dc81b502f6240445342f591ba0b943cd41a38b8e17142cf857513c500460cf80110afe068c3fa82cf0ffa1fe43f9831505e9068e2bf819f037a0e3c17288031026040c0d1457f8afe1aae17287f48aff067c46e805b037a0b942bf879a8b4b1aac408457f8d7a01340e585a50fb620420dec2e5101d01de57f81bd00ed068e0de84ed04910046566819f11ba15fc17288151006203c22181cd034622e41c7801112d115fe56687f50ffe1e5c3fc82cf088613841c7857e92bb26144ae414b882605ec0a549d9871a0fcc1db48dd91ba064a4ebc139101d24e600882f4844f073411348dd81120efe17482e50e350d3646e819e862724e4183833300ba0b4c1688417077e0c4c1a641c5838a070c3b049cd91921d9a4dfc5210d0126d60d38594878f12141e349b3856a07ca2f8cab1068a0c441f6846501f217c2494c10b125109ce092812f130e067a0a5c45b029609cc0f94387871224341c349ad8a26204a4cfc0910c2d089e0d08226931f0284011458382d216ba058c583016124ee02f83a31411243625b890c92430dd453747d189da1f42229c44108a5084e12181570425247e04a8b3901312466258835505a908ee11d89ea918b23140cf45578aae157248ac43d00ee1152482c0390771150648f880489ab044c4e3438389860e0a257c4d5095e150247dc1bd0b2923863b384ed0ec121ae017886a91bb068c51942cd80820b323cac32b0f290ef619583bc918326944cf40ad8b2e02b2322c2f90c8921ae0e0886a915f00ac58f48a7836a24821eec3dd08010a86093819e853b0a74150488d911a0eda44bc3210335038612880e0897712ec10c4231898e08c411a84c511b921de007814890e30cc402e883f873a2bba317c3090c5d107e17d841e842f041410b483780be0e6452947e187ee208a340c7cf0b5e11e233ec8af139914de33e867b0a6e1a023edc6ab0ba70c2416943b9864a0e344b742498cce21841a284110ba60ee210dc1bf0436073c0008896817f092405f47558f6e1f6c3aa81090ecd1f7e0d3875e8fbb06cc40e47db8f6e1d82323c39f0662191a3ecc1b3122a24ba3ebc9b307b11f564ec80868f9f11e40b8847e8ac711042b885690ac220dc2b1477582da008a260c4eb07f21f3a0cdc1bf0396130422080050002066c43885fc8baf0ebc59b85d70ee9178e1fc85e313051f461c781030386174c1db40bf82ca02fa1a3c31b068d1f3e4c7870c8f5f1104467453d8d061a1429e867a8f2b109446f4759948e270a2abc4710aad1c365238a22879715d421e8563001a221a1a6c34d10ae0f2a36ec4c9098e0b6a17fc2ff15751b560e5889881f703ec0cf46ab941e2a92354c11700dd1a5e22081ad08a90ece1c684eb07650a5608689c6847b0a5411e446f8a2e24c423782f308420f541af8b228cff0e7c078467389d6174c5634513887a0c6c0d981d10c0600140008673140504ee0df89eb0bc217a42ba8573110e0004511411182220e6428986dd027519de21e8a2081d3049c31d839101d116562ca81a31015038e31d81270722027407185768b2b06943b585950ccb067c2dcc11307d916560d2876b0b2a1e8c40e830b0e7216b617487228b2b06943b581e900e2072c369826d104a20742d2882b05ca16522d2c9bf0aea171452145959402204a213cad30d790a3643088fb0ccd067e14687d1033e06843e781a713461f720cfc19f0fad0f160bf85a4877b012c21382de833f0a343e8819f0f9e05ec1de830b05d20b94430870d0faa104409c898d14021f643d787db005e0c5c1f983350b2a171a1dec759051a1f440cf87cf138615ac2e382e50faa0ef42dc419f8b5a16e40cf856b0b8e0ef65008139077a1f6a0cfc3c5051a1f443ac89a30fba239403387af1196067a2dcc2e90e190f164d183c48b5b0b943ea43c58fba0ba4386828d0fa20f143ca831b05ca1f5450081390fb61f6450d8a42878b0c2c17487390e190efe19983be844f089c4ad4077839e17842f485e700ee16fc2d685c910f607c429d851a877b290c3ec428d8fae0ef4386807f0f2a0c6c14687af05ca1f5409c8a010fb21f6c1f98aad14e21d62146c3bd0e1a0a343e787d705ca1f54115813913aa28043ac87d90fba1f6c55e8a2c851b0ef438687d703120f143d782e505190f161e2875902721f64520856b0b8e0ef438681390fb219943eb43c5877a2ab438643c3888206c448c43bf87860efc1e28904877b0ba43eb436d888a121c54a431386b20ef2146cb2d0fa9067e3ac83b10fa61f6435586a901f206fc17488b10cee171c2e2856b117e167c2ba8065138600140038ac5041a23f422088770cae067c27484eb075629442dc87950fbe) (ReplayFast.packedGroup 6 0x1eea307c1390be21ea430747c5888a0c4402d893706561d343e987c490d724f41a0c3bd06811ea650087a88fa70cac36e87da8f531ea43e2c4450622016c49b832b008224f41de822b06830dac1a047a9888a0c4402d8937009a0cac3a6c2d30dba27ea39cc00910e90d1e0db83468c1f04e4307469d808222ca307c04d0c1e085e10b85f08c9706ac1a3421786561b74020893d06120b4410b8375012a262a307c04d0be20cac222860f0fa61a74322460f8be20cac46f89f1008224f41b1836b06561b74026830905a2263432583750156262c5378023012a07ec026832b088a2984322811f0c1d191618485fd902e0b4a2f8c0cd0ba7004440642178612174c10b84f513ed15e62d589b28adb0fcc1c68909148515962e485ab03422a02165c98b12a20ef416543d9862e0c6c3d44217869226da0bcc445065e1914182403d807a029c01140b1840e085c43580b10ad9058e0b1818e829f00b401587c481f703ec07f87b0819b04e40a7405182f217f42b280510af102b621d80cc80a302b4028407d8666049403e85f107b1053e0a7886c8d9f1b3c0cf414f93aa1ce443b886f0d820b643dd8a410ae216644e483090d8a1fa416989b7082210544c884f50e9a053c402487790ee103416c89fd0ec921de16c87390fed21be16c87f68e73268c39c82d90fd205ec01c8321106921b616c88188c4b17ac199805d08fa18940438b070ee91ce6227873913460b640d285d3082226ec3f4483f85ce1c7241ac1cb03422a22409c05f131d1ce639c8812902f017c4fd83048e731ce416c881c8cb70b2432d8815900a2c2c3fb4739902a0c4439c840d85ce22d20bfc17f0e390d062068023068202aa316c62d1031205616c876482ff05fc0be883490270b643ce4811845a16bc45641958112064a0a1c05f01421b04106879b0286105c51a40e78b1615ac080838f143e1b3c03381950006039a407c33f06dd05ae0b587d490070d5c16a47f586ae23643d982d502ae28623f3c25509cd05060a089e88f730d2416847b386ae036405e479b81ea0d7455f467d8cfa12aa3cbc445090a11e23bfc38f16210fee22483fa8ec7110c57346bd93ee0b5a353c1390f1d1a8e156868e8c1b104416a45f9868a26da2f8c515142d178e5288ab88aff13b435388d68ac70e341f98907148513060bd84c08aab11040d68868898300bc08481b5040e21dc0da820712ed01ae08e806a822f045c1f642d985b2004223bc32f137d10ee197883e87f70e7418243eb86621dfa1d4c4770aa90d4e1cf8b2a861f0c3c1c983fb15ca27bc4c4850c85cb140c1a9421981b2028408788d8841f07644f440cd865e2984444830480230b944eb82e5001e083c174871b031200443b182191026110446b8803019a00ac3dc820d14f20c561ab80d912390336007820f05ca086440980110ec60ba438d807f0f36033422088d7100606cc0c4831b068e180c1fc81c9102e12245944219801e03344e4820f8272004417287630fce00b406682e90e36003c03f879b101e083c40981b3145a28841a3857108760fe41f98561102e204457888e2841f0b943f3880f061203340088763001e1af4026898d05a626dc3dc841508320d144c88107040a13d44088803024608643ed82070c19033600882e50ec60ba438d800f00fe1e6c40a89ad05ca205417280cd13461f9a066c01105ca1d8c33b881313ae0b94008876305d21c6c007807f0f360c244c6887d0f71003e17280110ec61fd4007879b0636033417280110ec61fd4007879b13461a8c3f340cd8336204a007c2e513ae0b94174871b0afe204c3fa803b00221d8c35e804d041e003c1768317144220443f383a900561ee406b8779019a060c18a43a985d20b9438d80110ec6069435e804d144613042b88569102e179c2c483fd0a4211541d484110f7217c4169400f841e0ccc17482e50e3615fc409803b00ba00443b187f5034a1af4026800f0fce0fac01587b906ae035c3bc82d50306055c4318411082e107406880a30bc612ac4f288170a3a17e21f5c2e5001e1f9c10782e90e3615fc40980110ec61fd435e804d144613043868569102e0fc41f9858910221b24290819f071e0ea43dc8273010a07242b143a98076263406b877907d6060c4f0400f841e0b942bf881300221d8c3fa81a5005a270c46d817b082613043868569039221b440b83f30b1202140078811024a1b2452b819e841f0b94174871b0afe204c3fa80110ec606945668815087a288446b87e710060ea401587b906ae036410682d5017a104410743a985ca00443b1843d034a288c38688cf0ae215cc1d4856110de170a2bfc2e513ae0c24172805d00221d8c35e804d13aa0b4c16887b9068a0d24102857f102113d624384f514611ae6581871e8d57144c391467f86ae036416a80591302055c05c466589ae0e9218ac9e50629198e016802b0f6517c613983ea8b4b04040cf457f866218ba1dfc56112b50c5602689e1010905be1cf816f0cfd0bd64178828837b171c076c56b0b3e195a03bc1a912c500460c98011011e0efa008c1390d56004402d804d062a01dc18582f506360b9435e880f102626d450d8a4310c2199c408841106aa0cbc1a4866311fe05ec18287e7073a255203bc31505ea01dc40a8813143a1784076886080ef19940de82f5159a0e3c03b838f0072)) (q (ReplayFast.packedGroup 6 0x3a4188844500b60cbc182839b087601340238ad316021094255850508c611cc48783e112790486188844500b60cbc182839b08760134243858714c21414255842508f20f7c16d40e98022007c03e804d001e00a45438097808e135402d8311138a2aac04b402980b60c444e2832b0816111424384f50b0e298448d8505084a00a425540c98622111402d832f060a10ec2438a6101d101f6008807d127e0322056c48501590326064807d80fa007c00786d28193007c023805b0622271406489d5012d0326569832b009a007c1888445019103a60bc80e881f7271404bc32b10d501ae04b806a81d311844548ad6815b007c02d8311065611142908797084a02b427c892309621ada064c81710c101f600f832b088a121c530807d00b60c444e2804d065611142438a6115ae135c23084b30a1e05e4028407d86221184026881680a30e94014c3390ccd007e03e87e900fa0334406807d001e032407d86e7005205f400f836d03221ddc0748751012600cc30286070b3a232c3c18757064a0142074c07d027d007e03e8805035201f400780fb0dce04840be80c900fa1d4440288370eb61a8400786e70d3e007c0c8877705ca1e0c31d83c70afa15e43c4401f906e1d6c35086e70d3e007c3c1825101d202744658756827f1a8434f830d06b103ee064807d001e03ec1b6850902fe064409080930c0a294c30f81b70db6087417f412181921b0415140fb805a032403e800f100a070409080fb02fe064404982e50c0a294c1cb8395027e03fc03485710ad216ac0a489b309fe1eac449885882931b6c114413f906e1ab4357830081f7048403e8805019220dc195800f088a121c3608a61003e03ec0e0802d02fa1be4387873f01fe0f4a07dc07d019220dc40280fb100a070401680ff00d215c42cc814d082224d207dc1c1005a04fc2cc857100d2232c07d413f827e05340a48411040e25143d8412180fa20140e080c9001e04840bf800f0242064430f800f02420262114c6b3060104863608228819301f400780c902fe048434f86e70f021a843bb82770ea200cc1c9875b0682005c3c143938612272c3c18325106909de064800f013216dc207800f0192064403e817f0132188a090c0c9001e04840c8809300fa05fc0d5861e8243003c03e81ab0e3a01f440c8393001e03240c8807d02fe04841d8802d00ca15c42cc83090a6a0e2c3f1810104ee121440083e310820fd433c834506122a6c0a64277820200b4032856f0ba215c42cc8309088a0f8c4208277100223e4274845f08222aba13bc4450a0209dc22f43e38d662b4c00b412180fa2014085863313aa04821c9c00f01922a0c0e483091396064403e817f0d820e4c1f1848511b620041fa8620881f11cc35843e38612272c40d43b19506072446d43418c76049c2bb858b130e27543ab40c981921b04243800f01220e4c4ea834102421d5430d439386120cac2228a610bf903261958445090e2984360805d12ea076c212890f142e0ab431e83e3019204dc3a689b086b314d41cb8395060101f609c807c85cb18442ce401f86da121c222801e85470cac36e830d0a6a16c41cb839510ae27dc1ac82d6803f16741c9801f05ca00741518419082a19f42798afc860327dc49a42e58b3a0074195844514c20c3450b847d0a4a1094172867c803f167400f801d06561114530830d08be140c279840f0cf908a61958445090e2984186805d12ea10944d4846280fb003c180800f00fa0ba438f407d87620044007807d05d208a404981910bb2183c38b45d9865601342ec86dd0e0e05ec1a38623090a005c3a04347805a0d1a383c0170e6917660268693002e1bf2114c2e90762004400785d904520fcc325c02d0c9508a6114832b088a121c530804d002d08a6016804d13aa0d0438388090e52290410382288bb30ba403e800f0de101f61d88011001e1f14174807d07e621ba03ec38d07e60c5c03e85d90ad629044ea87028f8b0ec4008800f05d21f1443a81c911b61c5a43ac7c5150521be54181c90fa706ac01680650ae215ac2b085c712fe0bb419a47c58e42076c487832b090e285c1f1863c8e9b0c2440b83a3133501f6023848703b628f403e890e8c8b0d7c1ea46218132100431043b185d20ec200bc4cb002e1f6a1d8c00f0dc50d06184832b088a121c53084f5132a27dc20a84190692244210bc5c70ad61b3a007c139042e003c569803b0666017422286c106120b4432289b10c7a1f4c1ab8340801f003c066880c801f085c4d3800f00220ec410b45f194021fb21d8c13900ba0ec4026875d0fd60c2416887d315860d142b687ec87630ccc22285f0801f085c007808915920042007c00f14020ec4007874d042e1f1401d807f11b60724487893d077a0dac09b821f031e0c2449082d08f8b1f1410b807f10db04e43fc47c58762003c3a682170f8a270c2b585c70ad2162446d81c91486243c092819f130e0c2416883570f7d1f161d3802d00fe067c36788c50c6e0e3c2b7830905a217444a743b1801e28043a683b10f5304e43b343b1874e1da418482d1068a15b44ea83b0801f085c03f800e8e9b085c19984450be20042307cabd1385085e09c82168be3017c020830911a61d344d842178c1e1fa436086c50be20cac222830905a20b4c3e28645068a10443b282170a8200b440280b106ae) (q (ReplayFast.packedGroup 6 0x25ac40f403d85a20bec17c82fd05ee0b5409c809715b600ec05b841d082e027c051881114c21a04054847d03ba27a402b818b10c6054c01e81c109560e1428e88aa815316bc3ba868b0466021409b80a90956147441040a38822031a04fc77901b2035c0c1886302ae054c05181c1013e034405e83850802130c2a6854509561f9c11c40c79032207c0d3843d06da0d2c4f540b780762b6c16882fb05fa0bdc16a8407016e204453086810a5a0514042847d02da16bc3ba8953018e08840e080c3026e0dfc0758549027e1894451413f851204fa0a2c03b03ba27a40a28057004628dc0e0838481d71dd434580eb010902de01d82d105ee0b5420881390682053c459877901b21ecc05b8243031e08b40b28b07123d053e1ac881f037210f44f5814f069717841a581070f750d0616a81b90076104409c80f906821de40ba835906da1e1c463883c86db10f44f585e10bd221fc1a5435990761e0433b8854868303e41a0814f0f0e24cc3e4414f837210f44f585e10bd215cc1a5814f00d10d2e54e877c868320ec3c087c70a0e2152046c3cb01190cfe19185bd0b7e0f5c576846a867b2bdc2b4433982b218a2058c10501610c3616882d505ee254c46f42e5864a066a010c021038106e60dc81bf0ee1025e3fd882b1036025c17282e90e410bb643086670d62100c4bc42e58616016c0268667131a21841a484110d9a1b440088af90f420b9414e830110590b9600886cd04de1fb43ca81b9122a20b214ec955008212dc49e893b049701041ba86bb10c629ba122c37106ea18c204bc0971055053616082bb02fd025e40d8097029a0ba4375414d812e051e04c81bf0c4d025e40d8011012e051c04a895102ea1da43d0821b1059051e09c81470fda1da409c814d02b2208c358814d105a10f41f881bf0c7a0d8c569804d11ae202412282d50822105c42f815109e207341d642458c7a0dac569835706ea0dcc3df8a6f0056041c57988d109d22ba20a6c1bf02720534568885d0e1a1dbc015841110061f2a0a6c1bf029a0cd438685c7000e20b42b588bf13be080a0a6c3191059051e0a3882d0cee0b920a3c14703721d643c884130edd051e1768a210f31025e40d81390022010402683bd065624f436e8363012e0254165898b094a0adc1bd837505360b4416a815905f6255428e829d0ab5025e40d8011009a012404b87ec8093010449e836b06c60cac36e804906aa0dd447f8a6f01d22bca024c32b0dba0ef416882d505f605340748048812f206c09c80110656237c020893d06c61b743ca83bd009a051c20f80e9019205fc4f4824b048a0c343b4804d11b61d640e483f102b211fc1c480970aad0c361768a210ed10c060d3891485ff073c58b42f589ae0dc42a984dd03d60c12172c8c90f150b8e04a862685b705ec2cd42a986120b4c54789b685470ba439242918a620a42070c1af01c109fe399852909be0c12118c5c90b8a17742de823082c30cb40238517062e0fdc2e2827f02c216f40e48421121e0f6c17142918d0e2c242fb82910a790a6e04a8628852703b42f6427f865a011c1fb83230a2e17242e281610bba16f4210893105c60bcc322425983a21f4a03ec07d0a6e14fc29d868c81e703c4079827f151505260a4825900be0c12148c52f0a52087c24c88aa84ef0ff45824263874e1c9a0bec53102f9025e262809684c30ca4234425d81b21fd2120c4c9121908c6191846e802f005c36c4229889e0eba10ec4410fb107d61ec8849064a1e9a05ec91d017a204c08f40d18702034440780b88147028c1a58155017100f60c58153007a2bca0f5c4c509be12ac19e83390709070619f81b781960dba007c9a3001d05660ac817d0c590326195804101920ef4551416f825e05ba08cc68302321a120d4c67b0cda07ac32e414d843e088402088d505fa0cac064814c82ff0cac1de86dd009105f641787e082f30a9457540498092282c11c415985ea20820a6c9e9065601040648057127a054c0658af2827f098440241198a661a1a00fc3bd003d03ee35d802281d30cac0568aea819b04b434740c989922b2a056c2ad055211fa04bc4b5114901f634386830a7219ea035c64d0c82098c327405186ce0fba014c18102b1007e53380491279003e03e80cd101a007c014805b062227141cb844514ca003c55581190a122ccc028825d00a2087c14d88a305250146148828f0482228a007c07d0fd2007c014807d100a003c028817f032213fc0d4865a80a31b040a64029803e00a40078a87003e014402383e701d2025a028c01f0622014400780ad0052275403540ad80a200a44ea8047003e0f9c03e800f02fe064407d80ad023a150406440fb808e007c02d831101f5032640a82c90c69014601480510d821114195801f0462016c188813f1389014600f805b062227141d083a3008e2b4c1f386688053007c360805101d200a2028c01f0d82016c188832b0b0e135c4e280c900a2007c3608311132a161c259832b088a121c530805b138a26ac212847d08f212bc44f81f5085d01f600f887900f9053602d8311138a0cac2ce8445090e161c53084ff1352109448d414989ca096a09fc9fb10c104861a2866680fb01f400840e9803e003c074893f150d03a6188844500b60cbc182839b090e2654530862e80fb007c074807d001e0484543801f00fa) (ReplayFast.packedGroup 6 0xc2420c82e484b70c244cc840908c1052612d84e302910bd62b687a0859b0c2416642e59372205a170c2e10b890b8e1f983170ad20b862de814e85b70c5c1f98a48859b0ca436e8016807f071c01f404b899621844b8804b13310b0633388610616016c4b8843b11050ace43088830ccd0a763d1800f0f490a6e090856c85330be44f640e381fa038a122c02d14fa163a11fc4e5060908f60f68401067108c61cf84b88453116c22b841105e623dc16a41ff8b9e22fc1d98a25130507ce4a18569125506ee08581bb00ce15c42b785e70ba2042c5898a250afd02c601580b0826b0c5c09a41ed892a003c2494105837600ac08288948383159419a41b986360c5c3a9418b88260b6a0c1c1cf046105de28880f50a15000e080826900061ce207dc2dd14fe03ea0b8c2b302ee07b20b4c30304ee23fa09ac31b0f59025e01e80970ff9031e0d88938812f031c43c803d0ff2025c06381350cce0d1454f856c8297010449e40c7807a1d7c09a803d018e03461748716818f025c01e880101a204d4360814b002204e431b80c70ff20c5c53887b4818f18f41b586b115a626341ab8219165a031c17d82d502d20c34254808d0bd6063c09b82c10752243a06bc56308a2035a0a5c095002204e44c5863702e1051e28d85cb1459051622080d7125d04d601e87f681a300f404b813901a103ae26382e081a31fdc3af87f30ff206cc1c683f3007d028e57980c8812719d42f0800b15f5004e0098a05009307240a7403d8146012404b803d012604e418582d1068a0fb407c856d1049024e09c809281530fcc412409380921dac0248825007a024c024809707e60f040548095053603444c540a987e60c5c3ac87ef018e052a049c03d009203ac04b83170126202c05483350b8e15ac548876a812703ac01e8049012e05140548093062e0cd40a385c70ad61dac0a58357157e04d459a861d128e0a8437f414b94e21f020a3c19114c6188a0a2c0eb0092025c01e8099062e0cd42e285bd150a0e3405440eb807a012404b83f301530ba43a140498092028e008803c809304e40518049007a025c18b80a906162a8416940a986160b4c2088af907e61b2c363879f01520c0441340a3807a028c00840d7800e178a051c1390092035c02482ed0272012405180d7807a025c18b8861082229ac4308411062e0fcc0d388810bc222440a2867503962c62051c04910f200f4024830b0146025c18b83350b8a0c2c051832d03ce2b4c02d831701d6100443086670d6218f420b8373132210841af82450d06134426b823f0d0a12b425e85f50bfe20a42de838d14920cfc1ea82990a31028e0758158809300f400880a3028e00f402480950306262a024c139028e052c02480a3007a025c18b863d06be273456483350b8a16f42e485ab0b8e22fc3c68773065a035c48f812507ae0bcc434414b8146051c01e83a7031602540a5898a8317025c01e83f30092051c18b8a430b9217142d585bd029e08a406bc63d039207bc0ba8a6f06f219b2024c1470082028c01e809701ae01244e881838272052e04a89cd02e1012609c8317139a0cd42e485dd0d621084026804915be1a9a06bc04107e6052c06b417181a20a6a0a5c3f3009a0c5c3588a430b9217142d585bd029e07240b881a70d6218f40f7817514de0dd416a80491331028e01e8011037e0b8c09c86b10842025c01e80a30306052c2b589c30fd5052e2d385df0fd6270c2b885990bce06fc0bd88db0826052c0f9845b047a10e20c1c31707e60e3452181658e1a171c0abc00712d9028e01e8011037e0b8c0a3803d012e18f41af8157037e0c5c051870d066a00ac2e3856b0b3e013409c80c70092195c3e640a3809a0fc409c80c7009205643de882711ca00ac21e8571119e179c27489eb014618320abc6b1084206fc18b83f3071a290c38685c70b921714003856b14a216ac2de833f152210fc1ea8a49029e0a640e485b50a31051e01e81470bf5053e31e8b15121d051617486fa81d7017416982d1083a027a074c04106760cdc1668022807b00f440e40d7812a274431480d186fa170415b40c78d6201043bc804906ae12a416a40bd871a11041dc800d1649027e56981e7013d02de27888c0811b18f42d8836309e100fe0858a75125100f6046803d007e199c1aa88610616016c41086c50d821b4c04fc32d008e18f43588a4f06e20dd420182f5070d00fe01f808d807a027c04b830b02720b4c2088af90d8a1e7440c8325071a02a440f81a7011902a618582d1069208ac169869b00b61e5414e826e813f025c01e8193027202242e98819120a1e7201ec097007a027c3b28099037e02a4172879c81530cb402380830392226438e409f8eca04e404f8345037e00f404b835710421b0440c87bb071a041c4728a550ade0fc42e88a9909d20b8c051c041065a18f43588a4f06ea0dac574855d156a29ba04fc03d037e189c04a804105a20bdc16a88df05ba1b7446a82fb06d6206404f87bb165a0364254816901d201240ff87e90172236c583895e813f0b542088a7a807b00f401fc83f0ba500f601e83570272025c0d388190eca174c3dd833d11c900f604b82d505a20bdc17e82fb007a025404f881114c200fc23e8a4d11a601545258183094900fe2d78583007d027e20881390b66182c04f867f0145027e0dc8359071a))))) (q (q (q (ReplayFast.packedGroup 6 0x12600b81a100620cd42e3856b0b3e07a40308a830392087201fc09f002e00c416c81a105d2012401f86f7043610d409d40498546027c024803105d2068400b80ab126a104409d86f08157005c0d082e90d720bfc378409f85b20ba438d803100c2078a024c2e90156012418c8317159e24fc3a540498156005c01881a1037e0ba43868335009200ac2e385c905e60e2c2b588bf0b56177422a845700ce10441d580f90232027c0e4801700620b6403082e903d202642db89350e7502ae00b8031034206fc174833f0b8e17142b588bf0aea239403280670002001c0ab82030e020c6c055415781f20bcc1c584570756046444386ef04b61bea08cc70b04b61d12055c017034206fc174833f0b8e15ac0ab8064813f005c0d081bf03de10b458b4049802e06840188165066900c600882e90342005c024803105c6027c37081190dd202ac49a411d8922025a08cc03105d2012404f86eb0dc2005c34481a081571044049409f802e07a436940938396024c440403185d20124371809f0996218401884110345027e02582e90d221a4c160404985d2027c02481390dd1012649f809f05d21bac18b81a1002e0fcc52185c70b92171445f85ab0b7a069c44084350091027e09c809f008e0f9c185805d0342113c11587b90c7a0bb4430836b028e02ac43183ed023204720f5c39b04ed068e0d08017063619d208cc30b04ce1aa402383e715a60cac02d81a1002e07a4227893f0f72218433385b10c7a1ac40ae841d149e0dac1b883750d76135c50481eb02aa13941458661121e28e408c8096813f005c0d081e9089e0cb4023849100b60c2c49f82d105a6263404b863d0d62293c1aa8371013e217c4cc80fb04fe243c1108267058e01f208cc17d0231068600885ad0272068419b83388343268c02682e9066e0b34007801703d20d04007801703420fcc3a586fd0dd6242c39641a1801e005c0d087010dda0d1c39841a1801e005c19f85c70b3e06840d1895b0de50d0637d86e90e56129c44d8744867f0cd428d831b0e010cde1748723009a003c14d41e383c6005a0d0c1a503421b92149c293066d078e0f481e2853718f41b189d50612011c196805d05360b4a19cc01703d22a1a19bc319066d012602481ee85ff132c4b880310842221c4f982fe866f1a943584105856a0412171c31b062e1bf2170c319062e2112159c00f0f450a6e18180fa802f0ba400b81390e3d098e36b8074828f0c2c19587b910c21b740a3425b860e0d6c4a28481079903ae26480ea81a30d6c1e44017802e034212cc4110d2d05764aa815c842f0b9443041e38132078a090c491012e14c411e40d7861211244c986bc802f005c008403f85b21cf200bc2e9002e022c1748121002e24fc01f801703b6003c37183a711622c0c391819f0e420c5c1718ab701ae259201fc017008e076c2f7812f007e096439082170e05096658186eb062e0b84521403f808e076c2f7812f001e2b4c40986e3007e050c12c403f874e00fc1798737071a235c3a4403f96061c6401f872282430ba409080170e4a24fc1d3825b0dc60e9c458871116060cdc39141218d820ba400b8121127e005c3928b0304c60c643718a710e05098e0238ad30286204c12cc9f10d610486392812104c624fc12c42638e321b8c586870284b31c8c58183a70242048c3aa832d15a60c2431e836305ca0b5c1b983710caa10cc329421785c62902090c93f06721c643718721021612fc00385cc802f1b0400b81210de21c9410b85b907da03e418d826306560cd42e385cf0cce1b741a282c10e220ed210bc31b04c61c94007821704b1098e14d8b02842f1c9452c832b001e199c36e83450582085a0a3c955083a24ea090c017028e048404886e30e4a1c8c37883a70636098c45884410366019c0cf8569071e111a131c31b03c206cc34c87150286189c381848904c629c20a2ca430b8e15ac0a2414782421c6437186b50e4504860078724802f005c0a385b907da03e409086f10d820a6c18c83350b8a15d42658031141904863888b0306320cd42e385cf02420ed212cc72304b21c6214dc3410d3225c41ce82b284b30cd42e385cf0535051e00b86c1028e0cfc12c434186520fc413188e704c225c428f82b2867f119c025429b8efe067a12cc22b04b1085e58183350b8e173c10b870284b32c0c18c83350b8e173c3818667068a085e38c81090ada0eec2768748828f0b344e380f9028e0a6c37e414793462c0c4e380f906320cd42e385c50b3e051c0b3872c828f0a6c03b8808802f1b0437180170d561bc200bc2cd16060e9c00b871111620cdc0a389d504b1051e38886ff042e1d2200bcb03002e096458189d506ae2afc0a3425986320d0412c89a314e2144c3844259867e09641a0c31914e21bba19fc31914e21c120a3c33f0dfe051c379433f8632144c397833d8886134a10bc31907e6290c10b85c5000e1d1c52d8712842f085c19a433b94860c362e281678aea074454989e6802f0c3404883a70eaa048c3718319002e1c8c0b38718802f186c1d3848b04c629c430c86950612122c00b8400861b1b8c186833993aa1c8a19bc3190406001c55b430d82ce144c37a43038dba0b92180c8b705b508fe271823e84b718f41b586b1127e0cb402e83010d62265c48781d304b50c0609b822d0852102425089b085cb) (ReplayFast.packedGroup 6 0x1fb2074c301148502ae055803c81cf001c09a803d01ce001c43640e7828a1fea01ec013001e005c00380e500222be409a80e7027603a419588df084a1da43ef8317007a290a09dc01714022322073c0170022039409c8af90ecd00f62e385c503fe16f4073803c826b005c500801081d3005c003801101ca2be43af40e79472053a072c03f002e004409c80c901ca1e7a01fc0170022013401f8013013e03243a7409f8656237c212804101d6027c49e40c9800e005c008801301920c6c038800f01ce018404a8139104a280434e882b0f8202a453840e7802e004c008800f0656237c2128071007e0104075893d019201343b580e700b60c2c4308667074e1074120834501d210ec49d882b049615b435488388243003c3fe409f80b60c2c4308667083a03a4120893b013d032618d8071002e001c026801300220104195893d01d6237c212803f019204d4030809513a225440608af302420e9c5008363056e0dec11e8523057629da090c139024104d60648071002e004401f8041002624f409a805b06161aa413388610496199a09ac0170022280403880e71192001c560875e819301c400b80070022032403081b3012a0184020813911661edc09186168243066c3fc40c980e2005c0038011007e0104009893d009a039c0648017002228041d38041012a1da447088b30eaa158a073c017002200fc0208013127a013409c87670193016c0a388610cce027e115824a807f004c00b832b11be1094003800f059609bc1858094800f004c007801700fe027c3d1801700fe004401f8061008204d44e88189002603ac1de831b0242027c360800f0276032441983f914e20cd43e085c7028615ac0cf86cf000e039a09dc013001e027c00b8011007e04841d3880b04f606bc033856b0b8e2804521882a826b005c0088013007e04841d3809f001e1fbc500882b0152192a090c09f0233004c00781391049032600b8489041e2ca204fc03f002e01fc008809f019203960a28a010f41032604f801700fe046204fc01700fe0044020803f00c2004c49e80c913a203940c4831b01d61b0422081b3011e0d8c04f81d905720574208852704aa115415785e71489032601f8017002203242208145144217c2072c0e50022005c01f86b5028a281a08cc1390f3d03960728139100d039600b8013007e01840088041127a0cac03f81c7019206244e8813914022cb451d83790f6e048c31c848902b21902064c03f015704e40f087ea811f0dac047403f802e004c0078aad007e1daa047c851019100fe0478011002e2ab403f8a01037200fc0c488c9066a171c45f80aa807f005c0088a01007e2ab4020808f1192004c0a5836300fe06e407586c114de032404f8375066a104416885c705f20bec45f80ab02ba149c12a84e709d2114a055c5550eb9023e00b8aad0f5100fe00b803f155a062400981390ece00441958a01029629bc5968a3b06f223243aa8123086d00fe00b8aad0026003c3b581390ec2004c3b38017001e00445008795029609bc1af82f9119213b43ae8769007e104c3e885e10bca067c2de85d105b6276409280f912921d5201fc75d038a24b2018c919099d004e09c80110026268c018803f0ff2209c07287ea802700c40098824806300fc02680170156018401882a905360252018c0ab007e00c4009882b0ffa20c4054808e81570134055829b0156268c01f8031002604d408c87ff053a20b43f883f302f6070208cc01701560aa401f8095153e02ac4db803f00620d144d1856d0ff61fb4072c17b044d02ae01f80310026005c415876b0ffa20c40548af90922146c01e81830f45023e0de851a8093057c2548a78807f005c03f8031026a004c024808f104a1e7c41389a3007d023e05580498062005c03f8013011e039414e8831105a268c1f9804881cb023c00b807f006204d408c8121002e26dc1a2804d008203ac3d082f5040a040407287930276067a090c9a30676048209dc0f5069d048619e87ec8233005c03f8031026a004c3d1882b01520482047c017011e1db40188017011e232403f81350231048618683348093192c3f8403f867a1faa009c049006204d4009844f007e18dc19a85c70b9e22fc09080950ff2113c24880970cce0d1409d83b3108904ee2278861092210440c28096807f00fc413803f002e023c02487670a261e7a055c017011e1d9a01fc031015600fc00b808f0ed902ae0248031027602ac1f985130f4102ae0d980aa8277005c0188049011e04d446481198a3617143b481670e9d023e0478861151e199a055c01700821dbc20882d305aa027c17b834500ae262c16e81fb0cd5027e02089728093004c227801700fe00c417084910ffe005c03f8637066a113c04b81610ff5004e009803103d2113c0248095024101260188013026a07a422788610822124404b817d14d5004e00b8af90062004c18c8799007e2b42009c01700622be400982930062005c57c8013104e0a4c01fc1451059004e358842100261e3c4e689c10a35004e358842111920cd42e485dd15be0cd42e285bd0b8e167c3c884410026178a018ca01002f0ba416c871b002e0c5c1748721002e0c6c174893f0de1005e0088139002e0fc401f832b0dba0ba402687270d7214841b3897104c20f9421282f90f85005e0248031002e0684174819b0de1)) (q (ReplayFast.packedGroup 6 0xe6001815f017a00e402c8189016e2cb406440398ba600e404a8139064e02dc064819f01b2074405a816502f206bc4d08074812b01640c480e3165a023c1c785d3135e28aa02cc07100c2025405b80c901b219fc4c688b306ae0bf400c805902c602e2071c0b70191034e1c6820a817b091401e40b78002268c049803d027221f405540938006057a000c001023102461a4877a8003000c000815e80bf06342e9401582be2bfc08c401180ba05aa001c003002a004400781190026081401f4003800628042e980150022003c08c8897002500560478145026a000c36082c10ba600e419082cf00b60c2c21d800f0232017c4c6828d033e032400a803c802300440cf8003027202ac1c78091020204d400781190d8201c405e803f0126009406985d312e210940f780b307fa07ac24482c3016d034e167832103e502f6008819f000604e4055838f012204040078a010ba60b3c190809f823206140f44073807e0b9c2e94011812201cc01f8025027202ac00781190022059408581c709da02ec0d140118122000c039803f004a1b0409c80ab001e046409a801103de02ca039c0030d82024409c80ab001e046409a805f05f601cc05984eb013e059408581c700ce02ee2b8856f0bce1744114409f80061b0409a805f05f601cc0598091027202ac00781190432080c064409380c20e9c08f818302ca071c4cf401187fa148424482c3002201ca048c003001e1b0408c8135028a0b042e982cf064200e4048819f012602ac55681c5007e0e3c0078119022e032407e8027013b0274220896d0b76170c2bb855f0b2201d40cb89028127016c185843b001e1b041a889ef04ea09b418783610a19024618586c1026a017a039c1d506a5017e02f888505a210ec4fc400380e606e404f80e5011e067c192800f0005023e09c80aa80e7027c00781190d8204d4072807306ae01c405080d30156024401f808f01f205e405d8165041a00f451685690aea159c14c898c811f027c0388073001e046409a86c106ae034c0558091007e00940728325033a018c09285710ade179c2e8808f16620be44c640918142036446c80f906ae0b54208898d05f60bdc09c80d900c2028410c80b902ca084c1328b2d00b20fc40ac80950c7e1224266881114b901ce04f800f00e6032401f80e5023200ac439819f012205f408380ab060e0d44553818509d21eba048c0e5013e0324015807100e604e405580610122003c08c838d064a061430481f280e7027c00780c901ca01cc0dc819f030a2502039c0c9013e04e40558107001e046401580e5148215c42b4856f0bce174456380b301c6174c039808f82ca071c276822880e7052c1b583bd0aea04e4055838d001e046419286c1026a061422080bd03e6180c009800d0392023c15e807304a6148c04940e381ca003c08c838d064a0b3c0f9409f813e08ac0a2409f8272027c0a281f501920394055838d0386038c0cf41c38d8202ac0078119019216e40a38165007a042427681c3049107d60fa80c90ba60394055821b11e2067a10dc00f023202ac2dc816509da0e34167800f023206c422089fe813f086c01f800f0f2a0514185809f04dd086e01f8139028a2ab400785d30026039408c8905015505c60a681708223003c08c40d39176034c08841d586d207520fac071064207d2107c2f909b5058e1218162840b06fc36a41d58a421224197847f0f9e075415e84cd124d080e22081b3115d07fe0918755059219420fdc4ed038e068c468856f05e6174449441ef888206cc27588ce83d3250c4b04003830a000a0f1c665060906b620981ad155d078617d844d08960d7416b4093824a0aba002c30b02320c9c4be809280030c9c0e8865f036600140008262818f031c0cf4113822605920b8c9a5016d0236569808c82cf0c9c0b340ff836a05c2070c0ff01c1027e34d809e83b30c7c57a40d1860e0342010c3a1139d007600e802083970c2440b41c5818e05920e0c4d70a1506f643285d283730a8407241a3838e01a20d0c2a7046104fe119842914bd001e003813e8337001c40a4185800e1f720c1c007086105f60038adc82f3001c56c4169800e216a0b2c00710090586003878482bf001c40f4157800e1afa0a7c0070d85051600387648277001c36f4135800e1b12090c00710950466003881c81d7001c42140e9800e1e02073c00710a50396003881a8193001c3dd40b3800e2082055c007103102a600387e48137001c3be404d800e211a020c007109d00fe003871c807b001c3f44017800e1e72009c0070fed00460b484fd0ab1001e00880130136005c2d8803b01d601041d3800f026a001c01f803d009a165441583170152290c3078a710b8e1fbc3e0856b15222594405879b033d001e003803d0242004a04dc03d01920acc009403f807e00f400b8013001e004457c876a8083046401ec017009a004c0088041127a03ac1af80e5007a04d407381bf015602cc0dd809b01d204941b58aeb0145026e02e804101d624f4404836b01461a3c0668125033e0e3c13485f301361efc011820d062902ce009801701ca04d40088af9015600f407381bf009a04e419588df084a010449e835f01d6208c1b5836301461a3c0bc80cd053e04940cf894107221ef432c80d906ae0974414852b023e02cc58d40ab826a00f405581e1028a) (ReplayFast.packedGroup 6 0x24e00083330a3a113423f403183ae0522002c00100620ffc03f835101a200140008031012613ec27786c100ee0d0c49a8a110d61024e018839906a20c1c4ed408d8002088c117812b0fa90196000812b014901363588000806300c403a8093028a00040d9807f007e009403285710b3206b401e4031800200c404681db006a1b0402680470c7a0ef4066836b057a06040fe404d80ea0514000808d012601fc01f809505ce013204ac00100fe00fc01286c9001e174c0728185059e0c741c688c300c9024e088808d800201f4018807500fe00fc0468145004a01dc196804714fe204c08c815f01560394191838d002a061430981f2811b0004018803506121b0403b832d0c7a0d8c06b82e508c101f6000893f00ef017c00040318916122403a807700020464018800101560514360807d019200540af843d00be0cb431e89970a0e29fc1b5812d007a06040c288cd02b501f6000807f007e050c03cca27007901de245848900ea05940a28119000201fc01f8025015612fc0af40758116000201ac031000100a6012888c8037000419880351426046c091812f073e28fc59788e904fa006c014405d80ba000201cc1b3007101ce184841b133a264c232407181ee0064559406f89660b5a02dc12f0c8e2284118405989ae168202bc001127e174a025c31f0ec500e62208b1c806f2b4c20a885f027e10a424f890f045a072c09b403582662b52019c027028900c60c68426805b0cc4000400b84a2002a013c0010622016c00780270f720cb4569898d03ce085c00440278002065403940218002016c0b28aab134e1354007800900e5007619883fa802f12d40e0400d846a1272001c3570005002e22083c3071e168a003c19913ba0382001c001032a001c000800b066600344ce800302722b6c03f803b05a20b5417d841d082e005c530842b1022009c57985ef00ae037400e88ab09460f741bf401d8a6211dc04b401785a20bec17c82d50002002c199800d00062b6c03f803b00ba07b409a8021004e17bc24185830eea16bc02b8779045a00b400e837b0a962cac00b402d87fa0de42a78017818604dc2738016803b0dfc59386c90039009e56d803b03be07745798aa2804300ec35185430a8e11c423a8af302820e2200bc02112a9001e005800d000604e416882f905f6001c16a4015820e0322003c41d00022b4c31e833315b601fc01d80a306c6087c57580cd053e0ab415280ad12aa139c0f6854b011a153c08f863f042a001a005c00d133a04e4000807f0076124416a82d105ee057c005893f05be04744cc84a90a6208b402b8a3b080214bc123807c8017000403f8139001a065416a84110156004c4ce800b02c2026c0d380148017267400b812101da002a00bc1bf037605440b285a5020e2afc0644015839a08ea006c66705aa26dc01e800100fe175c0a28411000201fc01680650ae2179c12c89bd01d5000e00182330446000403f803b01aa063c02b400380022b6c01d807f00ba2674001849101aa015c00b8381070a00c429883fd012d000e00080030262003400a40178182031411b822f04460b544318a5c802b03541b48384801b088c48c836907d222aa001c0d5000626741118001007601fc02e82d51232015c45581530a62032c04b85510701000e16882f900022b6c02e8237045e088c16a80d5000605fc1c28a5d02a606da000c001002d002e2f681d88013011c19680fa800300040474005846e089406f83828007029c1b2400180020514001800d000a0b3c02585d2800b0024002800b155a00fc01380330126003402c819f01fa0e3c193809c80130024064400d8012032404981d1001606e4193819f130e16342bd800d00f200cc01f400d955a0012005c00d0b720594002809301ca002c08c83c302ce1782005c9fd007e00cc19381d100ea15dc2cf80770015003601c80928013002408b816480132a7c0048093064e046427680c7021a028408c825f036201bc1078642801300142278aab13fa271c0b2829501f200fc0198093064e067c02c825103722572002c0050232003414a8008801b001402c800d01c900162278013000a024a006c01301260c9c1c680150aee003401a888b015100d6001800d079e024c00980150af6176c193812701a60472006c0930026003400ac2a111e50036009809300122aac0b285770b3e0d32004c013001a0024005c9a300790026006807102ca00240da8093078a00fa004c093039e113c0278157029e032402c8109040e00bc072800b002a164c2cb85750b52221c47980ff001200dc01a8129019e02ba00ac3110981002e0178207036a024c2c285810b3215d4443800b155100360388165002600542f085e50ba2025408c85bf0aea024c0e7843d09da21ec0648109001a039450081bc801b15d4193800c812b024c00a85e10aea259c01f401580060052006c38d14da0edc00683d100f101c603880930026073c04a80c9033e016445e80e4812b01c426a811880e3024c009844f000601c40b9849108b900e601c857703a20c9c04a8913007d025601c8577140213842e9403980b200e445f843d10c2104405a845909da025205ac1b1012b044c1f6405982321b0416680030ba6057c211832103a2110c4fa84e080730514000c0b7019200e4000803e80a30ca402840018002024c14b88670079))) (q (q (ReplayFast.packedGroup 6 0x1454009804f001e009c0a281a500fe057c47285710bba004402585d2809f000409c80110026000c0a28119037e02ac03f85d309d622bc00a802b059e23ac179809e809304e4021804f00920044055807f0232067c2e984eb01fa0e3c1678001028a022c01588eb013d013e09c802d0026000c0048027008e051401880ab002a0694022807f00ce07242b88569020a16ac2c4816503e20ac4024811b033e2534127828e80930e7c03b83770119010e01a8041805e00fe0238008805f04e400180090156007c0a2808b002a00ba004c03f004e022c004403f827200fc0738013000203a40df8008807f046403f8001000605140158039802a00e201ac027000100be09c8531005e03940a2807f015625641c6856f111e174427583b50bf20462017c13902b1002e1428034801314c401d86268003000408c807f007a00bc0c58012800304640208001007e03940c9808f00fe007c18586c1026a010c00182e70ba6005c0a380850f7201440cf86bb05a60a3402c800b01fa017c208800902ca0a2c339814d016500fe1858071026a1b041464001800200b400881350d82174c1738031003e00fc0314001861600dc0018005009200042e982e7003e01b2024c5310026099c0af80e500f600d40e68671152e2b82020c041034e004a01fc04900aa02fc01f4047809e011a014c04f005100fe029803e80ab015401f401f803e00fa018c031007d01ce10080728117022c00940418b2a010200cc019149d023601683ee80a700c4029405580620152043c0030cc501fe00180c880bb00940cf400380ba174c008800280b7226400940038006021c4ea88cb0456011c02d807f0a62001403e84730099022e0d281448113072402240878ba60176001840c8013017411f400180020174004405980ba016200ec05d003a0002042c63d00010016002811c810701740e04081800a07fa03fc005047901f6002809680f700140cd407984e6000203bc647000101d602e87da80e321c4000406b8d920002032c001000a0212031ca730001017e02e815480b716dc00040518b620002024c0830001011e0028098808b021c000404386660002020c0050ff900ee00281ec806f00142484013800a004a01ac005059100c601d8000805300140c8402380ba008a012c12f0001007e044800080330cb40004017808e0002006c005091d001e02e8016800b000402f8001000a24fc0724005800a04640078018800b0004006807f007e113c0c288ed000201742b785d10ad216242b885610b32003403f803f0d62011c1968005033e04d401281ad000e00f40b281390156040456380b3003e29fc02480fa803f000431e83630d82076c2d8848902e2024c00d895505a90066000805d0d62001431e8363127e0cb401a86c10612035c4d88037126a078c55d400b820606c40054011927e0002006c0750289001609c800100ba00c409680050d82003403a8019001e00d40148401003e0c240b2801100ee0cb44c6863d0292048c4d183630606035c16b830509760d541d1850f04d500c600080050d82003403a8019001e00d40148401003e0c240b2801100ee00c4487884d131a07dc091806a8063000400c8309001a01dc1968031121d00a602e800106120cc41cf809101ae0c1200fc00107e20564323812f03410066000800d00ea001400c83f100b6056200cc00100ea00340b2807f007e04640088145015600940fd401182f20512006c00101160514008800d0002003c360807f007e04d408c831300f10036008800f000a003405980ab0192080c08c400d800200440ed800f000a1b04477840102b200340228043003201ec00088ef01ea04b4296810f0142036c4928497098604ec0bb862a8033043c0508b3101de192412980db0471003600080f511de006400881db000a1b04066852d0002043c199881306ae05b455f8a8d090611ec0068211080a078200cc0010022076c007800500fe00fc02383eb0032007c01280f900c615bc2e881190166039456380aa803f000400881db008e243c360833315a60234066863d003e0d8c15f802903020824144825702b900a6000800f00fe00fc03c811880330004008811506860e6456986c100321ac421284f700360c1c1e6401b92f60002008c139002100661cc811511e9004600080610d8200a403e8331025e0e7c01a801b030e020400c804301ee094c008401b80020e7c097800500360a9c03280f700322a2c1f58ab30412074c24d82aa80370004038803511de0e7c0978331000a1b04323805107de0254300804106ee026c078816f0036093416281f90fa9026e000812f012a027400c8a8b07d629cc13c809a813b00041cf812f000a28fc26c80f700322a2c1f58283013707e41624071800200d41cf812f06620014360807107de0da404a818101e60a041438a8b01ed025600081d70572094c157407180020e7c09782a700e2079203ec0050802056403e80770156000400280b301ca057c1c6851706461a1c30a8997024a110c3eb407d8002001454b8271121e017a014c0ab00fa00a40d5803c80530394002838d00ee10040ac8029012a00f2014c001000a0564569832d0d8201fc01f863d061227541b180150606035c50a8028812b0004002807f007e123404a82910a2e289c0b44041800200140204095800a02ca020c18d0081) (ReplayFast.packedGroup 4 0x2cc03f80ab04be008400780330a02022c0af895900e615c41df803c8013004c0b2800911f60464012800b827202ac276807f021202ec4ac400982ca00cc03f8309134626dc169803d068a104405840078272002403080070a62000c009816500760ad4040400982720074298800700661442003c0491346001c01f81390012007c0a28003001e02ac04380390231001e0038013008605ec01e4007827200a400e8531000e004c017800d02b2100402083ed001606a2017c02f000f097c09c802d003a0024298804700420c2c041800700dd00a60ba80290087002400f81390026000c0048041008e05140558015011600b4018804301120bc2012c0350289007609c80250012012c00f804101561b0409a804f09d604644db830905a60d2400e89f6809f04e400480ab003e051403f8a410ae217740188041005a010c02281c9009e00ac0018015011604d4360866f0a7214fc2ea82eb05e611b4457815f00ea0462027c139001200c400f81450026010401680ab00fe022c0228a410392245a01fc25f007e0084000404b801200d40234025804a0126027804a808704e4092801f015601fc02e808b05de0512012c139008604940098027005e051401280ab034a067c177807e80870124021404b80020102017c009004e011c01740498092)) (q (ReplayFast.packedGroup 3 0x15c42b089a312b600f2002c007000a01f401d86c1011e004c01a8145023201fc072808b001629040b285690032053457b85d28003001c09c82b10012004c055807f0166003408c801701ca00040a2808b12b215c42f385dd0032057c01b83fd002210f44ab85d309d20c7c211894b0ab100660038139001a046400b80e5015601fc000808b028a25642b4858900f215c42b080b3000601ac03281c900b600c4501813d00461aec1f44017801a005c0008144802f04e400380ab034a01fc4ac85710bce15a41e7800d023201f405980050882220447e8a9d0822174c00b804d05aa11c400c801b161d00360038139026a) (q (ReplayFast.packedGroup 1 0x1840038031015601fc0458015005601a42b885690b56162403c8045039207c2003c00505ce015a002c005001e009c047801300fe057c0a2808b12b2) (ReplayFast.packedGroup 0 0x1281390002001401680130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17751 : (runProg 6 (evenMask 217) (s17751,get4 s17751 0) p17751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h66 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s17751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7433 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 (R u91 Z1293 91) 121),(R (R Z2485 u80 80) u104 104),Z3881⟩,⟨Z348,Z1536,Z2857,(R Z5749 u56 56)⟩,⟨Z680,(R u101 Z1896 101),Z3199,Z6746⟩,⟨Z1016,(R u108 (R Z2271 u100 100) 108),Z3412,(R Z7010 u104 104)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1380 91),Z2594,(R Z4792 u8 8)⟩,⟨(R u65 Z437 65),(R u91 Z1586 91),(R u121 Z2939 121),(R Z6072 u104 104)⟩,⟨Z722,(R u37 Z1971 37),Z3245,(R (R Z6788 u16 16) u80 80)⟩,⟨(R u21 Z1096 21),(R u101 Z2320 101),Z3524,(R (R Z7077 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7662 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1421 91),(R u37 (R u21 Z2710 21) 37),(R Z5095 u86 86)⟩,⟨(R u91 Z548 91),Z1645,(R u57 (R u27 Z3014 27) 57),(R (R (R Z6318 u16 16) u80 80) u104 104)⟩,⟨(R u65 Z859 65),(R u121 Z2109 121),Z3291,Z6869⟩,⟨Z1112,Z2366,Z3668,(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨Z247,Z1501,(R Z2802 u86 86),(R Z5412 u56 56)⟩,⟨(R Z639 u5 5),(R (R Z1815 u97 97) u100 100),(R u121 Z3144 121),Z6713⟩,⟨(R (R Z935 u66 66) u86 86),(R u108 Z2197 108),Z3326,(R (R Z6935 u16 16) u80 80)⟩,⟨(R Z1195 u85 85),Z2421,Z3810,(R (R Z7306 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7439 u16 16) u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1344,(R u121 Z2525 121),(R (R Z3991 u8 8) u86 86)⟩,⟨Z380,(R Z1547 u86 86),Z2894,(R Z5863 u56 56)⟩,⟨Z690,(R u101 (R u98 Z1937 98) 101),Z3204,Z6761⟩,⟨Z1027,(R u108 (R Z2275 u100 100) 108),Z3441,(R Z7015 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7478 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1384 91),(R Z2642 u116 116),(R (R Z4885 u8 8) u56 56)⟩,⟨(R u65 Z450 65),(R u91 Z1596 91),(R u121 Z2943 121),(R (R Z6234 u16 16) u80 80)⟩,⟨Z744,(R u101 Z1995 101),Z3258,Z6795⟩,⟨(R u21 Z1100 21),Z2332,Z3547,Z7140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7771 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1428 91),(R u101 Z2734 101),Z5120⟩,⟨(R u91 Z557 91),(R Z1656 u80 80),(R u121 (R u91 Z3041 91) 121),(R (R Z6326 u16 16) u80 80)⟩,⟨Z904,(R u108 (R u98 Z2145 98) 108),Z3300,Z6875⟩,⟨Z1148,Z2377,Z3694,(R Z7270 u104 104)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1506,(R Z2827 u56 56),(R Z5443 u86 86)⟩,⟨(R Z644 u5 5),(R u52 (R u36 Z1837 36) 52),Z3158,Z6725⟩,⟨(R u91 Z971 91),(R u108 Z2203 108),Z3372,(R (R Z6941 u16 16) u80 80)⟩,⟨Z1201,Z2431,Z3817,(R (R (R Z7403 u16 16) u80 80) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7456 u16 16) u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1352,Z2541,(R Z4254 u86 86)⟩,⟨(R (R Z401 u80 80) u104 104),(R Z1551 u86 86),(R (R Z2908 u104 104) u116 116),Z5958⟩,⟨Z704,(R u101 Z1941 101),Z3208,Z6774⟩,⟨(R Z1038 u116 116),(R u37 Z2291 37),Z3449,Z7029⟩⟩,⟨⟨⟨Z88,(R (R Z7486 u16 16) u80 80),Z88,Z88⟩,(R u91 Z1389 91),(R u52 (R u36 Z2657 36) 52),(R Z5038 u56 56)⟩,⟨Z484,Z1606,(R u121 Z2974 121),(R (R Z6294 u16 16) u80 80)⟩,⟨Z768,(R u101 Z1999 101),Z3264,Z6804⟩,⟨(R u21 Z1104 21),Z2348,Z3575,(R Z7180 u104 104)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7789,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u21 Z1455 21),Z2762,(R Z5144 u56 56)⟩,⟨Z593,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z3105,(R (R Z6332 u16 16) u80 80)⟩,⟨Z909,(R u108 (R u98 Z2154 98) 108),Z3307,(R Z6893 u104 104)⟩,⟨(R u21 Z1164 21),Z2392,Z3746,(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨Z300,Z1512,Z2837,(R Z5538 u56 56)⟩,⟨Z666,(R u37 Z1883 37),Z3188,(R (R Z6733 u16 16) u80 80)⟩,⟨(R u91 Z980 91),(R u108 Z2250 108),Z3378,(R Z6951 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2435,Z3824,(R (R Z7409 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,(R u98 Z2584 98),(R Z4761 u8 8)⟩,⟨(R (R Z405 u80 80) u104 104),(R u27 Z1572 27),(R u121 Z2931 121),(R (R Z5972 u16 16) u80 80)⟩,⟨Z717,(R u37 Z1961 37),Z3233,(R (R Z6782 u16 16) u80 80)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u101 Z2311 101),Z3495,(R (R Z7071 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7509,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1393 91),(R (R u52 Z2669 52) u56 56),(R Z5084 u56 56)⟩,⟨(R Z509 u66 66),Z1634,(R u121 Z2981 121),(R (R Z6313 u16 16) u80 80)⟩,⟨(R Z774 u80 80),(R u121 Z2096 121),Z3271,Z6834⟩,⟨Z1108,(R Z2354 u38 38),Z3661,(R (R Z7193 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),(R Z7811 u104 104),(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,(R Z1494 u85 85),(R Z2778 u38 38),(R Z5187 u56 56)⟩,⟨(R u108 Z606 108),Z1765,(R u121 Z3137 121),Z6354⟩,⟨(R (R Z930 u66 66) u86 86),(R u98 Z2160 98),Z3314,(R (R Z6917 u16 16) u80 80)⟩,⟨Z1183,Z2406,Z3752,(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨(R Z326 u5 5),Z1527,Z2853,Z5587⟩,⟨Z671,(R u101 Z1891 101),Z3195,(R Z6740 u104 104)⟩,⟨Z1001,(R u108 Z2256 108),Z3385,Z6979⟩,⟨Z1237,Z2449,Z3861,(R (R Z7428 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7435 u16 16) u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 (R u91 Z1295 91) 121),(R u121 Z2516 121),Z3883⟩,⟨Z349,Z1538,Z2858,(R Z5847 u56 56)⟩,⟨Z681,(R u101 Z1901 101),Z3201,(R (R Z6749 u16 16) u80 80)⟩,⟨Z1018,(R u108 Z2272 108),Z3415,(R Z7011 u104 104)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z7474 u16 16) u80 80),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u91 Z1381 91),(R u52 Z2600 52),(R (R Z4795 u8 8) u56 56)⟩,⟨(R u65 Z441 65),(R u91 Z1590 91),(R u121 Z2940 121),Z6090⟩,⟨(R Z723 u80 80),(R u37 Z1972 37),Z3246,(R (R Z6790 u16 16) u80 80)⟩,⟨(R u21 Z1097 21),(R u101 Z2322 101),Z3525,(R (R Z7079 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7664 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1422 91),(R u37 (R u21 Z2716 21) 37),(R Z5100 u86 86)⟩,⟨(R u91 Z550 91),Z1647,(R u121 (R u91 Z3029 91) 121),(R (R (R Z6319 u16 16) u80 80) u104 104)⟩,⟨(R u65 Z866 65),(R Z2112 u97 97),Z3295,Z6871⟩,⟨Z1113,Z2368,Z3670,(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z1502,(R Z2803 u86 86),(R (R Z5427 u56 56) u86 86)⟩,⟨(R Z640 u5 5),(R Z1817 u97 97),(R u121 Z3149 121),(R (R Z6716 u16 16) u80 80)⟩,⟨(R u91 Z964 91),(R u108 Z2198 108),Z3327,(R (R Z6937 u16 16) u80 80)⟩,⟨(R Z1196 u85 85),Z2427,Z3811,(R Z7335 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7441 u16 16) u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1345,(R u121 Z2529 121),(R (R Z4035 u8 8) u56 56)⟩,⟨Z382,(R Z1548 u86 86),Z2900,(R Z5869 u56 56)⟩,⟨Z691,(R u101 (R u98 Z1938 98) 101),Z3205,Z6762⟩,⟨Z1029,Z2276,Z3443,Z7022⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7480 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1385 91),(R Z2644 u116 116),(R Z4886 u8 8)⟩,⟨Z455,(R u91 Z1597 91),(R u121 Z2945 121),(R (R Z6236 u16 16) u80 80)⟩,⟨Z761,(R u101 Z1996 101),Z3259,Z6800⟩,⟨(R u21 Z1101 21),Z2339,Z3550,(R Z7151 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7773 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1429 91),(R u101 Z2738 101),Z5127⟩,⟨(R u91 Z558 91),(R Z1657 u80 80),(R Z3075 u44 44),(R (R Z6328 u16 16) u80 80)⟩,⟨Z905,(R u108 Z2147 108),Z3301,Z6876⟩,⟨(R u21 Z1151 21),Z2379,Z3696,Z7278⟩⟩,⟨⟨(R Z295 u66 66),Z1507,(R Z2829 u56 56),(R (R Z5477 u56 56) u86 86)⟩,⟨Z645,(R u37 Z1879 37),Z3172,Z6726⟩,⟨(R u91 Z973 91),(R u108 Z2205 108),Z3373,(R (R Z6943 u16 16) u80 80)⟩,⟨Z1212,Z2432,Z3818,(R (R Z7405 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7458 u16 16) u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1355,(R u52 Z2554 52),(R (R Z4355 u56 56) u86 86)⟩,⟨(R Z402 u104 104),(R Z1552 u86 86),(R (R Z2910 u104 104) u116 116),Z5960⟩,⟨Z705,Z1958,Z3210,Z6776⟩,⟨(R Z1041 u116 116),(R u101 Z2304 101),Z3488,(R (R Z7038 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7487 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1390 91),(R u52 (R u36 Z2661 36) 52),(R Z5073 u86 86)⟩,⟨Z491,Z1617,(R u121 Z2977 121),(R (R Z6302 u16 16) u80 80)⟩,⟨Z770,(R u101 Z2000 101),Z3265,Z6823⟩,⟨(R u21 Z1105 21),(R Z2350 u38 38),Z3613,(R (R Z7188 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z7805 u104 104),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1476,(R (R Z2774 u38 38) u56 56),Z5172⟩,⟨(R u108 Z595 108),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R u57 Z3117 57),(R (R Z6338 u16 16) u80 80)⟩,⟨Z913,(R u108 Z2155 108),Z3311,Z6896⟩,⟨Z1180,Z2398,Z3747,(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z1513,Z2839,Z5552⟩,⟨Z668,(R u37 Z1885 37),Z3192,Z6734⟩,⟨Z985,(R u108 Z2252 108),Z3380,Z6953⟩,⟨(R (R Z1227 u8 8) u56 56),Z2437,Z3854,(R (R Z7423 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1377 27),(R u98 Z2586 98),(R (R Z4764 u8 8) u56 56)⟩,⟨Z406,(R u91 Z1580 91),(R u121 Z2935 121),(R (R Z6042 u16 16) u80 80)⟩,⟨(R Z719 u80 80),(R u37 Z1962 37),Z3234,(R (R Z6784 u16 16) u80 80)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u101 Z2313 101),Z3496,(R (R Z7073 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7540 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1399 27),Z2700,(R Z5089 u86 86)⟩,⟨(R Z510 u66 66),Z1636,(R u121 Z2982 121),(R (R Z6314 u16 16) u80 80)⟩,⟨(R Z775 u80 80),(R u121 Z2100 121),Z3274,Z6850⟩,⟨Z1109,(R Z2355 u38 38),Z3663,(R (R (R Z7194 u16 16) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z7815 u104 104),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1495 u85 85),(R (R Z2779 u38 38) u56 56),(R Z5316 u86 86)⟩,⟨(R u108 Z607 108),(R (R Z1812 u97 97) u100 100),(R u121 Z3138 121),(R Z6464 u104 104)⟩,⟨(R (R Z932 u66 66) u86 86),(R u98 Z2161 98),Z3315,(R Z6924 u104 104)⟩,⟨Z1184,Z2407,Z3754,(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨Z331,Z1529,Z2854,(R Z5734 u56 56)⟩,⟨Z676,(R u101 Z1892 101),Z3196,Z6742⟩,⟨(R u52 Z1002 52),(R u108 Z2259 108),Z3386,Z6983⟩,⟨Z1246,(R u108 Z2462 108),Z3866,(R (R Z7429 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u121 Z2519 121),(R Z3986 u8 8)⟩,⟨Z350,Z1542,Z2887,(R Z5848 u56 56)⟩,⟨Z688,(R u101 (R Z1904 u97 97) 101),Z3202,Z6750⟩,⟨Z1021,(R u108 (R Z2273 u100 100) 108),Z3418,(R Z7013 u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7476 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1382 91),Z2632,(R (R Z4799 u8 8) u86 86)⟩,⟨(R u65 Z443 65),(R u91 Z1591 91),(R u121 Z2941 121),(R (R Z6110 u16 16) u80 80)⟩,⟨Z724,(R u37 Z1973 37),Z3251,(R (R Z6791 u16 16) u80 80)⟩,⟨(R u21 Z1098 21),Z2325,Z3545,(R (R Z7080 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7680,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1425 91),(R u101 Z2729 101),Z5115⟩,⟨(R u91 Z554 91),Z1650,(R u121 (R u91 Z3038 91) 121),(R (R (R Z6320 u16 16) u80 80) u104 104)⟩,⟨(R Z878 u85 85),Z2117,Z3296,Z6872⟩,⟨Z1114,Z2374,Z3689,(R Z7207 u104 104)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z1503,(R Z2804 u86 86),(R Z5431 u86 86)⟩,⟨(R Z642 u5 5),(R u52 (R u36 Z1824 36) 52),(R u121 Z3150 121),Z6717⟩,⟨(R u91 Z967 91),(R u108 Z2200 108),Z3351,(R (R (R Z6938 u16 16) u80 80) u104 104)⟩,⟨(R Z1197 u85 85),Z2429,Z3814,(R Z7374 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1350,(R u121 Z2532 121),Z4138⟩,⟨Z385,Z1549,(R (R Z2906 u104 104) u116 116),(R Z5870 u56 56)⟩,⟨Z702,(R u101 Z1939 101),Z3206,(R (R Z6764 u16 16) u80 80)⟩,⟨Z1032,(R u37 Z2278 37),Z3446,Z7024⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7481 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1387 91),(R u52 Z2651 52),(R Z4887 u8 8)⟩,⟨Z462,(R u91 Z1598 91),(R u57 Z2947 57),(R Z6262 u104 104)⟩,⟨Z764,(R u101 Z1997 101),Z3260,Z6801⟩,⟨(R u21 Z1102 21),Z2342,Z3551,Z7165⟩⟩,⟨⟨⟨Z139,(R Z7774 u104 104),Z139,Z139⟩,Z1446,(R u101 Z2740 101),Z5131⟩,⟨Z560,(R Z1658 u80 80),(R u108 Z3097 108),(R (R Z6329 u16 16) u80 80)⟩,⟨Z906,(R u98 Z2148 98),Z3302,Z6877⟩,⟨(R u21 Z1152 21),Z2380,Z3742,Z7281⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1508,(R Z2830 u56 56),(R (R Z5490 u56 56) u86 86)⟩,⟨Z656,(R u37 Z1880 37),Z3178,Z6729⟩,⟨(R u91 Z977 91),Z2214,Z3375,(R (R Z6944 u16 16) u80 80)⟩,⟨(R Z1222 u8 8),Z2433,Z3820,(R (R Z7406 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z7459 u16 16) u80 80),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1356,(R u98 Z2573 98),Z4671⟩,⟨(R (R Z403 u80 80) u104 104),(R u27 Z1558 27),(R (R Z2911 u104 104) u116 116),Z5964⟩,⟨Z707,(R u37 Z1959 37),Z3211,(R (R Z6779 u16 16) u80 80)⟩,⟨(R u21 Z1051 21),(R u101 Z2307 101),Z3489,(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7504 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1391 91),(R u52 (R u36 Z2663 36) 52),Z5077⟩,⟨(R Z506 u66 66),Z1621,(R u121 Z2978 121),(R (R Z6306 u16 16) u80 80)⟩,⟨(R Z772 u80 80),(R (R (R Z2035 u8 8) u38 38) u56 56),Z3268,Z6824⟩,⟨Z1106,(R Z2351 u38 38),Z3614,(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z7806 u104 104),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1477,(R (R Z2776 u38 38) u56 56),Z5175⟩,⟨(R u108 Z600 108),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R u121 Z3132 121),(R (R Z6342 u16 16) u80 80)⟩,⟨Z918,(R u108 (R u98 Z2157 98) 108),Z3312,(R (R Z6902 u16 16) u80 80)⟩,⟨Z1181,Z2403,Z3749,(R (R Z7298 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z1514,Z2841,Z5557⟩,⟨Z669,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3193,Z6737⟩,⟨Z989,(R u108 Z2253 108),Z3382,Z6956⟩,⟨Z1233,Z2438,Z3858,(R (R Z7425 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1378 91),(R u98 Z2587 98),(R (R Z4780 u8 8) u56 56)⟩,⟨(R u1 Z411 1),(R u91 Z1584 91),(R u121 Z2936 121),(R (R Z6044 u16 16) u80 80)⟩,⟨(R Z720 u80 80),(R u37 Z1969 37),Z3239,(R (R (R Z6785 u16 16) u80 80) u104 104)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u101 Z2316 101),Z3517,(R (R (R Z7074 u16 16) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7544 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1401 27),(R u37 Z2703 37),(R Z5090 u86 86)⟩,⟨(R Z511 u66 66),Z1641,(R u57 (R u27 Z3003 27) 57),(R (R Z6316 u16 16) u80 80)⟩,⟨Z830,(R u121 Z2102 121),Z3277,Z6854⟩,⟨Z1110,Z2356,Z3665,(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z7835,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1499 u85 85),Z2780,(R Z5399 u56 56)⟩,⟨(R u108 Z611 108),(R (R Z1813 u97 97) u100 100),(R u121 Z3142 121),(R Z6618 u104 104)⟩,⟨(R Z933 u66 66),(R u98 Z2163 98),Z3316,(R (R Z6932 u16 16) u80 80)⟩,⟨Z1193,Z2418,Z3756,(R (R Z7304 u16 16) u80 80)⟩⟩,⟨⟨Z334,Z1532,Z2855,(R Z5747 u56 56)⟩,⟨Z678,(R u101 Z1893 101),Z3197,Z6743⟩,⟨(R u52 Z1005 52),(R u108 Z2262 108),Z3388,(R Z7001 u104 104)⟩,⟨(R Z1249 u86 86),(R u108 Z2467 108),Z3868,(R (R Z7431 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7438 u16 16) u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1324,(R u121 Z2523 121),(R Z3987 u8 8)⟩,⟨Z352,Z1545,Z2889,(R Z5849 u56 56)⟩,⟨Z689,(R u101 (R u98 Z1936 98) 101),Z3203,Z6759⟩,⟨Z1026,(R u108 (R Z2274 u100 100) 108),Z3432,(R Z7014 u104 104)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7477 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1383 91),Z2639,(R (R (R Z4809 u8 8) u56 56) u86 86)⟩,⟨(R u65 Z447 65),(R u91 Z1592 91),(R u121 Z2942 121),(R (R Z6174 u16 16) u80 80)⟩,⟨Z739,(R u37 Z1974 37),Z3252,(R (R Z6792 u16 16) u80 80)⟩,⟨(R u21 Z1099 21),Z2329,Z3546,(R Z7137 u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7770 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1426 91),(R u101 Z2732 101),Z5116⟩,⟨(R u91 Z555 91),(R Z1655 u80 80),(R u121 (R u91 Z3040 91) 121),(R (R Z6325 u16 16) u80 80)⟩,⟨Z883,(R u108 Z2144 108),Z3298,Z6873⟩,⟨Z1115,Z2376,Z3690,(R Z7266 u104 104)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z1505,Z2806,(R Z5432 u86 86)⟩,⟨(R Z643 u5 5),(R u52 (R u36 Z1828 36) 52),Z3155,(R Z6723 u104 104)⟩,⟨(R u91 Z970 91),(R u108 Z2201 108),Z3352,(R (R Z6940 u16 16) u80 80)⟩,⟨(R Z1198 u85 85),Z2430,Z3816,(R (R Z7402 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7455 u16 16) u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1351,(R Z2537 u97 97),(R Z4174 u56 56)⟩,⟨Z391,(R Z1550 u86 86),(R Z2907 u116 116),(R Z5871 u56 56)⟩,⟨Z703,(R u101 Z1940 101),Z3207,(R Z6771 u104 104)⟩,⟨(R Z1037 u116 116),(R u37 Z2285 37),Z3447,Z7025⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7482 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1388 91),(R u52 (R u36 Z2655 36) 52),(R Z4888 u8 8)⟩,⟨Z480,Z1603,(R u121 Z2973 121),(R Z6264 u104 104)⟩,⟨Z765,(R u101 Z1998 101),Z3262,Z6803⟩,⟨(R u21 Z1103 21),Z2345,Z3572,(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,(R Z7775 u104 104),Z141,Z141⟩,Z1447,Z2753,Z5141⟩,⟨(R (R Z590 u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),(R Z3100 u116 116),(R (R Z6330 u16 16) u80 80)⟩,⟨Z908,(R u98 Z2152 98),Z3304,(R (R Z6886 u16 16) u80 80)⟩,⟨Z1158,Z2382,Z3743,(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1511,(R Z2831 u56 56),(R Z5506 u86 86)⟩,⟨Z665,(R u37 Z1882 37),Z3187,Z6731⟩,⟨(R u91 Z979 91),Z2222,Z3376,Z6947⟩,⟨(R (R Z1224 u8 8) u56 56),Z2434,Z3823,(R (R Z7408 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7460 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1357,(R u98 Z2577 98),(R (R Z4753 u8 8) u86 86)⟩,⟨(R (R Z404 u80 80) u104 104),(R u27 Z1560 27),(R u121 Z2930 121),(R (R Z5970 u16 16) u80 80)⟩,⟨Z714,(R u37 Z1960 37),Z3219,(R (R Z6781 u16 16) u80 80)⟩,⟨(R u21 Z1053 21),(R u101 Z2310 101),Z3491,(R (R Z7070 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7506,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1392 91),(R u52 (R u36 Z2667 36) 52),Z5081⟩,⟨(R Z507 u66 66),(R Z1629 u16 16),(R u121 Z2980 121),(R (R Z6308 u16 16) u80 80)⟩,⟨(R Z773 u80 80),(R u121 Z2093 121),Z3270,Z6833⟩,⟨Z1107,(R Z2353 u38 38),Z3616,(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z7810 u104 104),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1483,(R (R Z2777 u38 38) u56 56),Z5176⟩,⟨Z605,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u121 Z3136 121),(R (R Z6346 u16 16) u80 80)⟩,⟨Z924,(R u108 (R u98 Z2158 98) 108),Z3313,(R Z6909 u104 104)⟩,⟨Z1182,Z2404,Z3750,(R (R (R Z7299 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z1517,Z2850,Z5570⟩,⟨Z670,(R u101 Z1889 101),Z3194,Z6739⟩,⟨Z1000,(R u108 Z2255 108),Z3384,(R Z6974 u104 104)⟩,⟨Z1235,Z2443,Z3860,(R (R (R Z7426 u16 16) u80 80) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1379 91),(R Z2589 u116 116),(R (R Z4784 u8 8) u86 86)⟩,⟨(R u65 Z434 65),(R u91 Z1585 91),(R u121 Z2938 121),(R Z6070 u104 104)⟩,⟨(R Z721 u80 80),(R u37 Z1970 37),Z3240,(R (R Z6787 u16 16) u80 80)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u101 Z2317 101),Z3519,(R (R Z7076 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7554,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1404 27),(R u37 Z2708 37),(R Z5091 u86 86)⟩,⟨(R u91 Z544 91),Z1643,(R u57 (R u27 Z3012 27) 57),(R (R (R Z6317 u16 16) u80 80) u104 104)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3283,(R Z6858 u104 104)⟩,⟨Z1111,Z2362,Z3666,(R (R Z7197 u16 16) u80 80)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z1500,Z2800,(R Z5408 u56 56)⟩,⟨(R Z612 u80 80),(R (R Z1814 u97 97) u100 100),(R u121 Z3143 121),(R Z6628 u104 104)⟩,⟨(R (R Z934 u66 66) u86 86),Z2170,Z3321,(R (R Z6934 u16 16) u80 80)⟩,⟨Z1194,Z2420,Z3794,(R (R Z7305 u16 16) u80 80)⟩⟩,⟨⟨Z347,Z1533,Z2856,(R Z5748 u56 56)⟩,⟨Z679,(R u101 Z1895 101),Z3198,Z6745⟩,⟨(R u52 Z1008 52),(R u108 (R Z2270 u100 100) 108),Z3390,Z7006⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u108 Z2473 108),Z3880,(R (R Z7432 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17751 ok17751)
