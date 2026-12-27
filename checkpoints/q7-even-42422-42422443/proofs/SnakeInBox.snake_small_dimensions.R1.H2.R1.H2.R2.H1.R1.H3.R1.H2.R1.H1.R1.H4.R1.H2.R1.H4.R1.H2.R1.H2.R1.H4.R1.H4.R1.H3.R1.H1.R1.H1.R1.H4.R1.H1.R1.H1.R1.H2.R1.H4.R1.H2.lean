import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 15101075601) (lf 9372080982320913285148) (lf 15101075601) (lf 15101075601)) (node (lf 11658630516849915559964) (lf 140746078945331) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1099004218327990436) (lf 8117360110635189665818) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740205152082650513412) (lf 3457381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339370061861) (lf 9298276000423524368428) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646789) (lf 6493992579054663139336) (lf 1646789) (lf 1646789)) (node (lf 9372026984762366017710) (lf 1153029265336959044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1008892088102420508) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 882803942382665736) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 738667310071709708) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259515448)) (node (node (lf 85232590957988797898440714) (lf 1144050654458658936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417815) (lf 1112518860265586708) (lf 417815) (lf 417815)) (node (lf 12839492372788973043740) (lf 107761669537806) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304359002337))) (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 7379508369780556333096) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 17180917811) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 8781641055673546145818) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206980094170578948) (lf 3359091) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 828759099802157192) (lf 9298167918430513791028) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925339) (lf 107761266884616) (lf 1925339) (lf 1925339)) (node (lf 958515) (lf 1071986461069115472) (lf 958515) (lf 958515))) (node (node (lf 99516339658901) (lf 1026913083681701928) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369129474381430828) (lf 806234502648332300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134423) (lf 8781532961585907662860) (lf 14430134423) (lf 14430134423)) (lf 16846119099)) (node (node (lf 51129237069845) (lf 9297870667660967264284) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361316282518) (lf 10335739930) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510305311) (lf 9445795893325266255886) (lf 6510305311) (lf 6510305311)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 1117024660258488360) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559289) (lf 8781280757807751200776) (lf 17248559289) (lf 17248559289)) (node (lf 1639378441399468076) (lf 9445615761434799013924) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 81605370723245044522893318) (lf 3211649) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7315267629) (lf 1117024661869101120) (lf 7315267629) (lf 7315267629)) (node (lf 1958095) (lf 9445795890026731372552) (lf 1958095) (lf 1958095)) (lf 1859795)) (node (node (lf 10671546515) (lf 1026919680751468596) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 1071955127001006092) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950537) (lf 5682263785514463297550) (lf 16711950537) (lf 16711950537)) (lf 141304224653533)) (node (node (lf 14832345229) (lf 1080958479038251036) (lf 14832345229) (lf 14832345229)) (node (lf 12416524441) (lf 1112496871911751728) (lf 12416524441) (lf 12416524441)) (node (lf 17248821469) (lf 792714903646765076) (lf 17248821469) (lf 17248821469)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 6912548903) (lf 9298023798844391161900) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276964839556) (lf 7231790284410349322248) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9298240007368015970476) (lf 8707746005082144538672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879456911) (lf 810742495423397932) (lf 11879456911) (lf 11879456911)) (node (lf 1062946280693858444) (lf 1135039062794535012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981902380739747986) (lf 8117234002149041668108) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549861)) (node (node (lf 84122774184073) (lf 1135017066924834888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 1062927585371848718) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 8781343811501069385742) (lf 16846135515) (lf 16846135515)) (lf 1153061708850118846)) (node (node (lf 10671595665) (lf 1080969474154692636) (lf 10671595665) (lf 10671595665)) (node (lf 3959857197) (lf 135802840023108) (lf 3959857197) (lf 3959857197)) (node (lf 64328745918533) (lf 120956211920916) (lf 64328745918533) (lf 64328745918533)) (lf 3375385)))) (node (node (node (node (lf 548869) (lf 3359023) (lf 548869) (lf 548869)) (node (lf 1008911880251736208) (lf 8264916051025648255006) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11658900736126092673052) (lf 14765416540) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1612353544697692198) (lf 882790194729222170) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920724719606218145828) (lf 1080987067548958766) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647235) (lf 90169080578056) (lf 647235) (lf 647235)) (node (lf 9372022478413690945710) (lf 9445723865418042146884) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004497941) (lf 1144000076923781148) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226767) (lf 74774777298952) (lf 12819226767) (lf 12819226767)) (node (lf 14832803989) (lf 8781388846397831544844) (lf 14832803989) (lf 14832803989)) (lf 17249018041)) (node (node (lf 120409073885339) (lf 1080949682676662296) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515687) (lf 738675004706947098) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 990869989521752078) (lf 139103322218709) (lf 139103322218709)) (lf 141304358904001))) (node (node (node (lf 89070240841860) (lf 3309885) (lf 89070240841860) (lf 89070240841860)) (node (lf 88255274414894044227608610) (lf 7379562412976084877352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9371810785588751483038) (lf 1153051255569743923) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846282987) (lf 140747824168986) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550774947) (lf 1144046258828066868) (lf 12550774947) (lf 12550774947)) (node (lf 13758931085) (lf 990866690986868744) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 130856648556636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136348821) (lf 810742500590780460) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 882782497342382092) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 1071933684510752780) (lf 14430150809) (lf 14430150809)) (lf 70926889492573)) (node (node (lf 1946329101) (lf 6862945485923151052828) (lf 1946329101) (lf 1946329101)) (node (lf 4362543145) (lf 792723697793630244) (lf 4362543145) (lf 4362543145)) (node (lf 8523571231) (lf 693635711844433940) (lf 8523571231) (lf 8523571231)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 7084360466799689891884) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 6051171642093026263048) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 1071946878650286116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113811198713999) (lf 85771570872331) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926403915789) (lf 1135039060915486792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076936) (lf 6051171644292049518604) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2007157)) (node (node (lf 14429642887) (lf 954865385248292922) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 806225706689396750) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008923978503880856) (lf 666610815545278478) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1153060609606910172)) (node (node (lf 2080595991) (lf 1080959578549895196) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 135801497845808) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8781442893991406600212) (lf 6913040483) (lf 6913040483)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (node (lf 11342766215) (lf 8265105209906579554348) (lf 11342766215) (lf 11342766215)) (node (lf 15503794311) (lf 8707529810309797806088) (lf 15503794311) (lf 15503794311)) (node (lf 69826438324271) (lf 1062946276331094064) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456905) (lf 131954280783936) (lf 11879456905) (lf 11879456905)) (node (lf 34637904994319) (lf 1466487) (lf 34637904994319) (lf 34637904994319)) (node (lf 46734814781461) (lf 9445399575458545303564) (lf 46734814781461) (lf 46734814781461)) (lf 16443547829)) (node (node (lf 12416393365) (lf 131955757809750) (lf 12416393365) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 792714901700608020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126020867820241050) (lf 738668409583337486) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70927023841377)) (node (node (lf 12953313433) (lf 8265096193911231774748) (lf 12953313433) (lf 12953313433)) (node (lf 8389091373) (lf 16577495108) (lf 8389091373) (lf 8389091373)) (node (lf 13134604257418382426148) (lf 130851816718356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522841)))) (node (node (node (node (lf 548871) (lf 3260721) (lf 548871) (lf 548871)) (node (lf 10699552943005363372067) (lf 1080966175753977886) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228243487) (lf 1153057309057876060) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 9445615755937240875034) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3309933) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 8412553066105004310580) (lf 101716705222821) (lf 101716705222821)) (node (lf 876611) (lf 7231916385199915925512) (lf 876611) (lf 876611)) (node (lf 141303419347121) (lf 9445804930211334963268) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83417800140907063963435012) (lf 1008893187614048286) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 12013600776) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 8117360102938608271372) (lf 134705007206597) (lf 134705007206597)) (lf 17114833147)) (node (node (lf 837756402579759250) (lf 1080987066072563736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 1112485875318915098) (lf 1466535) (lf 1466535)) (node (lf 139103053652125) (lf 1152999578523009038) (lf 139103053652125) (lf 139103053652125)) (lf 141304224555201))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608580) (lf 1080973873006575656) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362543153) (lf 5682227753418909384712) (lf 4362543153) (lf 4362543153)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 3506553) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128655344124076) (lf 9298167921729048674362) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472097415308) (lf 1152996279988125704) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 140753327095916) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 1008900884195442732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 98415686582284) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868617) (lf 8781641047976964751372) (lf 16711868617) (lf 16711868617)) (lf 8389566557)) (node (node (lf 10537361557) (lf 1080956280014962716) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 990890335318802468) (lf 8120639513) (lf 8120639513)) (node (lf 12913288357932333383710) (lf 7231862348601457147924) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 9297969755648862617644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953868501719538221060) (lf 8117206978352254140424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091565) (lf 8781641061171104284708) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837190414786694) (lf 16107307075) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15906250925) (lf 1080987070233313366) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 8117206980551277395980) (lf 5839167571) (lf 5839167571)) (lf 8389566565)) (node (node (lf 31337759285257) (lf 1144016569598197818) (lf 31337759285257) (lf 31337759285257)) (node (lf 8855301943827363070096) (lf 78070694699022) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867118911640) (lf 8781316789903305113614) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8658083951)) (node (node (lf 10551816850382935736334) (lf 8264952078723155656732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16845889723) (lf 11812134960) (lf 16845889723) (lf 16845889723)) (node (lf 15772459235) (lf 8707745989688981749780) (lf 15772459235) (lf 15772459235)) (lf 3293455))) (node (node (node (lf 1171591) (lf 3211615) (lf 1171591) (lf 1171591)) (node (lf 11745419399) (lf 1080987067414741036) (lf 11745419399) (lf 11745419399)) (node (lf 126457663258758) (lf 6493947543058389352456) (lf 126457663258758) (lf 126457663258758)) (node (lf 13503584176538181550126) (lf 8781641067768174051376) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 131951597060120) (lf 1812127763) (lf 1812127763)) (node (lf 61027123585039) (lf 666607515064238088) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 693631313797922828) (lf 64327135043605) (lf 64327135043605)) (lf 1040503)) (node (node (lf 12416393353) (lf 1135030261064368224) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319140) (lf 81371847065620) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605853) (lf 8781388847497343172622) (lf 68725718605853) (lf 68725718605853)) (lf 70927023611969)) (node (node (lf 15101075615) (lf 9371909845535072895004) (lf 15101075615) (lf 15101075615)) (node (lf 8389140533) (lf 135804450734160) (lf 8389140533) (lf 8389140533)) (node (lf 125909316706469) (lf 738675006653104154) (lf 125909316706469) (lf 125909316706469)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 1368227) (lf 7379472340983537303592) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 16577822828) (lf 12953575583) (lf 12953575583)) (node (lf 8255283307) (lf 1071941381092147226) (lf 8255283307) (lf 8255283307))) (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 828759099802173604) (lf 1080969475765305396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794253) (lf 8707655911099364409352) (lf 1794253) (lf 1794253)) (node (lf 1153054011731837104) (lf 1153042459476590672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516071190675) (lf 774711504548495400) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 1071955126732570632) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 882782498147827724) (lf 1761367) (lf 1761367)) (lf 17114816747)) (node (node (lf 981886983952621714) (lf 6862900449926877265948) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 990876586591281178) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 9445723835731228196878) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9482770506747171569856))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 9150593959243499175976) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 630578719991365640) (lf 141300197744817) (lf 141300197744817)) (node (lf 1639378441399517284) (lf 8117450188125295378468) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 1080973874617188416) (lf 3288703013) (lf 3288703013)) (node (lf 5436465167) (lf 9445723832432693313544) (lf 5436465167) (lf 5436465167)) (lf 2023603)) (node (node (lf 5838675991) (lf 1135001673762045996) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 12013633548) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950549) (lf 140746884644876) (lf 16711950549) (lf 16711950549)) (lf 141304224768221)) (node (node (lf 121506572230805) (lf 7084324429206577840156) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 16577232932) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 8707601874500905631764) (lf 8657838173) (lf 8657838173)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3293521) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855876) (lf 9297996777246626889772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964864197) (lf 9445372551661757775880) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139104127393965) (lf 140748495257636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956877) (lf 1134992876326379548) (lf 9731956877) (lf 9731956877)) (node (lf 97318390243469) (lf 1080990369439334496) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 5682263784414951669772) (lf 14698586323) (lf 14698586323)) (lf 16980582645)) (node (node (lf 10330428896601853558792) (lf 1135012668878323776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417827) (lf 9529876494) (lf 417827) (lf 417827)) (node (lf 745555) (lf 7231817309306648477710) (lf 745555) (lf 745555)) (lf 140204578824383)) (node (node (lf 10671546511) (lf 7084387479601361141788) (lf 10671546511) (lf 10671546511)) (node (lf 4362559541) (lf 1062946277069520944) (lf 4362559541) (lf 4362559541)) (node (lf 1053968771944571042) (lf 9932767252) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178773))) (node (node (node (lf 22541666164743) (lf 3342687) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384489) (lf 1080989266438029356) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 84671522357256) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 990899676335702084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 810733704497758236) (lf 14161191059) (lf 14161191059)) (node (lf 11879702671) (lf 806229004821676040) (lf 11879702671) (lf 11879702671)) (node (lf 14832804051) (lf 8781343810401557757964) (lf 14832804051) (lf 14832804051)) (lf 2089207)) (node (node (lf 50031738740763) (lf 136355549151352) (lf 50031738740763) (lf 50031738740763)) (node (lf 466995) (lf 9932529684) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701)) (lf 70926620958785)) (node (node (lf 15100780689) (lf 1080989265364287516) (lf 15100780689) (lf 15100780689)) (node (lf 3557138461) (lf 2023504) (lf 3557138461) (lf 3557138461)) (node (lf 134705543946405) (lf 8781388854094412939290) (lf 134705543946405) (lf 134705543946405)) (lf 3391779))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 864778000343957648) (lf 8412471989217083588638) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11658900736126495391788) (lf 140746079264848) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 9003074083391570215076) (lf 96767358402586) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205152083657170950) (lf 3408231) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 9372062976718496792620) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 7231862342004387381256) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 120959433146436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496403) (lf 131951865495580) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403519221903) (lf 882780301741817864) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 8117306059743079727116) (lf 117112149942421) (lf 117112149942421)) (lf 1693419988264583224)) (node (node (lf 85232590957989897410068490) (lf 1144052853481914492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 1071955127537877012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 8707745986390446866446) (lf 139103053766869) (lf 139103053766869)) (lf 141304359002305))) (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 8264952085320225423400) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 17180917879) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 9445723842328297963546) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988890263601156) (lf 3391859) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745468579) (lf 1080989266974900276) (lf 11745468579) (lf 11745468579)) (node (lf 128657491869900) (lf 8707745983091911983112) (lf 128657491869900) (lf 128657491869900)) (node (lf 974947) (lf 1153051255569743952) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 131952670801960) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369129474381414440) (lf 738667312688955404) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255893) (lf 9445615748240659480588) (lf 15101255893) (lf 15101255893)) (lf 9372081034554964132026)) (node (node (lf 1946378253) (lf 9371657643955939688476) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 16577151002) (lf 1515577) (lf 1515577)) (node (lf 8523620439) (lf 6051225691885624573972) (lf 8523620439) (lf 8523620439)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 1135039058768003112) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559281) (lf 9445363544462503018504) (lf 17248559281) (lf 17248559281)) (node (lf 132507057873125) (lf 990882084149657636) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 87420906365063) (lf 3277185) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926672416781) (lf 1135039060378615872) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695887) (lf 9445804897225986129928) (lf 1695887) (lf 1695887)) (lf 1859763)) (node (node (lf 14429642899) (lf 131953476108340) (lf 14429642899) (lf 14429642899)) (node (lf 132503030800529) (lf 1112519959240359948) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950489) (lf 6051198666989325418510) (lf 16711950489) (lf 16711950489)) (lf 139104664527069)) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622825) (lf 96762392371248) (lf 16711622825) (lf 16711622825)) (node (lf 1843421) (lf 8117360107336654782484) (lf 1843421) (lf 1843421)) (lf 3260685))) (node (node (node (lf 9666265043505212620807) (lf 3359063) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 6912598055) (lf 9371810775139363586092) (lf 6912598055) (lf 6912598055)) (node (lf 14430101705) (lf 666607517010395144) (lf 14430101705) (lf 14430101705)) (node (lf 9298226494919463764140) (lf 8781532981377116962864) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 131952938418187) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 1135043461646352504) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 10268893321) (lf 131955623592020) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 693635709898276884) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 9445426598155821203470) (lf 14832853147) (lf 14832853147)) (lf 1148555360443678910)) (node (node (lf 12953313437) (lf 9298023790048298139676) (lf 12953313437) (lf 12953313437)) (node (lf 3959857181) (lf 13153894451) (lf 3959857181) (lf 3959857181)) (node (lf 64328745918501) (lf 8707854076080038838292) (lf 64328745918501) (lf 64328745918501)) (lf 3408153)))) (node (node (node (node (lf 90119) (lf 3440943) (lf 90119) (lf 90119)) (node (lf 1008911880251703440) (lf 1080958479172468766) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 4362592303) (lf 14764925020) (lf 4362592303) (lf 4362592303)) (node (lf 1612353545167495206) (lf 107762474844186) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824421) (lf 1144046258425413678) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 8707601867903835865096) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46731190542357) (lf 810734804009386014) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 135798813491208) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 9445471633052583362572) (lf 16443416773) (lf 16443416773)) (lf 1153058410315284664)) (node (node (lf 102815008776339) (lf 6346391613663047041048) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 806234503587856410) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 9530114062) (lf 139103322218653) (lf 139103322218653)) (lf 141304224751857))) (node (node (node (lf 1089541) (lf 3326269) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 8265006128515753967656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1153051255569834092) (lf 1581121) (lf 1581121)) (node (lf 1958123) (lf 7231916400593078714404) (lf 1958123) (lf 1958123))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772115117) (lf 8265006138411358617658) (lf 15772115117) (lf 15772115117)) (node (lf 15906611405) (lf 9127460872) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 140752253354076) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 837764098355052588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524493969) (lf 882803942651101196) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255881) (lf 1152998479011381260) (lf 15101255881) (lf 15101255881)) (lf 8658067565)) (node (node (lf 51129237020685) (lf 7084306414808068325404) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 882803944261713956) (lf 4362543129) (lf 4362543129)) (node (lf 8523538463) (lf 8117261028144852451348) (lf 8523538463) (lf 8523538463)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8264952087519248678956) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (node (lf 132507057823949) (lf 1153011673150914596) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 85771571191836) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315234829) (lf 1144046260170244168) (lf 7315234829) (lf 7315234829)) (node (lf 184723389923400) (lf 6493893502061884063756) (lf 184723389923400) (lf 184723389923400)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 1008908580776837178) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 806234502782550030) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253227672) (lf 8117234003248553295886) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1139548161054703836)) (node (node (lf 2080595983) (lf 6862999529118679597084) (lf 2080595983) (lf 2080595983)) (node (lf 4228341787) (lf 990888681219186736) (lf 4228341787) (lf 4228341787)) (node (lf 6778806307) (lf 882786896194338836) (lf 6778806307) (lf 6778806307)) (lf 3211535))) (node (node (node (lf 1122439) (lf 3293533) (lf 1122439) (lf 1122439)) (node (lf 15503532199) (lf 1080981569856520236) (lf 15503532199) (lf 15503532199)) (node (lf 15503908999) (lf 8781316786604770230280) (lf 15503908999) (lf 15503908999)) (node (lf 13503584176538450182222) (lf 1071953475720052784) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 792713258540826760) (lf 1144031961552699459) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61027123601455) (lf 806221308240166920) (lf 61027123601455) (lf 61027123601455)) (node (lf 64327672045637) (lf 6051225687487578062860) (lf 64327672045637) (lf 64327672045637)) (lf 16443416757)) (node (node (lf 1253525) (lf 1144031962760986710) (lf 1253525) (lf 1253525)) (node (lf 101716973625493) (lf 792714906264010772) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 8117306060842591354894) (lf 1810525) (lf 1810525)) (lf 70927023841345)) (node (node (lf 15100797081) (lf 9298113862040845713436) (lf 15100797081) (lf 15100797081)) (node (lf 8389091357) (lf 1071964475467087940) (lf 8389091357) (lf 8389091357)) (node (lf 13134604253569890156580) (lf 140747421515796) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1080987066475216926) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 15838576691) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 990876586591518746) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 1080966177230372916) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 792708306576998408) (lf 876635) (lf 876635)) (node (lf 140753663541484) (lf 14764703824) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 83418980840616371656237074) (lf 131951999713310) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 9127780360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 96766418878476) (lf 121510330671253) (lf 121510330671253)) (lf 16980599019)) (node (node (lf 981871590655615122) (lf 1135039057694261272) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 84667764465690) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 120955809267726) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141303956250817))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552483) (lf 8265096200508301541416) (lf 95119098552483) (lf 95119098552483)) (node (lf 8657575985) (lf 6051162634893771505672) (lf 8657575985) (lf 8657575985)) (node (lf 68726792478821) (lf 8707655926492527198244) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344107682) (lf 1080989267377553466) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695823) (lf 120955406614536) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 140753461313646) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 1026915282704957484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849681) (lf 990868890009886732) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430052505) (lf 9445723834631716569100) (lf 14430052505) (lf 14430052505)) (lf 8389501021)) (node (node (lf 10537361549) (lf 9297915703657241051164) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 11006271524) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932064948254) (lf 738671708118220820) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3424519))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 9371756731943835041836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 78074452492296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057627309) (lf 9445723847825856102436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354318991) (lf 864776894858919964) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11611185293) (lf 9150621006130030886998) (lf 11611185293) (lf 11611185293)) (node (lf 6107603027) (lf 78074720927756) (lf 6107603027) (lf 6107603027)) (lf 7852564565)) (node (node (lf 10330428896601853558792) (lf 1008911879311720512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 98415820800014) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9445399576558056931342) (lf 1794139) (lf 1794139)) (lf 8658083903)) (node (node (lf 10671579287) (lf 1080962877084827676) (lf 10671579287) (lf 10671579287)) (node (lf 138001528610971) (lf 16577331248) (lf 138001528610971) (lf 138001528610971)) (node (lf 15369789603) (lf 8781532965983954173972) (lf 15369789603) (lf 15369789603)) (lf 3326223))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 9150593961442522431532) (lf 15503581351) (lf 15503581351)) (node (lf 126458200129670) (lf 7231817306008113594376) (lf 126458200129670) (lf 126458200129670)) (node (lf 132507192090855) (lf 129754184122416) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 82814444134824463330082835) (lf 711654512695427100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11142328850567662002214) (lf 806225706286743560) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12544200348022960848916) (lf 8117261023746805940236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 974951)) (node (node (lf 1253513) (lf 1144037460319125600) (lf 1253513) (lf 1253513)) (node (lf 1098979476296319124) (lf 135799618797588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057749) (lf 7231916388498450808846) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590881)) (node (node (lf 10537345169) (lf 8412724189696705167388) (lf 10537345169) (lf 10537345169)) (node (lf 4362444829) (lf 655411) (lf 4362444829) (lf 4362444829)) (node (lf 134706081079493) (lf 8117306067439661121562) (lf 134706081079493) (lf 134706081079493)) (lf 3293467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1859747) (lf 8264916056523206393896) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 15972810803) (lf 17114341567) (lf 17114341567)) (node (lf 7449960547) (lf 1153006175592775706) (lf 7449960547) (lf 7449960547))) (node (node (lf 122891) (lf 3309935) (lf 122891) (lf 122891)) (node (lf 792726454291169416) (lf 9298023803242437673012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925325) (lf 8781442887394336833544) (lf 1925325) (lf 1925325)) (node (lf 140753663541424) (lf 15838576720) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 99516339626131) (lf 864783497096069160) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622121) (lf 1112519958971924488) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540295949585891350) (lf 8117450174931155845132) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114816731)) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 990890334647713818) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 129751902421006) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9482770506746634698944))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 9298167911833444024360) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 8117197971152999383048) (lf 17248559295) (lf 17248559295)) (node (lf 1639370194860933164) (lf 107763145932836) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9961593097067773902854) (lf 3441021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 9298059838636526469184) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 129751499767816) (lf 909391) (lf 909391)) (lf 2056419)) (node (node (lf 10268893331) (lf 1144008873016803372) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 9396215820) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852233) (lf 8781713105571002810380) (lf 16711852233) (lf 16711852233)) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 7379472334386467536924) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 1062947929356861476) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 8781388850795878055956) (lf 8657838161) (lf 8657838161)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3342673) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 5682263782215928414216) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9298240007368016167116) (lf 882802289357127728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97316511015053) (lf 1134993975838007326) (lf 97316511015053) (lf 97316511015053)) (node (lf 130304007577765) (lf 1117024664016584800) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 6493920523659648335884) (lf 14698602707) (lf 14698602707)) (lf 16712114405)) (node (node (lf 1261038683667218440) (lf 1144019868133081152) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 417811) (lf 12013649934) (lf 417811) (lf 417811)) (node (lf 1007707) (lf 693632413309550606) (lf 1007707) (lf 1007707)) (lf 1153061709118619886)) (node (node (lf 12819095695) (lf 1080966175619760156) (lf 12819095695) (lf 12819095695)) (node (lf 4362559533) (lf 1112518862144634928) (lf 4362559533) (lf 4362559533)) (node (lf 1876069) (lf 1062930883168305172) (lf 1876069) (lf 1876069)) (lf 3195157))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1117024660526923820) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477224663142137864) (lf 8707556831907562078216) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507191861423) (lf 13153992772) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10403111059) (lf 837755302262030364) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 806234502379896840) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 9445426597056309575692) (lf 14295916741) (lf 14295916741)) (lf 2023655)) (node (node (lf 85231410240267290920763402) (lf 138554572406908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466967) (lf 12013699092) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 8707655914397899292686) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14167680482238421270592)) (node (node (lf 15101075613) (lf 1117024659453181980) (lf 15101075613) (lf 15101075613)) (node (lf 8389042221) (lf 129754385449040) (lf 8389042221) (lf 8389042221)) (node (lf 1099008066820260036) (lf 9445471640749164757018) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457315))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 155653) (lf 155653)) (node (lf 1008893188419813520) (lf 6641602572536254922782) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 11658900736126495326236) (lf 140754065293392) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1099008066820014244) (lf 8707655920994969059354) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205152083657170948) (lf 3457383) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 9372080991117006307372) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646729) (lf 738665111048454152) (lf 1646729) (lf 1646729)) (node (lf 9372026984762365821102) (lf 8707854102468317904964) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46730922074131) (lf 1116978479159509020) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745419407) (lf 74772159815688) (lf 11745419407) (lf 11745419407)) (node (lf 14832804037) (lf 90169349013516) (lf 14832804037) (lf 14832804037)) (lf 17249018101)) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 1112519959777230868) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 8781532962685419290638) (lf 121510733455517) (lf 121510733455517)) (lf 141304358969585))) (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1080962877890134056) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 17181892736) (lf 17114325167) (lf 17114325167)) (node (lf 1941739) (lf 129752707727386) (lf 1941739) (lf 1941739))) (node (node (lf 1206988891270258698) (lf 3473779) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550791341) (lf 9371972909123995729972) (lf 12550791341) (lf 12550791341)) (node (lf 14832738501) (lf 8781532959386884407304) (lf 14832738501) (lf 14832738501)) (node (lf 1007667) (lf 1153052355081388112) (lf 1007667) (lf 1007667))) (node (node (lf 117110136316053) (lf 1134999474738790440) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 792710503654096908) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150857) (lf 990868890010124300) (lf 14430150857) (lf 14430150857)) (lf 2072701)) (node (node (lf 51129237069837) (lf 6346436651858344083484) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 1062947928685772826) (lf 3825639449) (lf 3825639449)) (node (lf 6510272543) (lf 6493947549655459119124) (lf 6510272543) (lf 6510272543)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 1144046258022760488) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 5460875831733246869512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104396091627) (lf 11006509092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938927759) (lf 3309953) (lf 96217938927759) (lf 96217938927759)) (node (lf 3020201997) (lf 1144046259633373248) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 5460875833932270125068) (lf 16040714383) (lf 16040714383)) (lf 1728691)) (node (node (lf 10671546503) (lf 1135006071808557108) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 1153019920293822476) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711753881) (lf 6493920524759159963662) (lf 16711753881) (lf 16711753881)) (lf 1153060609606975724)) (node (node (lf 990878240020267148) (lf 9297933718055750565916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622809) (lf 98418102501424) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 96766955749396) (lf 17248821469) (lf 17248821469)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (node (lf 11342766243) (lf 1080973873275011116) (lf 11342766243) (lf 11342766243)) (node (lf 13893181575) (lf 8117233999950018412552) (lf 13893181575) (lf 13893181575)) (node (lf 9298240007367613317292) (lf 990888681219424304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316510998665) (lf 131952938606636) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189316623) (lf 1144050660901109880) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995625029) (lf 8707529812508821061644) (lf 51132995625029) (lf 51132995625029)) (lf 16980549813)) (node (node (lf 1253527) (lf 1135023663994601556) (lf 1253527) (lf 1253527)) (node (lf 1482805) (lf 806229005626982420) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 6493992582353198022670) (lf 14698569883) (lf 14698569883)) (lf 2105473)) (node (node (lf 15100797085) (lf 1080973872201269276) (lf 15100797085) (lf 15100797085)) (node (lf 8389091381) (lf 13154803780) (lf 8389091381) (lf 8389091381)) (node (lf 59930162274341) (lf 9445723839029763080212) (lf 59930162274341) (lf 59930162274341)) (lf 3473689)))) (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 1008911880117485712) (lf 9371720695450234617886) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 4362592287) (lf 16577691740) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 8707745992987516633114) (lf 16040911075) (lf 16040911075))) (node (node (lf 6198790635083801870468) (lf 3244397) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 7084387492795500675124) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 8781388844198808289288) (lf 876623) (lf 876623)) (node (lf 132507192107185) (lf 130855037943876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 837756401773658142) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452239) (lf 990890333439754248) (lf 16040452239) (lf 16040452239)) (node (lf 14295802005) (lf 7231916387398939181068) (lf 14295802005) (lf 14295802005)) (lf 8389615707)) (node (node (lf 120409073901723) (lf 1080958478769815576) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 792718200235491354) (lf 2023609) (lf 2023609)) (node (lf 139103053717709) (lf 1062927584633421838) (lf 139103053717709) (lf 139103053717709)) (lf 141304224751809))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 1080969474959999016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 5239505895649074839560) (lf 4362592305) (lf 4362592305)) (node (lf 1925347) (lf 792723699739787300) (lf 1925347) (lf 1925347))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266259734690) (lf 1080969476167958586) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832738445) (lf 1062924286098538504) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 9445804943405474496604) (lf 2056437) (lf 2056437))) (node (node (lf 7822122132367603810436) (lf 864785696119324716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 882782500765073420) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950551) (lf 120955675049996) (lf 16711950551) (lf 16711950551)) (lf 8658067549)) (node (node (lf 6241361941) (lf 7822176177757792567324) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 1112496871106445348) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357932333449294) (lf 84672327663636) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 8412526040109193527340) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 7231763262812585050120) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 120957285662756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206245908614) (lf 123154966773771) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686309) (lf 9298185950421209350228) (lf 11879686309) (lf 11879686309)) (node (lf 184724396580942) (lf 7231763265011608305676) (lf 184724396580942) (lf 184724396580942)) (lf 8121131093)) (node (node (lf 1253401) (lf 131953878761530) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 1112485874513608718) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117010369560772760) (lf 81373390077966) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1153060609204256988)) (node (node (lf 2080563215) (lf 7084360458003596869660) (lf 2080563215) (lf 2080563215)) (node (lf 11585104751532957909018) (lf 11811577904) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 8117450179329202356244) (lf 7181492323) (lf 7181492323)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3342685) (lf 10134610055) (lf 10134610055)) (node (lf 11745419427) (lf 9371909854331165917228) (lf 11745419427) (lf 11745419427)) (node (lf 126458200178888) (lf 9445399573259522048008) (lf 126458200178888) (lf 126458200178888)) (node (lf 13503516619794991923246) (lf 120958090969136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 131956428505155) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 806222407751811080) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 6493947545257412608012) (lf 51132995510293) (lf 51132995510293)) (lf 9298276040562678857908)) (node (node (lf 10268876937) (lf 131956428898400) (lf 10268876937) (lf 10268876937)) (node (lf 134702322458773) (lf 81369229582356) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057755) (lf 90169483231246) (lf 68725987057755) (lf 68725987057755)) (lf 70927023808609)) (node (node (lf 12953313425) (lf 8265105201110486532124) (lf 12953313425) (lf 12953313425)) (node (lf 4362510381) (lf 120952453726259) (lf 4362510381) (lf 4362510381)) (node (lf 130307497681093) (lf 6493992588950267789338) (lf 130307497681093) (lf 130307497681093)) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 1351843) (lf 1135039058096914462) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 15839158380) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 10335420442) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793767399558) (lf 3162479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 9297996781644673400884) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 8117360100739585015816) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1153054011731837104) (lf 1062970465587003472) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83418980840616371454885892) (lf 1134993977180651550) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 16577003528) (lf 1450033) (lf 1450033)) (node (lf 134705007206549) (lf 8707655913298387664908) (lf 134705007206549) (lf 134705007206549)) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 1144046256949018648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 98416626106394) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 8707854072781503954958) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770506747171700960))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063587) (lf 9298113868637915480104) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705568816) (lf 6493884492663606050824) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 59930565189677) (lf 8781442902787499622436) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344124066) (lf 1135039059975962682) (lf 128655344124066) (lf 128655344124066)) (node (lf 663631) (lf 8707854069482969071624) (lf 663631) (lf 663631)) (lf 2056439)) (node (node (lf 7822230220957885309060) (lf 131952939237420) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 990890333708189708) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868569) (lf 129751768203276) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658419804)) (node (node (lf 14832345243) (lf 6641602571436743295004) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 12013830180) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 8117306064141126238228) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 7084387488397454164012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 8707502788712033533960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354310790) (lf 1008892084880637963) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906218149) (lf 1144046261109768278) (lf 15906218149) (lf 15906218149)) (node (lf 102157552558725185994768402) (lf 8707502790911056789516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7852564533)) (node (node (lf 1261021641035644936) (lf 131954281414720) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 434227) (lf 78073312182286) (lf 434227) (lf 434227)) (node (lf 761947) (lf 6051225688587089690638) (lf 761947) (lf 761947)) (lf 141304358985967)) (node (node (lf 10671579279) (lf 9297969746852769595420) (lf 10671579279) (lf 10671579279)) (node (lf 16845856923) (lf 1062946276330856496) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 9445615752638705991700) (lf 15772475619) (lf 15772475619)) (lf 3358995))) (node (node (node (lf 1368199) (lf 3293535) (lf 1368199) (lf 1368199)) (node (lf 15503515783) (lf 9298167914032467279916) (lf 15503515783) (lf 15503515783)) (node (lf 126458200178822) (lf 693629114774667272) (lf 126458200178822) (lf 126458200178822)) (node (lf 140203907735783) (lf 130853695766576) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 756690508969213980) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 666607519627640840) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879316) (lf 84671790792716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 974935)) (node (node (lf 1515673) (lf 131956697333860) (lf 1515673) (lf 1515673)) (node (lf 9002839869819446395028) (lf 990873288056397844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767837) (lf 792711605111881742) (lf 53332555767837) (lf 53332555767837)) (lf 70926889590849)) (node (node (lf 12953297049) (lf 1080987066340999196) (lf 12953297049) (lf 12953297049)) (node (lf 8389140525) (lf 1466448) (lf 8389140525) (lf 8389140525)) (node (lf 134706081079461) (lf 90170288537626) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1080958479843557416) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 15973376110) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 120956614574106) (lf 8255299691) (lf 8255299691))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 828755251310133384) (lf 9371810779537410097204) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 882780299124572168) (lf 1794255) (lf 1794255)) (node (lf 140753663525040) (lf 15972810832) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117108525670547) (lf 900812294115098664) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681343016) (lf 806222408020246540) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761491) (lf 107761535320076) (lf 1761491) (lf 1761491)) (lf 17114816699)) (node (node (lf 15944730714125) (lf 8264852999531353325596) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023591) (lf 10335182874) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 130851414065166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9482770504547611443392))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 9371954888128416448552) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 76974940848136) (lf 12953526449) (lf 12953526449)) (node (lf 1639378441399517228) (lf 8707745998485074772004) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 1080987068756918336) (lf 59926672416805) (lf 59926672416805)) (node (lf 647183) (lf 130851011411976) (lf 647183) (lf 647183)) (lf 2056403)) (node (node (lf 10671562903) (lf 131953073455150) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 16577036300) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295834777) (lf 9445795892225754628108) (lf 14295834777) (lf 14295834777)) (lf 141304224719085)) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 12953526425) (lf 1071955128611618852) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 9445471637450629873684) (lf 70925010313297) (lf 70925010313297)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (node (lf 2751782947) (lf 1080969475228434476) (lf 2751782947) (lf 2751782947)) (node (lf 1026932878649892996) (lf 6051198663690790535176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298240007368016167084) (lf 8117450194722365145136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956873) (lf 131952669949963) (lf 9731956873) (lf 9731956873)) (node (lf 130304007577741) (lf 1135039062526099552) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 16712114389)) (node (node (lf 1261038683667202056) (lf 1026930675867746376) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1482931) (lf 16577052686) (lf 1482931) (lf 1482931)) (node (lf 745499) (lf 84671925010446) (lf 745499) (lf 745499)) (lf 9445881521099734106302)) (node (node (lf 855771350710796430) (lf 9297996768450533867548) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362559517) (lf 1071953476324278320) (lf 4362559517) (lf 4362559517)) (node (lf 59930162520133) (lf 1071938082557263892) (lf 59930162520133) (lf 59930162520133)) (lf 3227925))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 1135039059036438572) (lf 22542605918217) (lf 22542605918217)) (node (lf 180324806459400) (lf 8781343808202534502408) (lf 180324806459400) (lf 180324806459400)) (node (lf 140203773452463) (lf 1062957271447371844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 864776900026302492) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 792708304630841352) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916693) (lf 6493992581253686394892) (lf 14295916693) (lf 14295916693)) (lf 2023639)) (node (node (lf 85232590831888008332066826) (lf 139654084034686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516147) (lf 9933086740) (lf 516147) (lf 516147)) (node (lf 12839366271999406669852) (lf 8781442890692871716878) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002361)) (node (node (lf 12953264273) (lf 1135039057962696732) (lf 12953264273) (lf 12953264273)) (node (lf 8389042205) (lf 135805524607056) (lf 8389042205) (lf 8389042205)) (node (lf 1099008066820260004) (lf 7231916395095520575514) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 286725) (lf 286725)) (node (lf 1008911880251736216) (lf 7895981169550786134046) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11658900732827557789724) (lf 14764703795) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1892455) (lf 8781442897289941483546) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432583) (lf 3539303) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061833) (lf 1080969475362652206) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 8117306057544056471560) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762097385646) (lf 8781641078763290329156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46731190509587) (lf 1134992877669023772) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 98415418146824) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 8707601870102859120652) (lf 16443482325) (lf 16443482325)) (lf 16712114361)) (node (node (lf 102814874558611) (lf 7379400274593406222360) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 1153002877057654804) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 9445615749340171108366) (lf 139103053766813) (lf 139103053766813)) (lf 141304358969537))) (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1080966176425066536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 1071986465699643500) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 130852219371546) (lf 16040943843) (lf 16040943843))) (node (node (lf 9887652997285959254020) (lf 3539315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772016813) (lf 1135039059573309492) (lf 15772016813) (lf 15772016813)) (node (lf 15906480325) (lf 9445615746041636225032) (lf 15906480325) (lf 15906480325)) (node (lf 679987) (lf 129757136912476) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 783720902826508332) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783085) (lf 792710508217499660) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868629) (lf 9395896332) (lf 16711868629) (lf 16711868629)) (lf 8389615725)) (node (node (lf 6241361947) (lf 6641584557038233780252) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 1153006175592538138) (lf 8120639541) (lf 8120639541)) (node (lf 8523620383) (lf 7231817312605183361044) (lf 8523620383) (lf 8523620383)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 6862999537914772619308) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 5682236760618164142088) (lf 565315) (lf 565315)) (node (lf 139104127639781) (lf 1062939679261327396) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 113810124972175) (lf 3342721) (lf 113810124972175) (lf 113810124972175)) (node (lf 7315234853) (lf 1117024662405972040) (lf 7315234853) (lf 7315234853)) (node (lf 1513262256791076936) (lf 5682236762817187397644) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9224480056518695862450)) (node (node (lf 14429708439) (lf 1144013271063314484) (lf 14429708439) (lf 14429708439)) (node (lf 7084346957107568115856) (lf 1153057303689166860) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117015867253227720) (lf 7231790287708884205582) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 96765009854512) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 2105569) (lf 8707655917696434176020) (lf 2105569) (lf 2105569)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3195229) (lf 10134560903) (lf 10134560903)) (node (lf 11745435815) (lf 1080980470344876076) (lf 11745435815) (lf 11745435815)) (node (lf 15503909065) (lf 81372987424776) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 11811815472) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1135001672419401772) (lf 11879456909) (lf 11879456909)) (node (lf 61026184060967) (lf 1144052859924365436) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995624981) (lf 8781316788803793485836) (lf 51132995624981) (lf 51132995624981)) (lf 16443547861)) (node (node (lf 10268876937) (lf 1008923973939626070) (lf 10268876937) (lf 10268876937)) (node (lf 3557072917) (lf 806234503185203220) (lf 3557072917) (lf 3557072917)) (node (lf 16846119067) (lf 7231862345302922264590) (lf 16846119067) (lf 16846119067)) (lf 70927023841401)) (node (node (lf 10671562897) (lf 9298059818845317169180) (lf 10671562897) (lf 10671562897)) (node (lf 3959791645) (lf 13154312260) (lf 3959791645) (lf 3959791645)) (node (lf 13134604257418382426180) (lf 129752305074196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490073)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 1080962877219045406) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 1062970470351863900) (lf 4228341791) (lf 4228341791)) (node (lf 15504007335) (lf 8781532969282489057306) (lf 15504007335) (lf 15504007335))) (node (node (lf 7379382255801213173892) (lf 3260781) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 8264979113515059462196) (lf 97318121824393) (lf 97318121824393)) (node (lf 745539) (lf 9445471630853560107016) (lf 745539) (lf 745539)) (node (lf 141303419363505) (lf 140750642741316) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801187861) (lf 963857191340261406) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 9127223304) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 792710505600253964) (lf 16443416725) (lf 16443416725)) (lf 8255135803)) (node (node (lf 120409073868947) (lf 7379508360984463310872) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564851) (lf 792718204798894106) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 1071934784022380558) (lf 139103053717661) (lf 139103053717661)) (lf 141304224686273))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 8265042157312772997160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862583857) (lf 5460866824533992112136) (lf 70922862583857) (lf 70922862583857)) (node (lf 2056427) (lf 8117360116132747804708) (lf 2056427) (lf 2056427))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128654538801314) (lf 9298023806540972556346) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906480269) (lf 1071931485487497224) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 130857722298476) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309074) (lf 954857688666898476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783057) (lf 1112496869495832588) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255833) (lf 8707854071681992327180) (lf 15101255833) (lf 15101255833)) (lf 8389566573)) (node (node (lf 6241361933) (lf 8264898035527627112476) (lf 6241361933) (lf 6241361933)) (node (lf 8120639529) (lf 98417297195044) (lf 8120639529) (lf 8120639529)) (node (lf 12913153246644708950046) (lf 6493992585651732906004) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3358983))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 1080962878158569516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910847266882) (lf 639585919246123016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104396091597) (lf 8707854084876131860516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927828394321764486) (lf 16107307019) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686285) (lf 1144046260975550548) (lf 11879686285) (lf 11879686285)) (node (lf 184724396580936) (lf 639588118269378572) (lf 184724396580936) (lf 184724396580936)) (lf 8121131061)) (node (node (lf 13745439023113) (lf 1135009370343440442) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497287824) (lf 882803942785318926) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253129368) (lf 8707529813608332689422) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2089087)) (node (node (lf 4228112399) (lf 7379508363183486566428) (lf 4228112399) (lf 4228112399)) (node (lf 12819325083) (lf 12013928496) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 107762072190996) (lf 15504023779) (lf 15504023779)) (lf 3260687))) (node (node (node (lf 11208351879) (lf 3162463) (lf 11208351879) (lf 11208351879)) (node (lf 15503515811) (lf 8412724198492798189612) (lf 15503515811) (lf 15503515811)) (node (lf 117661570236550) (lf 6051225685288554807304) (lf 117661570236550) (lf 117661570236550)) (node (lf 13503584176538449985582) (lf 8707854091473201627184) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1812111379) (lf 774702708455473176) (lf 1812111379) (lf 1812111379)) (node (lf 61026049777679) (lf 1112467182413004808) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 7231817308207136849932) (lf 64327672045589) (lf 64327672045589)) (lf 991351)) (node (node (lf 12416393365) (lf 1117015862554853472) (lf 12416393365) (lf 12416393365)) (node (lf 828761849185206420) (lf 98416223453204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718605909) (lf 8707601871202370748430) (lf 68725718605909) (lf 68725718605909)) (lf 70927023808577)) (node (node (lf 15100797073) (lf 1080981568782778396) (lf 15100797073) (lf 15100797073)) (node (lf 4362510365) (lf 120958292295760) (lf 4362510365) (lf 4362510365)) (node (lf 130307497681061) (lf 7231862351899992031258) (lf 130307497681061) (lf 130307497681061)) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 6641602578033813061672) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 15838666860) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 1062934181703188506) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399556) (lf 3211631) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222793) (lf 8265006135112823734324) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695949) (lf 96766150443016) (lf 1695949) (lf 1695949)) (node (lf 132507124990128) (lf 1071977664975962192) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980840616371656237060) (lf 1144001176435408926) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 1062947927477813256) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 8781442889593360089100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 6641539521041959993372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 135800021450778) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 8781641049076476379150) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9482770506747171700928))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130211) (lf 1080987067146305576) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575601) (lf 7231754255613330292744) (lf 12953575601) (lf 12953575601)) (node (lf 68726792478765) (lf 882795692287361060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 1144046259230720058) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8781641045777941495816) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 2080579607) (lf 1116987275252531244) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 9395658764) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239497) (lf 130851279847436) (lf 15101239497) (lf 15101239497)) (lf 141304224768237)) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 11006828580) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 90169885884436) (lf 6510321745) (lf 6510321745)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1080966176693501996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 8781289765007005958152) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 130852890460196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 131951864864796) (lf 79724190736521) (lf 79724190736521)) (node (lf 15906218125) (lf 1080989269927690336) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 8781289767206029213708) (lf 14430150867) (lf 14430150867)) (lf 7852433461)) (node (node (lf 1261038683667218452) (lf 1116998270368809024) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 483379) (lf 990890333842407438) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 6493947546356924235790) (lf 6241869851) (lf 6241869851)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 9371756723147742019612) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998078618) (lf 1062947930162167856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 990873288056635412) (lf 15504007331) (lf 15504007331)) (lf 3391763))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 9371954890327439704108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8117261021547782684680) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 140749300564016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 774704907478728732) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 693629112828510216) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 8707556834106585333772) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2040055)) (node (node (lf 1269787) (lf 1135032460087623780) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 990890334245060628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (lf 70926889394241)) (node (node (lf 12953297041) (lf 9371954881531346681884) (lf 12953297041) (lf 12953297041)) (node (lf 8389140509) (lf 974928) (lf 8389140509) (lf 8389140509)) (node (lf 130307497435301) (lf 8707601877799440515098) (lf 130307497435301) (lf 130307497435301)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 8264925063722461151272) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325087) (lf 15972884590) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 8707854079378573721626) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 828759099802173576) (lf 1080987067951611956) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925327) (lf 8117450172732132589576) (lf 1925327) (lf 1925327)) (node (lf 958547) (lf 17180917840) (lf 958547) (lf 958547))) (node (node (lf 117110136283283) (lf 1008898685172187176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879528) (lf 738667308125552652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761431) (lf 8707745985290935238668) (lf 1761431) (lf 1761431)) (lf 16846250171)) (node (node (lf 1946378261) (lf 1080950782456741916) (lf 1946378261) (lf 1946378261)) (node (lf 2023575) (lf 12013748250) (lf 2023575) (lf 2023575)) (node (lf 8523620443) (lf 140747018862606) (lf 8523620443) (lf 8523620443)) (lf 9482761497348356702400))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 1080989266169593896) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 8707493781512778776584) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788191944845590572) (lf 8781532974780047196196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105864873598986) (lf 3178881) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288702989) (lf 9298167925027583557696) (lf 3288702989) (lf 3288702989)) (node (lf 7449731087) (lf 140746616209416) (lf 7449731087) (lf 7449731087)) (lf 2056371)) (node (node (lf 10268893319) (lf 900818891184865332) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 1062947927746248716) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711852185) (lf 9445804899425009385484) (lf 16711852185) (lf 16711852185)) (lf 141304224719069)) (node (node (lf 14832345237) (lf 8412490002516081475612) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 1071946879254511652) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088905808) (lf 7231916391796985692180) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 3154452519) (lf 9150449846254446313516) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276696404100) (lf 6493920521460625080328) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8855504637150434525356) (lf 107763951239216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316511015049) (lf 131952670171176) (lf 97316511015049) (lf 97316511015049)) (node (lf 130303739076749) (lf 1144046261780856928) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 666609716033650700) (lf 14698569875) (lf 14698569875)) (lf 16712114357)) (node (node (lf 10268893333) (lf 131954818285640) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 1062927584633184270) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 8707556835206096961550) (lf 14832853203) (lf 14832853203)) (lf 1153061709118619838)) (node (node (lf 10671595673) (lf 7379562406379015110684) (lf 10671595673) (lf 10671595673)) (node (lf 8389140539) (lf 107764152664132) (lf 8389140539) (lf 8389140539)) (node (lf 59930162520101) (lf 1153002877057892372) (lf 59930162520101) (lf 59930162520101)) (lf 3277077))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 1144046258291195948) (lf 26940786663433) (lf 26940786663433)) (node (lf 180325276262408) (lf 9445426594857286320136) (lf 180325276262408) (lf 180325276262408)) (node (lf 9372026984762366017742) (lf 1071964470836330564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 954848892573876252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 882780298319126536) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785989) (lf 7231862344203410636812) (lf 121510330785989) (lf 121510330785989)) (lf 1693423836756623476)) (node (node (lf 85232590957989897477251082) (lf 1135043455203901560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417831) (lf 1062947928283119636) (lf 417831) (lf 417831)) (node (lf 12839492374438441861148) (lf 882783597659455502) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304359002353)) (node (node (lf 15101075609) (lf 1144046257217454108) (lf 15101075609) (lf 15101075609)) (node (lf 8388976669) (lf 130853897093200) (lf 8388976669) (lf 8388976669)) (node (lf 1062975421309026468) (lf 792718202181648410) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p38145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b61dd820ca0d7008c067506983aa3f72833c71b0ebd4196399863ca0c7379c2768e8aa0c33bdc190505f86120e8282ec0650086023282dc75706221a121ebc35f083e0f5a82cc30d1d75223e246848b0e66223a4a9c95b12a61db44ab505786be0f5a82ac30d20a718ac15750518c5e1b1a827c173041541360de816b0409412e2198404a0930b4c823c2150565411631582b0a087082410283bd088940c600e9030a083135c363503f829a0442447c88f0c7940f63848798a0770b8418690398c563eda451c8a30d5140de02481b701ee04ca81ac283064540ce0128252a06300941275017861a18ac80b502f8dca3dfa816c57d1feb219c429488b911622d442947db8f363fd434244ff894a13fa042c8b50fb5020e0428001010513fe27f8592a057109c3af44ff8a2213fc80d502988fe21ec420c8af1081409e08a87dd91521f723f5c7eb116620ca812c21504a9408e317862d0d8d40861e283a0a03f019406b80d0a03b0c347f5501b8946406631486270d8d405e15a802501a94056023848708b9404e0df8594a0230534096500f84360ad2806c6af0d761d2a805c6d90e953c6e2528f1a9fdb012c7f650098c56401e169882ea00b08541565003842a093a7fbc1b31fee02c2800cec911113ffe2dc857e9ffb0d941184ffb877611127fccfa704153fde24c81929feb0b8c21583209fe7128415a4ff180963f8e10a8fe2904f226441347c7905a1f1a7f7c5050b293fb616980b69f7718ac15a8fbb0561219e45a88669fd718ac3424fe981b23f5400e80ce911f223c7f3ceef0afd3f9631584a29fc70b4c1274fe1861a18ac4174fdf80ca035c0674fdd81ee1d327edc06501ba033a7ecc3c91faf18ac15a4fd5895a03647e9c1c101613f4601680a29f9f133c1918fcd902621627e5c48d1f613f2624d830504320aba7e3c21500513f161c886c30c253f0e0708fc186060342448c0a30f8a21dc448872b0c793efe01680809f7b07cc2a847f191321fc27ddc21505c13ee634786849f6f085415a4fb580d6120c2384fb3842a094a7d8cfa301453ebe286812c9f571ccc7d54fad82d6143407b805102593eae16581af0c7a3b140524fa99f0a21aa7d3c43b08820e827d2c36306c200a27d1cec50c793e8614182269f3f0c2c3424f9d9f123aea7cdc7330b013e6613c83229f2f1c9431e4f958f3e19e43cc4f93861a0342409c87710253e460ea81929eb300e47ac4f8f803e3e3625780b69f170144252851308b53bae2558eea9f1307640ed83a09f0f00d40538ec50c753e1643b88909f0712a405b4f8180a6117a79ac6f908423cd23afc6f90ebd3dfe38b87449efb011c243845e9ef70f0c14f4f7986ba04841db83729eef01fc3e4c7c911661ed27bac38b070e0772427c84f09293dce41a88529ee300e47b7c0a31edb13247b5c7c7105a216a7b4c0591ecf028c3e080810f7322a43dc4f658f963d8e45a888a8e171bdc1e1870a9ec315740e5817c9ebf3d5c0514835916a20d27aec17d1eb73b243de4f59814211447abc7c7105a20f27aac86f116621427a9c16d011d208e45e88229ea31bdc3854f4f82e6023a7a6c173040d3d2e27c86c69e9305ac0954f2f8dee0f0c7974ed1884a1a0a679c28907063b444024817835a33ca3d6c7ad102d3d1e37c87110eb53d161ae83b30dca0dca40cc3830e06206445e88aa9e870ecc2224f419c623cfe15f8d049e7b1b843a347ab8f5622c21bbc35d06ed3cee1ae83b306e5205640a88ac9e731b943a34885913e2212450c6f70dbe0ee438547b18f622284354486390c61f8279bc7e3102b22e440a4f358e3a1d7a799c7b110320e0a798c15707063b443f04f2f8db21c2a796c6bf07413cae38886c68fcf05cc04947ab8f561f9a1b8c35d06e10dd61ae83749e5305b40494f27844a0a22431c8bd10c53c96312882e9e47170c0b58f21837e0832417c215055d09de10982768fbf22643ef474d8ac6064a1b7c35d06dd1d263a686ad0e911816370874b0baf1aec2fe44358dc61d2a205c40b086a0e0c768882e84df1bec13785d70c2517fe2ff86af0c093c7e1c3839505393c765608ae30ed62b9278dc1bf0a26165278cc0f703253c5e0e08f15809a02c2789c3c1053d3c460de843f809202c221cc43f08720e82787c2df095e012c0594f0d911a20de45488369e170eec14f8f09872a1112783c4ad0092070c0584eb7809a3ada782c04d095202ca781c3bb0782082a780c2d901653bfe1b181411d7d0a861e0836302763afa14dc29b07120a8277ec2730b9e184a77dc0370576028c77cc31f1def1efc45a880e9deb033c0688091011e051c21183c11d7d3bce17d86828f4f028c3e087a7106e114a778c7c31ddf22644344eed888e179401f84529dd718942514ee98c3e128a773c21b0d8d3b9616b865e9dc7059c0954ee19076200643b88009dbf0bb405e4edd8c4a3b6e16b86609db3099414c4ec3806e3b0c051c099014502f604d80bc9daf0be40684ed58122023c769c3c105313b4645e88189d9f1ef4766c8b30f913b2e0b183a09d9322cc3f54ec78fda22d43e54ec5912221dc3e24ec384563b063e087ff91521ffa75fc6fb04d60e8275ec4210e3a0f5a75dc4c501a93ae611b824500513ade254845c9d6b09ac3094ad38de61bd4569423d80e611d2119c233047a00a237fc6ef0dfd) (ReplayFast.packedGroup 6 0x187c346865ea21312fc884517d8fe2125285fd0bf08a145ee2408eb6a2f30be479251778aba45d642787f502f9455e02984a70bee1184312821522b2095c12983b522ad45ce27d850b0d8d45c62ab81809d9705c4765516fa0ae1ab435d871722db1804331516b907a45a63e380a0a2cf147c0a55165844a114a8b1c28d0625458638b84370886415c0da8746a2bf011c241806b2296117422d80910bda3ad42948472a2bb107482b515b831215942b38ee70565456625385f30cc61b8c230515782520dca8aac0470a1a42728a9c6e30e8d454623b8470a25f44bc8a4514f809204ca8a6c04b05b202ba888c03d2221452e241806b011d452607781a102f9451e39083d6a28b0e848a1c141028a00a28a0cecd017544fe3f887cf017544f6077817ca277170c2cc51398dce145a89bc7290c8144d607382cf20fe0084057513389da00f43f78ec9106e219487391318c661602897c7eb21cd44b6011808ea25710ac103507f859e41fa894c50d08b5449e17180bca24b1b9c2fe51239d8e0302890c06b0051447e394863ca23b0abc158820f07921e943f78180a237412441782e3079202f47638180a23305cc04a510f8096443a88bc0e722154456271845aa227423404651118c763c34873510f85a602ba886c2cf015d3c562548f14a2170b3c782510980b23b7a883c1a50149441622180e90415440e4378882a20306c478c50ff85ee0e8287ec7bd014943ee2aa884ea1f3084c01450f785c6432287ac55702fd43ce0d58035014d43c60288460a1df18342ec50ed83622312875c021055d43a62f885f90d8d439e2768454a1cb1b6c2e785fca1c7058c45b50c1809e4302870c89b0cd9437e023806b0906024286ecec90aae05f400b87d6a1b7155c86cc0ef0301435e02282930119413e074904ea13710dc84d50d5805a0282869c4a500a2144c23050d18aba226284cc0590175422e1618fd0a0d3057c0b483a0a0b71304237501d85c63eea7c3c0e1060613140694f6180b202f27aec49f055d3d6626180711f253bd6261807101a9231607b812c9187028c00080bc917b072c43e800d017522e630b82ed0cdd22de1478297074122d62618071019d22ce03590b2915f0f24454c4c5202d229e016908a914b019477a48a381323d6244fc0991f0d1e9e01c87a6913300d47ae4895859a4342440c447213121fe262905a90fb02747b046098de61822305c6f30c151146223845088ab111c22a444f888e113a229c44708a50f361ab83cc8e031bbc38047038dde1c0a28dc6f50a35060e04e818282f702740bd4181813a06020bfc09d02fd05f604e817c817f026c05f436986aa0da2060c09b018102ee04d80ba8143026405040a581320292053c099014d20c60d89068905b131480e4825906220923f4c8310fd11e8e45787a28f5320b43d4482b905a20aa401c82d10051fd641687f48fa720b43e947fb916a1fea00dc8b500351ff645a87fc908721f44214211913e084243bc89f110121be45c88a28f6722e43d947af91721eba42ec8b9116d213645c887e81e722f40794063917a018a404c8bd1011212e43b88c4905321dc41448499132230a3d2c8a90f49135645984d48faf22cc3eb47a191661e82423c8b311292116459886e8d53229c354481f914a1aa226ac85d09a9125642584949037212424a47fb908e12523fcc84d09291f5e42284948707207c1c147d590360e0a108c7fb04211ece3fc821081e71f5407947af8fae03ca031c7af00c51e8e3d9806280371e8c00d47a98f52006a3d2c7a500351e863d0801aa0fb011c22e4efd8df63bf23adc6f90eb51d8e37c87628ebb1be43ae47618df21d8207fc36301fd0dce1ae83729d6b1bec75a46138df6184a7e2c4c520f91ae635c8fc49e4b0b547924ad38dde2b4a868c0e105f20754069849f105d433e2718594a19b038403884c31dad21ce44c88729ebb02640ce80ef1eba029a865c0270552065a864c2cd105d431e07490c580d6059c02190c3890a023a860c3a102d20dac09550bf906a1eda85ec2cd04a542ee2b190b88a23014c25285110bf2118285cc5c31fdd42de26084a2a0f3158483c50b589023e2a859c0451f8d42c614b828f03ae42be0e983a09fdf12947f750ad892e12742ca50ab8e4a165a17ec2fd0741226e43b889aa1530b3412850a7894a141423050a5859a0be410a82ad105e127c31783d701a5428e3a8866e844308840884fc1898a3f02850c19b02e6083284fc047094a141484ec48708b5423e07384ad211d426e21e908ca13300e416485e50f4d425e38b82b2a12b026c3db87cb00fe02ec0a681c704094236033908ca12710dc180834ea123039c25681c1211f0b3c05a508781c6421a846c06907413f4e2568fd2a1173efc03f83ad19e53c5e2ed8640903b12940738f1690170e0c40e88af10160bca844cf0d0c75421e25681c1008202c23ddc82d0f7542162528f16a10706d43a640978b76133204ac095003a025a840c4a50a0a014c22d507f8c560bec15742598e6615fa128c2590042094283ec06f061e034283dc4d90ad141e62af86c690430e0c4188820a0171e6c805879c8fdb22d43f6507785a63f8283ac0270261403e316900ea0e71edc3dfc8b50f7d41c611f829aa0df014c22e4ebd86be3af2244c03d09161224276858108a221a643488991071)) (q (ReplayFast.packedGroup 6 0x1f0441b849908a2133c26584e30b6a42ac7e55335804e0aca999c2cb01454cc601a81ab01414cbe0d3857ea65b3dcc228532b834a4ca601c80a0a64f111c01c84ed035602843de87c10f861f5c41b8eef0dff44c422a46658d961bfa32ec65d09361992992c677264709cc309532184ce0a62136c0291f4a09b41d0531f826e056a389c7130e2a128a98ec6010bfa44a6028848122514c6e18881db01a54c6625284a2a62f12b40e08594a62b111c23c87a6a62718ac8645311882a415a3d5c07109860342366c6cd02ae1eac380530f8dca1c5c82b8387083a4c367928370a61704340ab5309830a0f5a983c4b5098e3d542d65305889e111c981c6330fad4c06246885509954bfe25c84cb258a02f297ec61f0cc14bee388875e9fff15547ff52a78136072c2ae92a701754be607380b4a5ef41e439d8592a5eb00dc16480a2a14b16dc2634f8785f218ac2628fc31f0e128c01281d5228e3f5a44ac89521494bce2e181b50b263af424e8688a5e30b3410a84a10ac6158441782b305ee415a977c4270ec54bb62de84c6a57f170495f52eb8e4a164a974c5950b3a154c39292e78fae222431e4f0180963c0293ed27d1e31201e14488070bd14b96250865ea5c706d4970c5630b29201e4268806a5bf12842ca52dd8092070c05b52db89f2141c90152d9836e3c6296bd2c109914b560e0922aa5a705d40b283a08f6b45043da52d183aa0812967c7a50f814b363a085c50b32128432d52cb88860832964c44306a14b1e8a08850a58b1f4c42d52c381ce3c42401c80311254b063dd885a8f5f006c3d787d4a57f1d042c952bd8bee0b6c23091f50cbd4aee01692b98c763b1676280a2a56f3dac05152b58aae1fea8bbc0ef22ed4ace01a80a2a5630c7c05f92af9d9a2032956c81306454aae0118092a553187c34252a78fa6213a945c6e9251547c631591f0a54b03d41d050e182de04b23fcd0e10ff14a8e229883b107a20043dd822b2543003c040517da2fa060294fc5db0e4a198a94dc2bd25354a7625791aea537185c9499264a5333b8411552978052046c12b529581b60b3c17c80b301a2126c01282aea5273e143fc5291807e179422a528f8c661fea946c51f08dd4046019845100fe138c808528b84920dc2936c50d24d94a267ef8423203d406e260901aa50f0bb405f5285890a2296261806b08e222942375269808249a276fc4bf1dbd4a0e1d38700a503071c0be527f8b32165437187130d8d1d7627184508e3b1c74210875ca4fb107c0cb519b807a466a93dc2dd016549e6309846ca4ef159c2b292758bda17cc36344959dde1252939c1c7017d49c606b88a4a4df1414936c48108b549ae16780b6a4d30394933c2cf016549962f2923aa4c712ac32f40df80ca037a930c6e10bf9497e25d87d685fb033c17e80d0a4bb0edc1b9525b861e0c441d051d9842a476282fc30520bd0bf621182fc81bf037c76b5259837203dc0cb52578f6e1efc86a5255847200a2412c8250d51494e2ae817ca4a313147f2524f8b82164a110c2210f41493602984990ace15948748460a4970144894c4a7225149260128254a48f013c1b85245838e02ea794c0431e5123160dc88c4a48701d41d0524181ee010c91fc50902da04b291ec0bb1d9e028291dc6170c7542f610a90bca4733d14127451589561d0c28a859aa46f016403f5205a40a028291ac2af0566099c919c41d062548b6257922ca463010407180b0a45f12bc16f804b016d48b616b80b6a45712bc07382dd016948a67ab90e6a44f1f7c3e152258fba1fba911c2bb014548861769216a43f086c2ec521d8396226290dc3bb0531486617a82aea42f12f40e580bea42b03dc09582350051484e09586eb0259484638b83d6a41f03742628fc51f123f6a906c0dd241701947c9c4c51f254826284812ea40f17142cc4fc3898a3f0a902cf5708a5480e31186210d8d47b625591eca40304ac09686eb06e147fe3748376a3fb03bc0ce887ca3f7093c12985f506e547e634887410cc13ff6271844d1ffa04ba8fbc7c7109d04d609a8226a3eb188c3109172a3e741e43638623094547c618682b4a3df129c25151ed8cbe198c8f5c7410d3547a6027812ca3cf147427051e58ace0f540cb51e3897a3d828f0c27901013ebe0288faea3bf0b4432f506f894e41ba8dac4bd236947760138252a3b7187c85b506f8bee41ba85fd0bf00fd04d61b2812f826a007c09751d985aa094a8ebc5610ac6415a8eac2bb0506474e7e890731f7d474617191cf8c4a0b441574ec3801e3b0a8e6c175041946f625585f50bde46f28e5c73b0d8d47260ea80d4a38f159436351c5861a3c928e1c4ab0cb647063a19079094546fe0ea9100a37b41e42cc85950e763d2a8ddc19d227946e63df8fd0a36f06ac27688a2a36b072c05d50a780a617dc85351b3895e01048d8c0e3235f0b5c05951ad838e46ae2628fdea3530c348c6515785aa455a8d3c7bf014d452e023914aa34b22dc04651a38e7a1b1a8d0c7410cb5467e25384830bee41f28cec0e9008e05cc8a5519b89da11428ccc3b506e5465e1da86eb06e5465607382dd1e09464e02985f708c146463cf879d231f1c443b1518d81a2078406a518b88421c743b151898b9e184a40fc5e910ee207a8c3c77d0e8d461624b849f0cbd460e4428382a303033c03683a0a2ff) (q (ReplayFast.packedGroup 6 0x2a47eb820d061619dc3c781dd243e165c1c9839f270b141c83c40a981520b8402280eaa7070e64211935ea7030c6c12f840aa67712e405f423d8c1a08f23c3d33b0b2e141c3c3537f839635fa9bec4b909954dee7b984caa6f3132c01e932ca6e7319c6e784791bb1283e6fe8a0f01de36fa941c4a109321a2c32d4787a676081c221820509321e1c34592fd05ae0b549b946cf8d9e4a0a9b9c5970a0a03ac34584990942196c24e9372a6d733b46658cdb01de4daa9bbce0b1b02347490e8dce942b338c67a8a1519a54dd69b79274a6e701ac30085cf26d312142384ba380723d7c22849a1894212744cbc6fb0df219fa3c3d33b0b2e081c221843b0882128424e89970f0e1e2434482e30a12165c10385630ac24c442158205133226845d153678062454602c80809e83128424c80b700420aca559c1a3014926862a984a1093212749b38ab3134248c48a882b7056608541638f40a2a345441908d791b8a48746895151901e203440987bf1d9a21649b484b9017a132c02b9150a6d3334c9598d4c93434d9c250849901d63fb44d0921f20f22c545e98bb916ba0a0c16081cb097a4ac25d1c563094238945d18e031c2a357483c82c10972086c90f8321056620349b48ecd210e02f402c8c78a6e301cc238536981d60b848468045047e121404949998ac64dba3c3c207132e1e1c99d84a1093a1a0c171830713324da29b7cb9f16b62a8c5bd536d809e04aa3d3c4470f4d4dae50a8cdaa6d31e5437c8207093a08f423684751f4e11dc02b8bf525fe2d6a507d3631ae5268628285fe9333128424e8683060e1e1c3ca86f90b2e158c2b093110882147c2848fa706e62e7c5078b5a8f0f128424e87870f2619fa4cbc6fb040e158c2b093112676183483c85970a122e7c37d907916b62dec0cf835d039626844cb83e513314d9e6f38aa31b352ace6c58dd9154703bc50ac19f26c5283e0e58a0e94232b8455983e51545283e50a8a0f07ca28429b2c9fd13a60f944ed5363a42e4d86763887ca6bf3f5c807836120f14d7633e86770f294cee10384a1093a160c3c687830f1e19fc80b854aa54b013c097812d06ba4a9280bc4670aa13e1e2b08563093212741868f8711aa451c7dd8fd700423f5246ac2072622405a2acc5591c7612947268e450b6e4cec2ac8e3b094a39342548d0511aa36dc99887bf10a6391424584cca6774cec2ac8e3b094a39342548d0511aa36dc99887c31dde129c12c8e54a6b7185c25b87d691ab156471d84a51c9a23546fa8557267612a468284a71caa39141658733014a1f0c9acceef1e3316dc2bf48d5a676156471d84a91a0a129c72a84a51c9a391424c81b105963c6405288d50f7e214c2db84cca677156471d84a71caa12a468284a51c9a12640cd81ab034a36dc6fa933b05963c6464481c711aa07540168d6d01464d5e02c9141a2821ef22d9c1c70a3216ca2acc5591c894c16161863c91ab075425e8d6c8ab323546db85591c9a06b498253378082038c047530591aa36dc2ac8e4d09da4a3e2aa85b7215712d485549c383564cc4778857c8ab312d446a8db7088e125c25584ad0ab206d472a8d05033637d404c932901de1ef4764855d23fa1f5c8dd81811ada185c0e389c2a15715f477789f390ae13324e1c3c9202e395a46ad0ab13e611e464484b502da010c23b806b011e15542db928f0f7e038c4e18d0511aa069499d8df4a51f27cc23c8c890b6e155423b806b092e11bc28c84b510e216bc0e38499092e3f6c8808d6d039637d24f9c4b513e642ae72681bf0ab127ce24c8bb7176642942db855510a6214442a87bf1d9a1ee44e188d513e6341401c80a3265637d478c933b03aa322499e8d6c93e71efc4e188d5106a219c25780491caa27cc2bd84e302d604b407b81a71be927ce2bc845100064c1246ac8670f7e112c22393290afe34142578e550bfe1ca472c85c713e6235494749c3833606f49948d04915b155425a87fa8ab312ac25684a51c8a39546828e3b115a241472285591cb2129471d84ad1a0a11e464485bb099a214c3df93372651241625a8e448ab312ac2528e3b1c8a241423b8479191217042ac4905894a38ec2568d050956395472288ad859642aa332c52708dd183e3e087bf106e214c22884c909c616d42cb459d89724262144c28905e620244024559895a341499b84a51c7600e472a82cb01461efc42987c51136391424b8bb9176a01ac238846f0c0e147425a84cd0b7639640b985590b2e154439c873f0e121e343638f4d041a18343078f8901d2395c6b68e310c2e0bb433645599c8a39542528e3b095a341401c82cb01461efc42984b5099a16ec3e088370f8e111c04c8bb71766138c2c6852708aa17742f093570c661c9c427855910de22b433289c313f616744825357938a27f4483859d867a0b822cbc597093216729aac4a1031a0ad299cc7bf1d9a4ce405053538ea216c29a8c3c105393e8e7d180a6a69f03bc2ab934da1b604541f28580a293155c8a4534b85ae4d2631282b2a68f21a42c05345905621b29a1c7f510d94d06434857ca34b059c0218437087a480484680f523494cfe7b584cca67b00b402c8f6101763efc03f8411026e0c5c12f88a6a677066c07b8043035e48fc72651a581d2469299cc00101754cde0cd81a9034636dc9208df4a15700e405187bf10a6) (ReplayFast.packedGroup 6 0x4d740a2849d0efe14a429e846ca5e705d40a242a98a0a0aa43bfc59703824c52154ca03028a12643a085870e7e0aa47f6804d08c217f435b821b0b9e04ec3bf8fb98ac6128424e935f027f3af4344413b827e04ec014477f82ea444a154ca030e7e161c3a092f30abe15842b184a10932127415484610efe4bc4874839f073226849c9878f061a03ac0ee820885531cfc3a085610ac6128424e802100a60aa437d936b26be0abc75e8fb905c14dae17d830b05c2415c159477f8bfa086c2e782a98efe19fc3418ebd05511dfe347877f05c21a24159830b20ad4c561e281450ac2158c2cb93a5274e07d4981c79f1f2a1a2c7dd52f382e60512941d08d0051280e50186b306be4e6c17d836109420acc1e28499093a12049379081003a013417084710e824d728d3c1bf0a2601440994a038d660d7c1b084a105661b0c50a8a02a29f11e4019807ea17f00e40514a038d660d7c9cd82fb0722051450181731e253dde25c80bc94070d7c359939b061a0b8c1ae856314064094027936e9aaf12e45a7c0591eee02f2501c90b0726158c1c786b306be4e6c18681dd05f605140b98a03169e2f16588847917c92d3e2b1814506c212841af82b30d664e6c17d890b061a05cc1718b4f00ae3e94170804926dd2ebe5a5805915f52d3e0a2836109420d7c15986b327360bec48583930ac60e3c18681dd05c605345018b4f178a2ebc27182e103824dbc1ae8363229d0f160a2816b07892ebe5d790be978b4bfc5764b4fa5fe2d3a5d7c03300622eaa501cbfb160e2f7c5a98b95175e2f1414181cb0bca280a1e2c6f70e0a05141e28563094212740b2853f1aae41e4889900f1d7a1a143c5900f094212642cb860d25e5444e183830b0741355e382835f0ac64e6c18682e326dd28562fd82d50c01242e3a0928291ab0c1c1858eca85530acc17d82e0828b235448581450ac6158415481c10b0e161418a86b30d561c142a593a71f760c1c7ca851f1f4d283e42884cc91ab051438288d4928f179468e48bd9d923b3425e88bc92271efc42984ca91ab244c48581450d661aac24e84a10ac6158415481bf038223542c385850336154c37693a5274e0d947dd82e306163e549b5842b03ee110404c836f042a14441598a0f056e08ec12384472652444c3e287bd10523b344a38a151af6312c20484b526064c5250ac4b91ec2469c63849479aea469c6ff49139216051424e85630ac20aa40df81c111aa161c0cd86db274a4e9c7dd82e326d6244c6ba8dff1cd20b2c8d349138ac612742b082a9037e070446a8587028a1b6c9d2890b274e3eec171936b1f2a07dc50a86e90bb616140cd85530eca37144a386791225251e01a80a10f7e214c3de8ec90f8a3e149d18d571af60b2c07791bb030212d432083e5099a169c4a353a389724e8c26553a79d7a4c443cc53a588861a3c3cf490b828a1acc355849d0932158415488d50b0e157c345928324ea4e642ed86e90db617d415b879f03ee078c0e081bf0b0a066c2b18553274a242a489c94311e2258c4898979074a043409b86cca74b4ddc4cc93a388ee1542485ccd31a0a33d467181cb06ce242a9ccc68b25f94c269849311041528560f193091f2a3eea0a2c49d09420aa446a858527324e6c11e939d028a0acc15b8a14a7433b841184a158b0e16140df81c1033628529bac28318cd28562b1823d05c6285494182e32742176c2af85610ac6362c9ba8d81133211dc23c8c5300d64e8a9d0d283274212f42ed82e30abe15842b180a50f7a3b3405e8057274611dc4cc936f24ea382a9d1c563093a11c4306936f20f14e8617191a6a40b0d9c11751a7a42e4d8c3e58005234d08f637e86f70a9505169cc939b05f60aa40e084a1273a0acc170849d037e23540a2823d01d5266601c9204849720dc2294145893a128415481c111aa4e649ce82b327360bec17089990496051410583072742126493753a1893a17ec36185cf1f4e01cc23a939f828600a24ccd39927360aa4250849d11aa2664306921e93330b8c0df899920f14e761b0821b20f108f6022855f0ac6127403588b31f4a03fc0a1823d20f14e6e9c9935ea733127425085630ac20d7c7c3cebd20ae0e6418590790c1a1a2246ac30d00e24632154c5610ac61274154830d27263e1c46a87412506451c9c3935ea72f183423a53958e120e823f8c7f10f86029a9c9c4a1093a1bec37c8688a7230c342b184a1055e0ac401291471d754e363758374a59b0b2c3c3c2bf058a38ca154c7870ac64b349c8938d083e0aa48a1d14303b94e369c892cd0f0e4e340a2c563270607741cf814502824d7c1518028a7231e1c2b184a1228e0acc158836104360c2c0ee839f271d4b362b1878709420084966914705654e2e68285e51a694b369c592cd0f0e158c010938903ba0e7c1c984a1228e3f5c33e921f271f41e49c6c73f0a0e165a9c5c7870ac600849c481dd073e0e4c9c39079093a051c11e52cd8f0e158c010938903ba0e7c1c984a1093a4b34125938720f2173c33f868b0d1e17fc9c5804d008e03aa9c5c20d0886421417053878e7e1b9c2cb52cd8f0e158c010938903ba051c00e84a1093212749c38685259a0bec9c5858301524e3250accf5142a03bc671538d841a1e342a5538b893a165c3ca853b08dd4e26211841f1fad4e1e347868b00421e1c2b184a1228e)))) (q (q (ReplayFast.packedGroup 6 0x4d8aa2fc041059e0394057545d83261274067545b89761fe2a2ccecf14b1515e8398082a12b016484a545580fe104412f8137114d514e08c8028a14b12d485252638c4a498a808c1b92021514625692dd0386012407b8563206e04b42cd86e5076e0b4c1b8498f821e263aa27c1b7289b03dc808448b89161322a25c5db08b151262b181b52171511e2aa8580a6df15f425a8eef26dd511631282aea327129c8c9509d808e4272a21c03127c549be252926ea5c312b49705147831a451a94cd29908a5510615b82aea87f466c0ab543d809a14149d4525f897a02ea343c55524bd1a06343849f0d014ee62db935b10ca4ee2a1dc0f7032143e603a90f8a873039c787531385f64c4a092c6eb024a4972a1bc6cb075e1c02a1ac14703b950ce1d994318dca0dc2a17c29304a550b62128760a6af4d5c86a53ed897e4fb2a15d2c5242d3b06760822ea7b7155c9ed8f5b0149495e016805924ae0202a14c3b50dd2090c1ba54278bb62662a12c3b906e5508e1dc86df06e15086053941f880e209e41387c2a44f489c05347d9917a1f64088481b906e206a7fbc1d503663fdc0588023092e033a77bc3211dee029a7a9c0431ea550761398312a8371b6c38554198fa621e291fc043255648fa957c0bf255e0c82a0bc4330e5a1deaa0ac1d523554da60359368a8270c7c1d48320a8230afc68f540f857e06bc0525223806e488aa06c2b71fc1502e23a852508e1502614182bb0645501e141831ea71b016c9c654058a3e18441d0540385c64022a00d10905da4ffa52cc4bd14b14ffe957831ea7fb4b0426753fb898601c445a846f038e14642d753f9876e0dba9fbc62b0d114f46038885927a2226c249866aa7db4fb405e53f581d244629f9c49b05654fc61e490489feb3fd42bf53a39ec2097c02c80bb005a01fc09b84112745036e16780daa7df016401684cb10a6214442a87bf1d9a1ee486a80bb00fe066c0e3814d040d40ce00e9032a7db1f4444d866ea7d700941378470a7d3011485e53e780d611c29f2c1c7029a16d410553e38972016426592c101014f863df9330a7bf03ec0e98192a7bb0ed41b7511b85a6446a9edc1a502f94f6677880a4a7af0a4c0748350a7ab17d42f786c6a7a74cfc99853d189862164428889b108a16c42d681c70a32035423a82e30c0e19c29e7c1f903ca22d29e6c0d503de03429e5c5b7096a13329e4c4b509954b9624c92e4a78f011c22f53c58e66185c7d153c3896e466c7b992eca7830d5c2078820a77f09849dec5c90c114a5626280710c1a11c2875c4b70999411e2fa85ef20f13d7616a9046903f185c30e881e81b7036c17c90eb016600740108f5d01a143ae17c8497093643ac94a516f859e3c1425786250166008415782b305ee45ba9ddc041095242729dcc55504b14ede019847908a14ed601c8450a767016499e82251f7d4ec625584a10c8a166a9d7c7250c714eb616180a2a61717b42f990790b25433e0cd90cea57f0b0c7e55169a5a6082a34fcefd08b113de2bf916910d913ce25592be86f713dc34f84f282bb0e94985415582ba0dec0aa53ab805a4b5a921c0732485491e09780f70dbe0ee4923812ca75312a422d52e183764b829d3c39b053d4e9645e87bc9ff70d9c15c89b4867f0cfc7fd53a3875a3cc29cec1a311794e6e0268460a5af016425c92d700fd4e4e96284cca72305b42a8538d80ba3cca83ac04f20ea095a9c1c21504ad4dbe42b84c89edb3db4050481984fe20629b5c059097242643e4914ea6bf01c4261846ea6bb11e465d531589021162981c4790991492600e9248a5e712dc2654815902a0da2859c4a508c13ee62b18f878b864c5a6abc04708c12bbe25c84c894b3072c84c4a5583520282523c2c5014d280e25681c1016926862138760921735b46c085e51b351fc6109804500d200a23bfd0e90b05161e4a1895507b225322c1c05308c10f161f983f907ce2a320a2c145073e26d41ec89b8873f05141ee83e314910aa602c87b501010596077803502c71fc40c04145936e291c1f78a54827704ec5308a5107b2296209dc13b14aa0f94524413b87be0fc45234087828a04ec39f8165073e1dfc15485871406058c04341658ac6451c9c1939b061a242a043c0870411058e09d8a03028a128424e84410f061e3c4d0868502ca444a043c55f0ac6021c075830d272641e43068fb8810f059c0b1808701fe42ca1cfc13b0e7e1dfc15485870e8205142b0856309420b849c883c50b064e741cf839903ba08240b980ea8eff158c250849d05f61a3c9cd8ebd0d09160e9b582ae878b1cfc2b0856309421e3c98889a1273a0aca154c13b0e7e280c2b08563094212747c3813b0e7e280c1e2814527360c1c15486fb0cfa19dc9b7879c8553051409d873f27360c342c382e309320f147f68741210e160c1548a0309421dfc83c85ff243d242e09e81dc8eff053424e86fd0a8e11dc23a80570efe2fa45ae8bf90066355a3bfcaef25fe2c2a09dc3c5028a15842b18499093a1dfc2c2852902764e9c48581fd016200740108fd726ba11d2485c3c50efe158c2b093a71f2a141c9cd48d5824a4e3209dd2f30efe0f149d282a9140605142b0856309324e9c981843b262a1a2c9cc82d512162684373935f273a0c1c46a9113027641a402a536f82ca3e9a98ac3c50ac615849d393a51f76) (q (ReplayFast.packedGroup 6 0x18c15b80a30f7a1e8402b837d0956066c0d481a306f22d8c25a860f08ee527423c8af690bf018c1be82d117951a9e312865a86fb0df403182b706ae0d5401c80a30f8a20a43538bed290651d45cc81af17262db4396840102d607540d88c0108561fde2e382068d4f018c60382b7007213d6a4780a286fb52a45e6406380c64e6a1bcc5632275058e1ad835700720afc1bc8b93034615740b1437986b60d5401c883116da52840d49227022907460da81d520d61d320adc21522b9018e5f98b750bb652a411686a707020de41ad837f06fa1a841ac83550072111c04c8bcd23d611e415f80a30f7a1f043d087dd106e1e8c03184550fee1f8442f815b03a250845ce856b0346044427a41d182ee07540e88a05131652e637494b782d64972a5ac567238d52be032949d81ba3d4aa10cb9d2906301a8f5c03908a620f43e38b79857e028a5bad4a916f22f2c255803916ea0afc05187c5105252bc5d3c2bf06ae0d543928741080e100c0d18433174d4576159915d055d46fe12b930f0cc52dd6a548b7916ea158c25586251dd6198c26291ea979712ac1ad835700722f2c5c681a301421ef476490278aba06025e5c177036a158ca1081a9293a409a5bcd4a916f22f0c5f68b99290651d43928b9316da52b48df4b79a9522f2c6039483173a51d45bc91bf09321284331872517312f2e01c8bcb035e523c05054b388a23dce7b984cea963523c91154af8c4a198aa56c4990942198a5bad4a925ca1974392926316ea520ca3a942117330d5c1aa8039173150865c691bf16d12e6615f81af28412dd61ab835500722f2c15f80a30f8a20a420381a903462dd48df8b98a957075c87c90c0a3d305ac8f454a9a19a4e6aa52d33f0141526e24b849f0cc552263748370a8ef1ab435d8600a3033e248c0541f8dfa051c1d050a38976428a9edc75112f9037e26180dea78b114c9d4cf7321494e6e1168b58a72f176c392865c80d303a40345299807e4a629c0c2cb27890ea61d49380a54f12f49535271808249c28adc4a122b544be01e912ea42b013c90a50dd813a4372461c4b9118545be0d293da878b3c3c8b7439f878a0e7a90ec55d243905960ce81648d9b0ec436652ed896e4bb2899c49322653eae04c8faa9f4300c47d04a55807a2952381c6cb0e052ace1658ab2810f1714043489581c222528dbc447236d03ce1ad80f284230d6410847b386b21eca26ac44909a9439e01e90e69fef03647fb531b89824e5a96ec4c5263549b6028926ca1b7068486d5089a112114a967c4ad25b93d763128f5ca43f01349d4516389524e6a7bcc62d243d23561db88d497531b947bc4afd893e19824c1c98112b61dd44c147a5a8ee132a116c22d29364b3c86b8039088e026c1ad835917523c9417187a5057e458a3d2cb8d15fa158c02c8eeb09661e925d4c039088e026c1ad83591752458e05187bd29121e82116d49b21ae00e48b182b70459458ea4d92cf21ae02e41a994a5173a3c943128f5d083a12ac2b1941f23b6458aa52d49b259e435c01c8ba9045b028c3df88532952306c86b8b9d17e608b423b92f297530afc1628ba8845b3ca411652cf85a24b3c792931305c6306ca5284bf0072111ca4487a4a94b0b44a5254a98956187c5ce94a78ac642daa52d0d7259e0a4c1a9941f173951de7b98452a83f22cc10a8045283e03dc1c691fa8f4b026c1ad83590f4a1f3405e52cfa9362ecc31284ab00720b1496780a30bb61efc8bf865f10a6306c34884bf17e6025c610541f808a189445982151eba03f412983d527a94b3e01c82c528ee028a920c1b92481435e0d1885da74a4ca2116c06b16f208b403b8631259e00e41c0837906b61a94350835706aa507c86b885d1795435e25585c321ae528e2b181b50b31507e01c838106f20d6c35286a106ae0d545c6885d94aa06a415f87c50f8220a43ee8401080e0444219815b0e6a21743f150d780720d5c1aa872521ae2e3452a81a9057e507a86bc5c30956158c0da859509c606a4813422d80720d54074817321ae025413c82972946066c99490270f8a2004116836f127d08b61ac8355089a08b45d954a381d20d540d4836f11f152860da949f8ac6527627185c30b29409e01c835b06aa409c994549ba59e301aa4cc417062551de3e2880128ed525e3128660a92b15542d752cfa59e51d45bc52cfa59e520c5ce8f2980d61214794804301ee00a4132948aa92716e49a954918dd217eaa47c7bf291b214c9e552cf888e026c0d79489259d522e02180f71ea6059c0d880e9012604ac1da92150531520e0d2932b1eb6520aa44c059161d521e42990a4a90b010c0b390eca9070d6c1ab9170a59f0d6c1ac8039259e4ca2768ced10cfd50be022942ea903075c21b8208a8ff173c75a547d890a3ca2a3ac03906b60d5499884ed28e948a601c9229266151ee2de84cca8f31c94320547786b20d5401b822ea8eb06ac813d0270f81433e9da90cf2651216e25c844701360d6c1ac805908f200cc26587a910b551ce2548f009f0701347c14fdd83723f72a38c05324dd3e861ac83551f4151be2b09274a1c70af4932406980d2023c871809080d301a40338ecb116e0252a36c555138551ae43687c7266151a60b390d6a8cf0bb477d546585c20aba7abcf5721e5518e7658092a47f05b491f4f4f80ca03747a7546185da) (ReplayFast.packedGroup 6 0x429206bc18322ea39cc45280d9089601047fb869701ae52fc5edc5ff12e9229606c84c5114a0744a108c9517b6007402480cf18be071c0ea88bb18e12f6e0e88ff718e2155c83b8c811dda1ccc0d393591071229606c8c9917b62f5c03281730082421c8d59415241e3d3c0468e6f038e38141dd83b5117622946e35175a2fa536ca6984b522e9536e65d94d3808253f28bec0d91eb145d68be804b009245d4a6990a510a620d4776919b18b945d68be8049009600ac00e801f01b2280c25685c30382543415b9175093a42b42cc84e30e4a114441d8f850c7a190430b85e5191945d606c8a03056e070425684471fd203440e381db060a0a9c25185531632185ca618c6f18ba02740cf91749633170c58c8b1b18fa323463592d306ce52728bec0d9088e3fdc7ea94f3015e02cc0cd81bd0936536ca6993f122f9536e85288531ec620d48cd94daa2fb32dc63b8c650c2e02742ae80ef22f953ce22382b705a6534ca7995139dda1794a8954f3991a31bc04e855729e5534e65b94d3190d4b767e292dd098a0d741d99180aa2f0b04399864081af010406b82d3042a1ad4059849b22b9544e39994d0aa1303647c9549d833e03bc102820d038e10ac0be87f30fde20a43ee8409022a1c942718596a84303647ea801d1f2522960de950883a303649054183830634d425a8d1308f2544c23b81d1098601c461e8d2d167234dc06e949d0c2e229467185e5057a44420e8c4c3088e30f459c8d3701ba22940e890e328422222a89c071187a03747c941838306344aa5ec81b1dd904fe1868215027d49fe0df812c9d770c3477a418380e212d4a5e81831a6a4c0422584b10996214c7b18835276e138c75d927f0c2e4194696532f8b8e1a6293fc83510ce34c4684919b0b6e1554673816b009e43b467c8fe38e664cba75dc0330996214c41a8453098a4e2c10a830d0c563f9493f8eba830752f469a80711fc612d422384cb10b2214444d81832a260b8c2e18b3d167234dca10861721460c2418281d5036a158c9ef8d392a2b4b4c7d38206aa27132c4298835276e138c42885c3088e50840ea81b5215a03520c1c4cb10a620d49db84e30fda0c342628ebb01a246340e381d503ce060c6718cf5009e04b42ae94d6830733d42ae80ef03063f6610a8fd8aa230adc31e550f9d7a3eea40fc61b103d54360ea9082a97b52f461e550b824a0dcc3728596aa13083429b812eaa0f483434b54bda9fe4e2c22585ff01ba4834a5e5505882e1112a81c5ff271624caa80c6f70a9d53fe02294fd890a3d3aa10ccf5284234daa7dd431025d53e607b8fc6a9ef20041b38230a54318549f8529980663bb42f282bd050620f494c87bb254122be0e388aea9eb0b04a79c73324b153c620d8760827f04fc7eb54ef896e39d2a76c3791c0153ae1bc8da4a9d317941639088a9cf184423a54e58a3e147407f52898bb64a22269c82109a61aa2a71c49b200d538610b85d8a9bf4bcc75754dd8e5a2b0aa6ac09d29a9536e6358c6529970b04a63c73327ef185c31e528984f23ece02582d31f65041608287a09fc74c046824fdf813a0df20a0c4c50df21bec18693f681af010406b806505a608540598fc9092e4a247ef901f0052050402094c729963f8c04654d98e9e1a22a6bc02701da49c2109c21304a953562ab935aa9a7185ca6154d19076533e7c28640a2ef02748bb517581de45d2a66c5e525314ee62aa93b8a997099c0208295298d3f8e1db8fe2a99317949c254c79f4a0e82a62c0fb0051530e01f85e5057a4222a60c35d06c20952a5fc5e51c6152f634b8974a97708ec9ee54a98fba0442a53c4cb1f9a0c7aa50c5b70af9520e1ae83610d661b0c2fd8254a8eb0a5414683a0a843185c1bc53b1827a0e829cdc02901ea417a0b0c16101ea052a980ceed007e179415e8837260242229c2c617211147ce022829523e54d06013824e86230c4477a52e7884a105c3cc4b6389862d8a832c2c120c94ade2268580a53739148718e9ca4ff451c15a52719fb2060a92cc61725cd47868f08640a4ab111c94d5227a6b621428f9c36b049d47ae7c2863ea3bf02748ef40138ffe004c11551e186463d8c40751df8aba1fe28eec563032941ae2e08e2086f302741bc505d8bca0af431d5027a4fe128a7d0cf6321c52296038847108de229493880451a093d5e25694a69c4316649c2859697db158c92c4bcb80ca01147d24ba7849a49525cec01f23b92e661ae836104ad2e4e148836b04a12e2602b91e120652e1e77880a696eb1264250866085fb038403888b503b20bf25b1c6fb0dfa01c423a4b5983aa065257ec1a3035e388257bc4ab0cba4ec43314a0589da4d048cd498b834606a462d48bba3361fac8a4485f9c9a13b46db47a382ce417239acf5723351a9601c86a1a56e132a307c62523bd100e37d8474880312ac8f943818956196c250859286ff125c57e437d896a0de62ae87d686ab189417c82b0845b0d8c1af819682c708b45ac837d0956217c0b18063056e00e405187c510520df41bc87410e4a0d5c1aa8ba7080e100c0d4843310622e1a1bcc063056e00e4051844701320d641ad87bd0f423b243e2882910020df4255856b045a0e04352837f0d420d5c1aa86310c1e101c20084330e6a22ec1bc902705aa2e247d087a286f306d41bc460f8072111c04c835906b6))) (q (ReplayFast.packedGroup 6 0x392474b8ddd0bca155c89743a388ee0e8c7838b7301b2111c7cb807109862d8c23888b50f563e943038273038e076c17192d30fde1fce30b809d0aba516a3f7c2c10066392474b85e50506155c0d3912f1bba06f405782a3005203b40be87f30fde200441b8ffd25213e5e06c875d042a0b4c0598fc9092e126c417904922ba0c241af86b50d7a46041c5807111992dce04e8447195e32a42ab82c10e662dca783c09d08ee03642238fd5140612b478385c303820074015804b056e130c23888b50f56181c0e382e3054e128c2a9901f1fd2392430b945a919b012c10a910f005206f407f48bba2fa060a3fcc0451e9d1d76a038ff68b5f12ec1bc41d19f0a48ea065c18301b222d458c818301b2035c0ea80cb1bfe074400e804b1be23bb441d8f8521c63e4c70c41d183aa03647ea8e1322fa386430b94c31be21fe47cb8da88197071c58c818301b2035c04e80cb003a012c02481d11176155c6e08f93203d07460c180cb0092012c015809d038e2c6406c80d703a21d742d78e431d2e15747f345af8b8616ba3aec447119916be50182b7038212b42d78e490aba3fa46ee45af813a111c30b84bb06f24ba4419875c83a30074a8481828197071c58c818301b2035c2238fd503a216bc45d8fc5019623367168e6b09762332065c557038e22ec04e80d9088e407c0de80af056e069c39987ab01960a8c01480ed02fa1fbc41b8eed16e6392280fcdb31bba3f9e25d92549f8b155c04e80d9088e1ccc7cb8dc11bba0b045b9c4bb24b116be04e84471cca3a5c2ae86170976530c4278e430fea44f47cb8dd683a32c640c180d7061a407c01981d10aae071c45d80d91f8a13140ed80d1004600948ef8b7320ee4b4c2d781bd025a04ac27192dd1fce11422d7cdc10b5e36ca5b9c6fb0df22dcc344849b1e21477e1ae8b6f02d640fe0de812aa03f07440e388bb061a155c06c8fc5098a07640ed901f01a22c1c5858c6300464b4c0de812d0256430427192dd190a4a447f3c20d107216d40d387eb8e663f9a0e8c0d91f8a3f540ed8e6517e22fbc96981d119520c340198fd517de03647e28bf1098a07640ed80d100461fac6eb81bd025a04ac05790c109c60d9415b8e4308a2179414193a08fd7036426280d1004a3f542ae80ef20ee3f5c72183c91dda067c3f581809fd303bc0cf836702fa52743f7814d29512c6606b8e9a8ff3185c8cd8f0d20c916be77682bd0506533441980151d9249c20c1cd2701af060c06b847708f216bc3fc8041192d1fe67a78c968b5f45f423c847701b2111c2d7801d005601040258049280e12d49ae84c3116a1eac23881db05c6181c13987f9207e15542db93fb10e23d8c58c8c7d21c631ba58cc867088e02749ac87fb0c2e31aa3fcc2e3088e280c25681c1056e0a9c25185531632185c3fc866d013a225c7d08c6e90eb4d649a191488b5f45f423c847701b2111c7fb8f4f1faa12d47f48071098622d43d5846f08e2071c17185190c0e40fc2aa85b70b5e21c443a889b23be31f4940c6170cd9477e4338fe2a07f32dc63b861723bd3fa623c84771e9e32ea700cfa90c810e8e0208f4e81af060c1d180d6919b02742ae86172979215e7d3820887470364223917d0746233442b804b0092501c25a8e010b6e3fa430b84c710a6214441a919b29d53fa67038e351b9251747764e018066380424986171c0e39c471a8dc91406170c0e08eed01de0adc41c87df06ce067c81f949c9c0312d42238fe929da38047174fe9896a00cc2238a03095a170c0e082b7211217946f6809d06f24ba441984e3276d38064198eec90af23341d1917d006603642238ff71faa12d470088570c2e42944298851106a5354776919b1bda53ac7cbc1bd221d215e2aa85b71c0e1ccc0d3857f1dde215c8524e01888e39c4700861706f220cc77684531c5e176c88782d3042a3ecc0de80b304ae0ed424d83730d5a45725c2c1bd015d23361d1917d088e4c04466804b0092501c25a84cb10a621447b187ed106a4edc2718b852336368ca6a8dba970b03645c2861706f237cc50185c303820adc7cb8596970b39446dd8df90b860704077855d215a3fa40cf9280919b0e8c980917d01b2111c25a84cb10a2534c2db8555170a4d6c467932f11992e1625a84cb10a620d48cd803308a6176c42a87b91cae036488782d3042a3ecc0de80b31f922e645c48257076a2e14a5f54d39faa3fdca69861706f23872a69cfd51d5152fe24b8f89019d0e8e1d18e72a8bb21a49ac54218a32071ca4a43a3874600740258049280e12d406c844b0996214c42c88550fda20d440987b9276e138ca1090631c9e378c70f82830aba03bc041810b250222d2a10c0d9140612b42e181c1215a0adc2ca80cf01a2154c0e382e3063e0a0c6fb8db9227b067c89e5407803a007c06c81d5036651721d1d17d01b212d4265885310a220d442293b7280e16dc2728b63116a1eac0e381db03b2525434b83a3282b01c47d243a3860a417c96983a311e204e4a1f88630a35501e25a84cb10b2204c42987ed1faa3fdc06c8e1f0aba22d43d581c705c65054057910f056e501c7275415833606f40be80ef1bc54d662ab84ed034215f2907c5c71ff145d61b5812e914b222c26340d7830645d44528e7301ae326c30b920f0056012ca748c80a41f111c7fb8fd518e232548d5d4d510a2) (q (ReplayFast.packedGroup 6 0x5e4221928082e30a4c02280e91e4206d4106948102e23b2ca85821282f30d0c1d5892f02f21a3c65588cd1c8a3a7416488818c2e4aea0bcc881088605e46554a91a5a615420bcc5c7119a11dc01c844b00b239141648fd10f8a1ef43e08f851d9a20dc22a81791d26439c9b9816b097a02ec0e381cb040e06c470a417989c63b3472282c90b8e2334318844b0bfe02642238b131d3a185c25f863f0fae02ec392879f0f36165c80f9423036a376470a8ebd06ce05e45484b1397ea2fe42e388cd28f229aa440c8811c8924be1d58343125e32ac2e3868f1d3a185c16588a79d3a12fc02c8099088e3f443de8ecd0fae02f405d82e3042a0b34156918b0b4216a453b407f897e01643de87c11d9a1ee405d80bd114e01fa497c3ab068624ba587c0391d8929ae260879f0f361c243ab924308de5014238413d827a0832497c2cb0132111c6558fd100b2171c3de8ecd26263a7430b84bf0fae02ec16685a114e118d67b084bf1d3904f609e82088757362c1a1c443265a0d0c31a82c9191211e41d5868f24fd18d61a18039265a0c5405187c51f0a18d44978479197a4994644492f807222049ae46358072028c3e0883708961a3c2cf847708f22f1458a8c892522171c26084e305f618ac34186850c221d5c96985490aa2147c9ca459f807215b6051853f8f7e214c9be434385960d0a1d5c03909724df442d885310b2214442a883511363b343dc8453267a18d48ef8c1e86874cb4989821d007212e422183150132112c22380a30f8a1ef43df8f8511363b34429935d08ee11e45e28cbd161e2c4c30b923b27ee4d6c87585c70bb61134392856d19660b341d5853f06860ccc81990c9093e167a29fc2cd162a24bc791892d0a0e14fc171834705220dcc493c3f1125114fe49380bf05ea0bdc0e3916887571d943cf879b14ba299c29f85270e9e2634535866f075604e4177840aa6bb028c3e087b90f7a3b3425c8fc9183632f460f80591ec202eca2a8080a65b4cb49979359910235b20a7c14f07514cb698982cb26594cbe23c8c52a65b00e46298d9d08f23f2296ed4b503314ae6271929ba65a132a790c1671e414a660d79380a5030b349eb527f856e00e493f82e3069209e49f1527f80b24bfa938c61521ee3d82453c13708220bbc45352598bca18fa90ac7bf106a433a815d0b70d0a1584815416f82de143c2a846ff807206ac27691110dfe43ca905c5931e97141c7a546ff89261f0c77787c1106e1bfa8efc6f10de619aa828c2b5201e41428bec19d0141409630b92b89ffb12dc9bd4fc9896e1a8209ac00f02693e76141945724451fce1718efa8b3f11c4303859e8307046490a40cb8306399c06580390fe64eb43e28f851f3a185c9828725058648ec2ed86671f92204c3de80710306111c94d8dd9009e3ff4171831f04f2419410a90251d2600a408d90e29ffb3bd40ea85af1c293e763f980cb03063e747e48cab1d3a37641868039275a1f0441b84c31d3a05ac5fa87bd1d921f1440082c300e23bd48c681c703aa38542ae8ffd1c8a013c8be94d721f13ff694c929105063ff28bec1d903b6071c0b58b631f1243041b580ed025e45bc2848e929f93032c01c87f3275a1f14409917d0586060c44d86171f0a4c143928fc905c60c8421586670d2e12ec851866f1d3e1d3c2e3879a9f9304047e4517d83063a743f980cb03060404161830d1f9144f60da91dc9f3713b42aa8f9a9f933f2477a512f8a12170480b50e38b8614242cb501f837e165a7fbc16b0b8606fc2cb8207286604ba7f4c1b50ac62d627f3c16b0a1249fa7eac1ab0e523e8a7e4c1c703aa3f22082c10500fd3f266ec90d11c293f1646687a69f3b032c0c180dd218a12143fc88b5038e07547ce82c3013e112c2ff920b0d2e23347d0c2e114f13e766ed8e471c2e0aec8684f978c565192783c21700513be61ae8130919b179472247f383063a6a2adc61d0ab61f5a0c1c18308f223343f98c968b3f185c04c80a30f8a1ef43df889b26b6214c2cf47f3919a060c23b844700ca483426184710c0e03747ed87ab03aa0b8c7398e750fe6380a466c0cb030611e423b80390132112c2238ef900e2130c23886071e0e4eb43e287bd0f7e226c7648853119a32f425b861726b6167e2cf90ea919b130c23b807108de147c2388b630c222f1425a93cb099a32cc2da85bb197e3e9c7cb867d0cee23343ce4f9788ee130c03884710c222d8c77a87ab1f3a071c0ea81e70e1231e42a8855d237614249b94f0788ee4d7477cc0390ff203740b9809504f21eac1718efb1caa0b0c5bccef9275922ee25b92808b3f167c33543a382da14242a8418381960e8c7398183059653bc35241839102060c45d48cd8a3a147c26180710a621c2438284712032184443f83a08f0f181c33643a381961e1c01c83a28fdf0f7c190478781961fbc3c388ba8fdf032c46682bf0fdd2dce6f3819d1c492c6631782ae8fdf00e43f748cda81a22ee25a86a4912f0ecc1d047ef81461efc42994de87474eb43df88532791060e15b8fe11c61035e97988530f7e2de2065c0d71cce22ec065847703061d7406c80d70746385c70c861700e2130c23784710f56147c28e860705c612ec466866d1be23e8444b43a39176032c23b818301b2035c2238b191e0e0e8c00e804b0092130c23888b50f56181c0e382e30fe6) (ReplayFast.packedGroup 6 0x4f7c60690c092b7013c792832d06660cc485e864912b116262e8853f1e4a0bdc17a82151eba2d745ad804f056e111c83485891146266427185db20ea43b4129930f065a19722c4cb5d16b6066c0d181af1aba364c07b856327be430229fc5d1058a35b44ad8c890b12391401c853e8b1303a41628bb51772066c1ff83f3034606bc8d28df51c9a3c844ac85892909256e1628e45058a18942ac8bb7056e018c01c84b9267a1efc41a90d508a60fcc0d181af0bb637d4726866322fe2fb47ee85630e82433c72b918b1cb207c40f787b58ea2256a2e8c2c502e200e422583151826305c6cd8e552626013c2e88eaf197612fc02c8ec5267a068c0d788351c4a3a9c7ee9011038e1ed2a13d4271625428602790a0a52f265c94b542f81ee06c4095453f8a7e02827b9cf7308a520264cc80a124ae1efc112933c85e7055c3f0880905e54e5631284ab20f2198439d86c70a023bac2ca84b30b6a13229a9c68d25e63672997cecd1ec14a0e25f855d03964d4a35bc5db162517461668293008a47dc5898215049e47cc37485fb0d6e1aec2e8915d055e03dc17b9282a52f0e8417f834f24cb106c34251e9a84604c217fc2ff23d13be61b18ef8a3ef0d741b0824e9de718ac77951e986020e82808c0f72021225e1ae8896a1ef0f24839c2fb1fad060e10a82cd009e4a5c85e82570052060c82b4feb85f63faa812c2f91de925be3a789530ede1dc44b74fa38b8e084a7b4c35f06c20ad2765c1af0346384a752c1b124c92c3e18180e10f5524ce0d880f723d105c68668170919b16ec26348a78c2e47da192c4bd0fad088639493f682e308849898170845f18347bc4171845e233416581711d3e2c3c839422f859600e411780a30f7e214c3e28f85097218c422585ff064a11e423b81710dfe179445380e902e624cc04a833712e9229e8398cbe8dff025c72c422f8c62112c2ff8325059611dc0b8890b1b3e4cbc03580e902e63d4c04a8d4d0b761bfc6c985c315ae0cdc5374221845e088474e4891a1ee02f2110c221064a11dc1a1822f1956185c1178221059605c401c8d8b1d3e3b2c45387290b863a4a117c221064a11dc23c822f068632f2117c2cb007240942ed832508f20884165817100722c4c65f80a30f8a3e1439593f6844305c419282cb044218c401c844b045e395c2f2889101d21a4c5ed48919986028c39594cf0f8908be1658039045e1794812422f8c2e0c940b882cb007239647b48fa31b6d088601c844708f222447528e491b1e1cac2f28b0f00b23f4431f87c50f7a1f043e1848d10023b343ee88371dde02ec94881c709c608847fb8e97035e3ffa110c0991bba4e541b38231045e01ec00a8220912311e401c861711221794587863a9123185c4488e4aa80f06a41b389b483a307443e25405804a008404753fb8dd249729f4ceef0b013f2e03584729ed311dc7228479191201ac0748f5296270a4c9f4432585960c94589817100724c4c7e58f690ada3a7c88c8e9c9f97367c6a691191b393da62b68dd89d8b01fc0504c23962a2c441d04c2193c21dd44fd4325962605c4165832526261e9c10e83150072176c7b48eb31842308c7628cbf05263f2c9e44f698bb61cac7b453c981d251a27b4c04f042a0b3401c8253285e09e49e48f6919794f2601c856d27ee224c3e38fd119550c961658b1302e2367c19293b3a6263672192c04f0072185c94c83251b2642846ae53a1837e438a9cac1a91bb94e160d78de0a6b306a46ec4b1396264d629c0c1af1965358e2aa857a9aa7354c0b28d62a44f489c979535d906a214442a84531d9a1ee49d9533d8f6e1f2c99e532d835206bc6f25281892615ea93fc16b037e1424a7d90e2a4e31cac4bd526581ee43028b4c2cd0565446630b8fa38e5606a47d150a181ee3f9a844c36b248541ce39586409f970b348194827904e10127e2cfd120e648da1bec56327be0df2765cfd11f961f143de8f851d9a49c431e4ec580fe3f421bec1bf009e158c88080f729550c9639581a31f4505e627190ec82e30b2c0b88179064a3f14347847701d2110c01c85c702e6083488280950336071c13c80a70f8a1ef47c28ecd218a3b142f2863b1d960df2762c29317723b127e2c173088611dc94080e9007202542e38213041a44140cd80a70f8a1ef44008ecd038e09e40748039218a3b142f28ecb04620d9c6ec4ecb89723b0c05d4ec5976a36dc90e90b11be90c960b8817901d2110c318844b183e242c192868f0072367491d88930b8e05cc3e3820d0336029a192c631089605e40b88c1f121617fc762847701d205cc04a832512653b160748443069e09e460f80e9088600e46b685c702e643141068d4d0336029ca7b87c4983f11dc1a1c0e905264462109c6f70df21e720b8c2130d1e05c41a182cb0072167c466908906fb185c74e434382e224bc01c8631068605c6109868f02f20df416580390ada3a7401c86172112176c2b68bf517f203a422192991d26171479081710757376490e8e1486fb0b2c1098d8b0d1e00e46ce929902f203a42218d930b8a428422181791b26171401c93850bb6185c5ae8b5b0132111c05387bd02e20df46ae421384260eac589c2cb0b3e3f121d5c213075624be1648d6c8757084c01c86310687112c4858453107a1f1c053817901d2110c0d781a91b2635342e28f208427))))) (q (q (q (ReplayFast.packedGroup 6 0xa7aa97d47900b212e41af8f5d26964d24a9782b705c602f43e587bf176a00c40518b38aa672eec890553196b62eeca0a552d86c20d742fb8254a9fb0e441c2836106ba53f2a94d4c318292eee5dd804d16712eeea96952900a2014ca998bbb16962d9c25c81a92a624352a99d5292a662d6a03cc00f00f154ce01582c501461ef4766952d09723d84171952f182954c63de8ecd1ec20b8ca97c6251ed154b60239478aa570d9c50b510586be0d8c8825529803a130c24084712a421ae2a93c5b728d954962868132aa4714142c9552186c20d7c8f84c2786c20d7c7eb8c26aa3f214c42887bf1d9a230aa8ed0610149546e15b934986c20d7c9a4551988f24c02a85c2d329ed53f614f824ea9f702cc24d9048a9ef0e441c7836106be0ab4159862b06254d2e1b0835f269553ce2fe8eb6a9df0fc41ef8a92a9db124c2c054738d861acc1b0835d05b2012ca3985fb04ad53ae286921ea673214c99c8850a9d30b645c3520580764812a6fc4ad24d1536e0209120a9a72144875507386c20d7c83954cf808e116aa66c2db170d53261b0835d0bee095a526c6310d861acc1ae821d06ce0b1c2f286031499530e1b0835f05a24d22a5fc2e31fad52f623c8062970f0a4c5c354ab8a1a3be2a54c1711671527625591daa8fb0c0c262861f0d1a1a0aa3cc391071e0e141c98c229edb00d47b6512186c20d8c890546f80d64692a34c057005151962b1822ca35f032c2578041235d51768a38ef48017002c008935a8bab1754309443988724642a2dc02d1f91515e65d94558c2e3eaaa13c0370d414f261648fc8a78712742cd53af876e542a975c4a50a22014c85985db0be218e483c92eaa72b0b2c7e452db8b821d04255838125b6196a9aec5db275d4bb6976888b04414d66253860ea6a7157ca37533d8c4a47ba93dc4af24f54c3e3728376a473011c2438f4ea3f3200c31d51a5808e3e92882c1d5019e12740cc435585a20d52867c1a3148f00dc52350c1838e434284bc047090e01a243cc6910c1d1fd63fa8878a0eb127c24b91f8a027404466e803b19fd404601b80351b613b060d483671d82029a7fec88b24752e065c08b7f07413cb67fe8eec9bc700fca644dab85f2473a5c3c04523ed2df667184ed1a592dce9fc8094844b06a41124b4f82e6171c8824af78b862b7a477c1a3035e36aa451c50909e5202635a8f2c8f774cfc051459f8a0203e4096437d8956404a125c06b28f9087e0d181af1c3d041e0df837c82070a4414583a080c7018c083824b0206087c39a859f1d25087e2cf8dd88207092c40481070206018c10f87bb236e3a4a3ddcdd9043f05c418a87bb236e087c65991b7058a06a4a138e4c843f06a410f47bb82c61eec57b938513320b142ed8b130ab11eee5be84b918ce4e143dd424b820e018c125480980c6041c081868d0d22228c404937d10a61efc52a80390f7e4e1405048a39a9a364c6c58d9d2786367a404ce93236e3762125cd4d236e364a083c24b020e040c031880901d212ac01c88a301462e8c3e0883708a605cc2ed862505a22c4c33188ef0e8604341bb892891472024451935913320b142ed8b131c89228e9be88a310a52bde15b82c51b6e1894149804527ae085491c8660901300e46ec856d26fa214c41a84530bb60b145898db68497018c081810702e20c544048cab1bb2092c9ac821e901312e40b180390ada4df4429880911471efc52a480998ce2df43db46b788a611442ed84e315ed041e6c580631a9a040c2558a5503522e1a081c06302e2366c0b88e9b02e2379c18a81031976167c0b881a9058a266435b8e548207379c8db8ea70972305c60980390b3e1edc10f82b726062dcc08185b50ac6041a3d4c26d04e20e82125c039088e028c5d187c10f52092a03cc227001a01e408847a98da6028c3e087b90f7a02643d4421f8072111c10f47bb807220223dbc03926ba214a3d4cfc500b245441d6810504bb088c12e4225835e378a10fc999114602843e087b90f7a1b4c04c805924ae48dc08282252021041e08384508207016401c8447013220f441a87bb267a48dc8a8821f02061ea2083c059033600e4223809909c6042c0838595246e2d3c24d87b705c6006c10782aea023054412e4f31906a042c2284063a18e018a790c1a511793b16035848501261c2c2a8480785a224d22c4d09722b9018e40380630b12167c655458980c61624403810102c6167c01c80a30f821ee43de8ecd1f8a2fdc8a884bd0a7f0eb402c8f610176097c29f4b938b6e16ec65c4b8793321efc2ed885326a6183a403c5891b16018c01c80a30f7e214c40390a51b25256e312915c900f2e8c27185c3203e1d0425a8d9f0b763dc231ac2f50695174601c81af170e172e3968ffe8b13018c0b885890b3e3a6a2c4c1711b35097612e85cb100d14fe09b84111e61060e10c82b480c714fc031806b2791018e2c4853f0ba20b1431a804f056e018c4cc85db17262e644ad865d009e3d7479290bd0e2e0bdc13c818324ae2c54921495b807202843df8853062a1a349be8cab17ee3b1474e46358b1214fc2e882b707fe0fcc0d7895b033600e47ae8f2526260d7c1718f210bb617d42f78453106620dc7668855202218d46555011833612e47b08b15272a4e02790cf2505ee0bd47ae835f042a013c12b860f25ca197498784ab01ee) (ReplayFast.packedGroup 6 0x34140d181051912427c71d82e51a0a157499487bd1d9222f46b680dd113e36dc8dd81c71169227e79187eb837e3c44a1990e285cb0b9472a8105191201042ac91b085cb041464480410aba156484380e327c248c472680b31b6e4eec0cd85b7056e15f443588650e663e1476488bd27ee45246b691ad1cad041672c8e550fd621543dc88511d9a214c41a8f6310ce1efc4828bb3176e42e46fa93331ada016492f80bd039a073c90a8d05036654ec71882e50582041471d90bb1c9a16dc399889f2a691ece2ed9162820b016404d844708f200cc2298451229e45442ee83ad1e661f543f087b3020a055aa9dc1b30ab24b0c073908f1b6e3c547268e3b1f3706b47cd53338eba341490ac02d266542e672c8e550fd62144766885310ce157485c8d0514b235b406c92151c763c54842819b1c9a16dc12c521581b6032a85cce591caa1fac42987bf156539663f588530f7e396468290d52172068c6fa50b98fd6214c3df8e591a0a435485c81af1c9942e63f588530f7e396468290d5033615642e18563217238ec23c92149cb31fac4288ecd10a620d4a9d8e3b08f200cc22884e31cb215ac42f804917ae05ac8768d6d14b237d272cd53b1c7611e401987eb10a620d422884e310a23b3472681c10b86165c97087411bea296472c8d6d0b760364501865112d954ee2ac8bb9176a54ec726850522c617cc2f690790382458c7c186570b3554ee3f5885310ce16dc44f943d8902487a9c3c2d725f94d4e0178104913f1554271850d2a7615f23f5c9050dfe550423c8e3b0ab249b46db8477287a34149a98e55113e395c26093871c9a4cc42aa85b703561fac3e1538788f238ec2ac926d1b6e11dc2e0850524de116400e846f08e2173c2fe873f0e0a4e1c2c990170336154c2b190d51bea1ef407788bd1d9205f46b681c703e622d244fc5590c2e4f2c726850508b2176c16581a9113d4d4eaa084791c7611dc2ac8bb9176a4f2c72685c10a0a1d042c9935308b150f6aa084791c7611dca1e93cb1c9954f6023907d08b61b9ca9e554b819603aaaa4c0492459551ea3b865aaa8b0124aa1c1bd245901fe3de8ecd221201faaa0c905099554fe312953d8c5a17f29ddc4e310be4eec71d553b835a36daa9cc68f1fd554de01687bf269d54d678b9162aa6702cc010915caa6326cc0558924aa5b00b4053539b842a4e6aa62c7931ea10da61d2810d06d1350615f82c51c5527660d181a91a810e7e4ff89fb0eda27d20a2c145073e27644e583db139927661f683e113b152ae15c813a92b31d9c4ac54a192de25ca2ecc6210bb1199629d8664a8d3034421180cea11b011412983b528ea4234a62546589561d049cc53e1837a48c217ec4c305f94d3e0d280a0a4cf068c15f80a6a11f06ec847525f80b2497a904c0370ad940fe24d8499083610543914b8b970e2d6c60f84b907220e3c1c28393184601645c587bd1d9a445405e4f6789c63e025c5c02d266608b25c3cb5b045a05c47b3836106be0d8c25c937d10a621443df8ecd170e2eac81f92ff01760b8c0e38f69055a128415b8199014a068c5c5503f80ae46945d74b87a6fa214476684b9045a05c481f82cd220a2e1c1718f61160140fe81f911585c644161b0835f059a0ab281fc05326fa214476684b906c20d8ca3480bc9ecf00dc11682c90ada2d6a7a4c071098611c2788c1bf02d64822771c7ed02f92cfe02481bd167d0d4e2548f10845b08b41a98be4984f13142514b3f86ba0d8c7a44ae989723d821e5c0431dc50d4e60a94c306be30541168b3f1eba51e481f8bcf176a05ac7ed8b39050605ac019847906a60d74a8d8c271f3a2e8c7b387c50f7a138c007800d00b62004764812f044e05740cd81bf03620e943f08ae918122e7c9c683cb22e140fea3c803308f22f3c5da82832696015459c94152a363d9c02c8b5a9fb70d741b18049207d309ea8d80a2981f0d841ae804f04a92f5e25780d91e212eee23c92f3258a44225bfc2831df52cfe60a9121003a010c59f8b5b16fe546c5bd8bd709da48745dd4bd7a43a549c5ddcb9f18122e060da946496ff4d2c59c4b3fa6962ce4a8d84c301ba44147ed81c716f643445cf4b1781be032a116d531017212e4a968b8117ae309c1168b7f2a662c5c02c80bd0f961efc59f8ba5895249b259fcb3f222a3f42116d52d177608b48908b16845b54b4a9a8c0f2a622e045eb8c2709722eec02c802f017a1f2c3df8867010a1fb49988b3f0952120422d84e3035a499c9a78ba5045a154ca50526783664d3c5d25115856e53da613c2e305da309a5c0cbbb24de4f84a969115174a54c45dd8391071e0e141c98c0f29562e040d09267167e4e9499852678952499aa55cbbb02d652aa9f0d52d2a6a4f846075535977649ba9f0d52d222a2e94a9880e7167e06940748b17274a435288ad52d2a6212e45dd8391071e0e141b0839306be0d741b1802900ae44540c894652a6a071c0f38c0f01ce02ec0958b3f0f964f845c05115aa5a2eec8908b1706c20d8c01480572a6212e41c8838f070a0e4c1af819b036606c40da8b3f1702303c86a87bd1d9a02ec0e381990902126488a9526aa6b54b45dd836106c600a402b953109720d7c78a8191045a519459f81c70932303c05d87cb0f7e4cc49368b7eaa5f0b14051552daa6254cca9754c987220e14a64952d05b6)) (q (ReplayFast.packedGroup 6 0x10dc44b810305ea0d2c12390f893db3ac44f58eaa92e707d40ff93ae92cf05ac1b9491192e6259c2d58910934730f423c8d26933b1bdc37c879493371cb43958e8491df1be420d8896902f23bc40b8cd9034e338240bc19f102d23be0d488ee8fe306bc0d48dcc84e306b46738cdf25da3392134c41504e24fe41db83710d56225c10c83b706ba490c13442a1805a3f12138c16b04e10a2e14582a113da16ac4fb42a18b4e16944f8428b933a266c2d189a284ef1c5c9884271876e0dcc355841504e20b3415282d50476225c36f8f45082a07fc0fe81e903ea410c13b861123161a5c3ca427780ea09da138c1fd03ea10541db83730d5a443c355889726221ba436f86b11e8a07fc9d781e9042a04941ae828b04e2008c5ce82a1211a099c4178f25093618ac3bf87f10d2e24d23f8c49f03fa07a406681f503fe1fc247fc2c128211fc6a29854715a611dc47f427183d207d41db83730dd2105435588970d5a4c4414581fd221e1b7c7a281ff275e04941ae8193093a126425087f1249a198c417905304e6417c13894530a8e11dc5038ad311ff39bc47f82c11a22336c68689eb8e6606b427689ea91ff34bc6728d1f035a23fa737c2bf059608947308d7b193239bc5ea93a2a8a714cc238428b85160bd45ce882f0942064a829c41507660d7437c918b112e0864889905284d3048ca29426584d209921a9c0d906a54e8e01984bd24ae46dc05087c10f721ef476693a2a18701ac0b990c2aaeb157437f55738aaa16dc4e153a9a752466a99bc17300d6121499b55718e523ffa7fecffd25e509d6236846f0b9e09d436391890ace18a485b556f8e824e82ab6c1c724bd55ae31282d51eba085432f86610bea17bc2c487170d8e15942515569804241faab3c2fb208909961328028a9f70b4ca7d55658e321d6a9c8c50d2721270e27689c2aac7099c1895561842a0b4c75b8b1921d1557e029821521920b3458c849b0c5a43a43bf86c70dd6095a774c4c51dd155762e287410b2d07460e880a4a5bf126c96f42318c4a0ac2114c03100f9001e11880070451556e390915caab30414aabce6d050632caaaac5e51d05175e35685d695432a841ec8abe8d831b0435d85688553072c15454d383363e0a993c4a72139463e9ad94d29edb22842a84f2788321112763d1fd1d8e29624e7c1ab1ed91fd68a487f52929263e7fe90ea930f261c085898e930f261c08689ce9e3b02642aa84bd264d3416312815a952b4d3c0d293a494932a5452483ff07f22a6a524ca9514c20ff45244a9587e60fdc1f78a50951b097c18b8f2694db099c6824a6986ba0ed41d04425884a463a4eec77d1e8d272e4e583e107f60fe44ee49cb94d2272c1ff8a9494d30fa41f389d4941b0fec1f48a8c94130f548284a07940e29a450485ab14ed281e5368a070b462832536c5a50b4e29b21edc3db07ea0fb454a4db79bea3c746db8ac4aaa701ac241804722960244294947f1f9502ce25780b2aaa30134aa7c1c12459553616792cea993011c241806b012553161418104a8e7179408251cd8b8e47326fac74f1be90b9625582e4a50b014ca64517d806a45f2383d415250905be383816e9fef14247fb42fd96c60bf245cc4bf1171085e2f78216a4fb0efca62516981ee49f236bcf0f28e50da636b8368a02300e48084161842a45a2033c06702c11e8e06e87a297f708b45fd48198dde206288ec09d22394f4625d93d0a57b129c95e55418e32128aa9dc0ef03424d8aa9ac721209140960ea9024a38f484c8f2821b238d3c6e026926e83d7158c02885131fba3c6c0f590eca99f01440b5850d21d94ffe0b593bb809243b29b3c1b328bd4b1e25c8059258e4c0a886c0e7037a012488651cd88824732999c0310506020210bc2170c1a1762990c6910e822dd41725305895a4a1e0e08feca46f0a0c9b3523189964b0491b5215837a45328b2c0330f7220dc8b29150a177131485d520788f2378a059c2d70c4a02cc2518021228e0aca8ddc5890cc546c630b9293247546b636085fca2d719fc7689066a29f127c32d4f9988563e62896c4fb08b50f1691581b30789438e1e48f5ca1773e4c315830d004a128c06991471fad42e610a8588a15712fc943414780e603ec23781470e99023e0238487011d421600f912c9eb706bc5234e59806e028a72bcdfd039635ca72ac2c32439393600f80230121391630b92a691ff13b447f4e3b85760b0c7274e31883a0aca6facf1d1bea36de3b78db69beb1d9c5614db78eea2b9a682c423283d322619483bb2a092ee642188b0976b00e48b5845497674ffc05e4905865a4c8242fc4af176d0cfe20a833e820b041472241b98ac606e42ca46ff806a46ec7ad917c8ab3036484242e58e82481a082c1051912217c84f8e3b05ca37d42b189050ab22ee45da90870b8606d468285990b2a1c9428384f917661f143df8f8510a6406c72b8db71caa1d0437f4db782e2185c9828e309767170c2ac8563036a16542848db7213e38ec8438a551a09217e1728df5020a32247948e4d0b6e15540828c8910be34149dd8bb321552ede0d99230976715640cd923090bf36dc72685b7120a1564a9381ab1eda138c42f8477299e38ea172c105191215641728d05176639345db8047090e455422d8db71adb138ca934bb7976639341728d051c76523c9954bb385ca) (q (ReplayFast.packedGroup 6 0x2ec44f68b5693ef08b45a48b6713db4bd44d7cecf24bd06765e789eb17ea2e2c4d789ed03360d741b189f9034a06744fb8b7693f3066c1ae8363173606ac5b289f780a254924f6c35d06c6469c4f68b9f045a06745a48b6728b24bd24f8cecd14b127b657c819d15e526be5e789eb1716259405087bd173e22f45ad49ad83ee2b0a4b2c02d006e2bea4a5d073168123ce17c91048daf039c36b46c586c622ca349c391070a0a7ca414517857a04121c9c6930726145c15b894b0d2d1a4ea8d83928a2f530c3498393135a1acc36185fd17f60adc35f86c501ce2524501896511e62cfc28b874b058e2d9c5d8873309da2b324d6c693020a0e4c5fd82c9167125ae9f99268922b0b2c48a494981ce3c1248ac2c7164123ce1638baa8d27530c1c982b70d861acc1b0835f06ba23cc2fd869304a123ce1c982b706c20d7c4a44393922a23cc1c983611b562fea479c9150726037c4d788f317ea036c5e294a91656516c58048f3872623cc35c84811e912526029894892cb26b4082439387262fd24a4d1f70d270cb41564393935e2454116894907261a4c07386d7178a2f946f181048d270e4c4a4891512d62ce21c9c393135e08b448a869313da25942ed8ffc92cb45ec590805312ca0cdc5cc49ed845a18c436186b308ee2ce407386d729e51a4e5c58104872725244d7822d0c6212dc48a88f307220e3c1c2836107260d7c1b189ed013e2e1c23b8e590f8a1ef43df8f851d9a214c91d90eb0bb616d43498b5b1846110c02c8f6101760b8c0e38f69055a126c250833d08ba11640cc820900a214140e249ed922a27ae88b8b38929351bc4a4891517ca52a41164949922a26bca749087045a185c31886c30d6617f44a48b3f020a30245f28b7b135a44424d7c8f3183925de17684bf1765220e23c93e2801712dc44488471d9a0bb445c8edf017e16a400545eba77e1724441884d0bd5249601e845487970d741b183ca922b23cc5fa822d0c621a5a479c8f326963054839897711e60e441c2836106be0a7c5e78b1117ea26bc06c8b5b00b212e44f58925122927ae1ae8ff0935f0d7c48886c30d6624942fe8105124217948bd8be4935b17945f24977a9b623ca4b9c63112cd25c602b8fa491e754845ad8bf511e62ce41b0835f12e24df423b8fd70cee19ec9f3497186c20d7ca5f951e91e72ce44798967845a2fd2479cbf52a42259c1b0835f16222d6c845805911e61ef24b5cbc5170d259e8398bce92cb014ca6049518a2e405a4a5d52129ed25262438eb6924b5314a3c4915a97e2eca486cbaf25fe2d2a479cecd297e3dda455c02d0d41225e44584cc900b11e401980590972132c97f828b27c6214412f83ad1d9a2a3405d880510eb104409b8f328ddf11e414546a580723d7c22a424793ea091c4fd4583aa7e0ac22bbc41b0ebd15d602580ae881f3a14aaa8e38875f15e44fc4357818a0ac219dc5e51ce50a2e25c923084d3032c73041ff84d207fc2bb8573135909a651a8a3b0aea26ca12dce3b1a5e0af468141ff8b0626ba0f4c0411f1904960e588748247129c23040cf88f21a92058c269051602c4133816b12d64fe2058c0b102d63d12058c3b712ce02c40fe81ff04d2252c13481fd03d224342d383b702460a2c1ca844503fa09a44a88789129902c647983eb03fa07fc4b881e903fa2454479894906ae07f4207892502d609a409183b705160e540fe81e903ea07fc0928597088a096c9fc83730dd202c4887833a816315d43b28191032a007c011849d0932033c058897712fe50dc37783af11563ccc0e6889719a125260fe812512ca23cc134812503fa0fac4a448f3876e048c145839503ea07fc22281e903fa23cc3c4890292cf1b7c4b348ef80ca0332193c4a721e10a2e193828b083223bc0fa81fd03fe23ca4b5c23504760ab2480c027056911f65dc847c91e7240447985a712110c9e0ff8326922f125c9e1432783360a2c20c832704d207f40b58917032206540138ff2922f066c9d793f9102e244602594fa921f06b40d38da8912f06a46a547f198ee068c61d46ab835e069c6764583946615e451d433192220cc448b85a3121d0cc62d285a712d50a2e1db828a864f0edc20b828b912e1aac4b3427180ea1304a7342478ee627f2091c16b076e0dcc3568123048e07fc21b81e903ea110c3af85330515048e13483b706ba066c138812306624fe41b981e90d561ba421b8103064d0cc6091819b04d20cc2091c2710336160c0fe81228b0707fc0b5833a887f33d40d38d2c8677066c9d78816864f50ec0c88b9d27f1048e8a680af02464fe2138c19b067207fc193827102d64eba193d14d12e509c6134824708ee0ce4193833b086e07a4221827102d6205a138c2b70336049489e81952876127424c84a120ce4fe4069843f0d0a092416d85830fe209c40d68d3127b634ca138cce104e233a23f8c0630fe110fe8a6843f27f127960d181af1c390cc60f4943a848f091c0b58331067609a480293f8929f23dc47d83e9120d24ae495894f07ce24e2495c3ff07d624aa123c24712e705ac9fc424783fe52dc35586e50dbe1ba41b681fd06ba07d48a68973024a3e0435684370886040c1238b9d1c9a0b6c3af89e513da27ac7418d1d0356373a4f6c2251a6927ae0b88d2d13d6338a4f2c9e5073e4dcc4f68e8e848f0d74a5b86ab03fa) (ReplayFast.packedGroup 6 0x4e8469685f71a3a176c451cd270b1700cc99f436386c61214a57436399a60d8c696858b27410d8e693824b00d612141b1458b96722cf40b685f5009e17bc2848c1520f2228c2c58ec486c73ca41468cf503960d8c239846f098246221b1c5b7097a1464a4a887313e503f61b180fd27a9233646681a91bc123360d59384891712d4466439f873e013c02585f70bb6122c93ecd271d2637649148e7a89170e7c0278045009600ac2fb85db0e4a4bf42458e831a5a378423c927c89174bb46718d1d09da439c23c85b709154bb699f92ed1b9d4cfe23c93c4a5fb32cc61e8ca12452319a976c1ab140d49a6a358580a3cf4d1c8735161803a007c28e84e1093a11ba38ac1a91ba9191e0d48dce873f0e7c37d85ef0c8e195432b86e10e2a128c569d34920f11c561cf85ef09824c8c792439f873e1cec00e863108e61bf428e896727a9151e37b854688c70afc73b439f8bde191c32a86570dc24d241cf84c309462d8c83c439f803e195c32a86470bee012c022934924d200842f7839f08c6158c2c444638b8611dc39d84a301d6118c38a8f4b167a018c5f447158b2a07cc2a5439f8b8619543238715093a42dc2f78f25003e19243708657049a4d24934873b0e822b4c1228021073e4f547a591e6873f0e641ce831305660d448b08c2525460e7c1fc89428e2b1b8432b86550c8e4d2400e85ef09461c542019078a54729ec53f876d14e149f60d48998a4d31cec2f786e10dee14ec9ea90790a621382926cac1157a1db45624ad38cae4d2412685ef0c8e195432b86e10c922b4c85b849d0df255aa569c7110df2013c025801f1e8e4bbc8c587410f064b740e281448e2b1bf438a8ad284ab09bc8c48254872b0e543ab8612920324040cb4b8b85f22e2a700d21f1d6e138c2ed8e010b012de6161897705da00045bc4f9786163e5a88fcf6310ce16f43949281223d1b7e1e086de8e8b1c4436c877d0e8948c600593f6a42b1c5c3a552078832105c06951f78f1a24328e5c4b5019d46fe2e388a0866b0eec19a8444a34f11141688f7ea333506c32e51458db649f288ac5050b2d244e48980a4a223490c23a47038dba2432131c3b10e05057e379826310e902c60af80b0a1e319fc1398684a0eb129c2fb865ea0e754e41375053806e54ba816c4a708b5298e11f882e936b0f944da4a5f94be298a813c6fd2a013ff62de8897226d3fcea1593ca9f8b2bcc79246df84ce1b7a7b4c03927593d7e2b087130b353cde2b0859a8f7712e43dd4ee395b62b743ba8abc9dc3121430693e69db34cfc9114ecf8cea1e62737c4b50b76393699f93ac930f0404271898709a2154271dcecd0c2e1f5c0088ede9b9b41e48134c238dfa1bec2364c1da75a3b3c76f4a838d1a4bf2540c3c10786153a530c6470caa128a52fca8114c21d9c52f4a818ede1dac5404a63950a298c3ba8a82982b3be483c84ab0b3e472c2cd4acd85a608545668fb2979f105420b8fd6977b11e401992a297633b840034baf84320c14a224afb85ae1894262830d288a0ac401280d5228e2bea5d5c6e506e51f7e077855709da466c41988391d921f7c777934c973f0e541c3829e816f12b405b4b9b82424fe25ccc82f1db20aba5c5c0e12a1a075401180cc970f10cc15c832097071d4485186710926181c2d685191f95122e41c88371dde2154245857a96f720dc42a937c96ef15541924b6781ce48525b2c5b70aaa4dba5abc4e32895224e161923b1112224c76687c71dbe00049d64b4b8b6e4f4a5a4c5b105c61d3c3424b4185a241d47754b3f837a3fb2595c283280108a69f2822896432e748414b1d897211e49bd4b0d8b121982580c1b72a912bee31284af09452be69b08a5895e7099c4fc829e95db29640e5855d01de3b8c3e54aeb9dfa3d22033c14900cd2b4e26d93d4959b466412b4a8d90ce3ffa526c47900b245943e68f76946b18942538f5d042a17dc02991be946712f417687510ce12846a7288b293f30e1c18949f780ea184423849eda05a131a4f5c2d7288925ae02c91510f923b7a405d3e325fe132c145827d050a214476680bb082204dc405494b85923f42192c09b06492456027939a921b0efc7a848638846451236fc4232761146e1b48f3702b9134636f9424829305249cf4159826e057209cc13909a2043428d886302b123ceab28f470cc1213e25b947a8f67138c3d946d7897212dc66b46bf83220ab45f246b388ee018a156c2ad2a522f3a301c617097e213a156cbf5179e05c4156894b03222f3c36b8b3f20e60b3c5de8a4d17050ab65e782ad01b62f3c0b8896515d6180c5908915240d180e5e788f3055b2f3c0b88965055a2c74575805908f23cb497f911516410ab6318896503222f3c36186bf0d660d841af80e70dae0b3c30182ad14060b8c3a5896b08f2243423c8f2c92d70e4c1af835d15f617945084965979e0d841af8965059e25aa4b2cbcf29862594a548bfa92cb2f940c8d46f179e43340c8419d8c0e22ea0c8cbcf033a2fd45c089eb06be0d8c5c58965032202843de8ecd13f227dc5ab89ed09723d840e382e3033212847b449f793ee08b2503c5550b6e13da4fcc22d17022c344fbc5550b6e25c639984f6832308b41af83630336065c0c881c713ee2bb457d8b0d09724bd40d587bd15e63b340288971017527de24c89ed035649b44fb49ed845a)))) (q (q (ReplayFast.packedGroup 6 0xd546d582f9004a0344066837f03aa484229fcecd0a7d56ce3a792a8ab6309e4a5b55af85761a82456c8ad29194d3e9a78e02ab5b4904a57927ea9db1ccca768faaab57427c62055a98612076c1ad48af8aba059445790d0a84f0aeca1355a78b761eea6b6cd6d1b8956962db855525ea1f0c7778258ab4706bc2e555a1857600dc2de87ba9b734f4c6dc511f806e3ff615d87ba92ff16f426688531ffa447c2ed897eab3f45cc22c559d85861a82ab4d56924d53a167428d94ab37039c0d9914cab3315542db8ff527953d3e7a78d5cab2f06b439985551c0156560d980e71e29564e84381c118e248ac63d55918c4e3d2a6bdcfed1ac909a61348d7a8bcf1b4c2f3558f833e240a50bc377142d563606c8f0ea4f73f94315913ea2db49ec01082dd0c4a45b4a99558b809608548ae86ad0d7617ec5665589858e1ccc1b38929261e24e2ac3c3770a161ba48b154f3a9e64292ac2c21529b5560e01094da982b30546d255819fda3202abfcfed1add49fe7fb8f7524fd550641a9540a3770b5c312937323752c3616b862526e62c32064c2d3042a401c89f80c90945517e7f68104a54b06f4a2f5175a2ea4a928dfd1bf0a99500ea018104aafb06f489a557ba7be3a92940c2c1034e2712832c73325024192a71d4e31fd955e6a9292f29d0b032c7425577a13e30f28d0c61f23414b6e0658d9a933b1d044ce92daaab7427c72f53fda7fa4ccaaaacc53213e36024eac36713a90ece1d9836ea98f0b1ca6352ab803e4aaaaa0c4532a7f176c772c4af0c4a3b92a18c2b906ce1cb42044edd8e4a3b7281bd3bb206e0edca18481f903e4ad604e92b4aa7b0b44a325539a99a214a445c2211116213a9eecf4b249d47ce032821505aa3c948f9891496e74f745b9538f804a473a779c68f1de545b62c486ad0d7645b28fcc55513d941ae276929a8b2b41ac9c787391e9616527e6c2ed25fd225e39585bb112e19025cdc5bb170e3f34266449186ee508c5cd85070aa108ae00c849123f208aaa97c4ed088e219c41a87fb0b02439c30a929eaa5310d42a855259116532a2bec4ed0af9548696290a4810b214c42880851d9a04540068edeaa370d9ca80c377149d53ee16087331c0153de76691b4a9e722f442840679e4a08548f983072226218c033400b8016532aa74c84f0e5a16f47fa54e7a8ee526a89fd55b056543d689f90f49e33155478c54db8c4a2c32a66c7bf20a55306018885310a2215441a87b908a61144040822326a552fe0cf8aec939f16dc4e754b788660c8a960d2c1214909660d78258914b1ccc31e888f1149202e02c84b90062202aa54c6b10ad1468e39b91a28cfb1544820854e884b19f42125073836250ea477c62505690d6e06e88ee86b30d641ad87a086eb1bac1da83748d031a3c34084c120e5520e0e584bd034a48f2a37c2bf217d51ae2b3901aa0831b9c820497f89c64f1a08bc76b0ede25fa089c117000a044a1fec3fd07f224e2a2dc3b504865222a29cf092931469e3c683bf0db210548d3475fa0ce55043af544b8db6142c9e34ecf9d9e1e7aa1bc06b09821214237542ba98a397aa12c7570d095046099853d02554fe616382c11c554fce30b800b0c754f9677d81048a8f1bf42a346ef80661bba9e4ccb7196a22e464a53c384ce1a0a6e1c38d0732111219ecda5034e370a199c33d0665107e20f82b4a0bb0bb47f94f0da5223c3482e51878e221b648c353b1819634629d7ce730bca397a9d3c0cb1af94e7e0658e7c902b0e2c9d343a7874e2054367470187621c029cdc41d1eb94dee13394989d831ccc68d403b80763b0295ed37b25794e462439390941b0fd45065119806a44629c2c03908a53b862608ee0946b0b5451a537ba99a4a128fbc6d923ed27de26089f6a6e7008494e508d86ba423203fc02d00fd40ae260902a94d7084c5354819850e206203cc00100f13b061628ec09fab00d47ea52bd80a64af2990c4ab26414dbe01b93c8820f2e040835119859644622adc4bb0ab53d0e20a8f42a6c34d840d4819f19dd4d866d381a319b90cce19982aea4cb10549b08444882f105c9325361865e43229a6c22d17bd4cfe7ae93158e2e3ce297ec0d103da0352644cc891e493c261c48f088cf319e479252ed9a82343415c8cfea28301ec652513b8dd60dda7b9c015044d305627693788fbf067c01e87de942b00e415f9141014527ce16381049347126ca9e495b8352291a492c4a50a0a4c5239dc563293911561ea8f5c86c7176c1b18ce30bee347422a8d2d21ce20e477781ad09da15542be85b71a4d11561b18ce3167a17dc59c85ef0bea176c83c8925036a1cec9ea895b0f9620d422a473b89561cec89d495b836a2cf42f785f5167241e47ae8f2507aa0b8c07e8eeb0326543425981c719a6030402c88b31879249659e85ef0bea2ce483c836319c617dc2ed8cf5033e438c4ad873b124a27cc41949259a3a338c255892509c6268a4f9cec90aba43624d1c5c30b25256e2f785f50bee085450a895a88ab347401e845508a6138c23b89a30b8613cc8b081731d89228e2c981290b310d8e2fb8d1d0bea17bc59e804f13e634b41b189a3114527ce0b58509037e3052451c5f71a3a228c69c8363187a00cc2ed8d270b7a3dca451c5f71a3a0d8c61e804f167a2ce42ed89f327aa03e47f388a31a5927ce1b18c3d0e6e) (q (ReplayFast.packedGroup 6 0x171cb144359ac9e594c68e84b50b6e4c0c4288cd3088e00c404d80590f5e0d6459d8222aca71304318822d0c1f129c30f868d132e3fac16895670c1e57d475e5651835a172ab27c30118792d2625c8ecd108a2d2499d52c1834e22f291bd2c1246d1ebe0e585b7258d088e23c84470062016404d85b7214a4b1c4298855298207340e788350f724edc229915109ca0a1413e82230f5d1e8e13c87a286034834180553d898254f4b13564d896a1e92b25c72d2b313b564fb8ed4ac9317045355647801a48f2b22c4b92949590e02195f8ac8300dca5255bb858a3dbaad6c52920b50c068d98300a29712e46a14301860212148a5873b2b5a56ecb208d2720230afc80856419c5a35d46878dc12c3637faaddc3150d7e56eab1ed0e710d215f28a5c06b090a416c28e851f1dc20c048a5963d1cf62fd48d18d272c82390c7258e2d0ba30afc2e85641858a4ddab1fc1f9025d58f6035848520b6147428f84c11dc20c5435f91a32c4d4dde74985d11d3d479e27691e6a0230eac6c54301a6ee0c0439d8631045a01ac8a584851dc249fc82d851f0a3a468c66989d92022367c2dd84b5294956ee242806b20b61474770851f2346130461185c30956187c34693f5052e22dc17f84372056413a9bbc3010e7613048a595bb2c7249fcb1e9377020a0b1485f87bd0f7e214cb1a84b9012d58d671481a32c694dde9768e0b0aba4ddab1eccf51a72338c0cf8a0eac770afc6d75639810e3baab18c5551385522e701932b834a4e9499544f5969636c2180d48b22960c04b18963909ea364cb178631045a01ac2428ee120b6147c28e91a30ba2367ab1cd14b29160c046c096318c6208b4035963109ea1214770905b0a3e14748d196392c5642fc3de8e1d13ca22f2b1cc105058a42fc3de96371c520694b1a5637858a1742b1ac8bd1c5158c6318822d00d613d42428ee120b6147c28e91a32c623a0ab19c1a3141d58c60828e5f2b423a3a27ac631045a1304035861f0d1a03a44cb8173090a431404a905b038a0a5c28f88b705fe10dc342842704050c06a458631045a01ac27a8301090a3b84794905b0a3e14748d18d93007223346cf872d140d58be16282bf1ac90c0601c8631045a01ac25c84851dc23ca482d851f0a3a468c180962f2c56569c755562f820a55cc6f595a11b8958b60d794a4860301ac242905b0a3e14642608c2302e618c4116861f0d1a03a49fa9085052e22dc17f84370602075c342820b056e1d3c21085b5217e06643de8553108a16b2b15c2c5057e38ba27ad48b0c6208b4260806b229612147708f2920b6147c28e91a32022589c97684f51d05522eadd8631045a01ac2428ee120b627dc28f851d234658aca458cd319ea10fc5078d38ac570414b14cd131a5a338c7ff8d38a347130461189f70d16171c7d391a314d556ee260861f0d1a265c0748631045a01acadd56278d1a0b44ab38f351fd556ee861848500424fd482d82970a3e0bfc8e74a0f897216ec45e8a0e9ee70d9c0d48f72a297427c8ce84a7213a120c035905b202a17b42f984c1184627dc30f852929920a641c58385070e0eec29195f503ba4c74add4ed38906452c86f89f71da55896023848709f640b2180c301086e0d32b00c85310ce358a4f6c555035a27b29b9c7251ac5355e257861f05ae4dcc58689eb016a19ec0d996008dd7129c1bb86eb0be6355ab11c1a710f958863ef8c44ac3f1c4c79c534589da0d9c7b9cf7302292c3625782d7161a06cc05a4b0d895e2c327ffc1ad08661cb47ff93452861587601b80351b65586e162921cac33085416a85890cb9585e0d38cf08e8712ac1bb86eb0e86166ab0ad0871a4d560e25582d72b0648b2b09c1a9034636a27b6c5c327423c440b585090e823db2b08c1d520e5583e07b81b1240113c627484f110dd5836171960b93d6008491655b38b7234aa2d8c4c5038e0314ad985b0a58712bc96150f5839643d2b04c0631cf5581e0d9916cac0b06f491755f3894e187c8ac95f30cbd580e74f868b1245580689f84a2943710cca0445798af215cc4d281f9143557fe4509002abfb51dc300c6c10ad21ac430055fb81f203dc2b447118e221e043a355f981ee00a2afbc78125f552a638994a90e8d57d693b84a2a44b48948a455f1abe232aa26fc02909be03faaf9c6630d161c4c3a355f1a98a399aaf7d4c51a2557b60df816b00a61294289859f0b8608f48568f5f0efd57aea248ea6abd30b2c95955e7835e3192af2cc79034a1fc2a32c4ab0c3e5194262916b1dd1578e15f8fd0abc34ae487655df9cbe57760658d78abab05b41d193a1037e47dc1034faf890e14347d795d51efa090c95555dba6623712825c72b2095244e1618912abb3126c89655d7835e3a0aaeac50d02da04ba927c739249d4c1e02294f88deb1bc437a9306aba741bc29b9192aba3121c1a155cf839633628d0c4ab0d16468209fc62b027d57360cd872d0afd358e2db8d62ab97176ca8b55c986321dea09fc4c5027d571e022806785aa019a7f1c5571fc557162539014ab87334484f8cccab5734c4ad58d20ab8336bca678dec837312ac28481b924fd2d960d78b64a597171c96555bf9bfa36fc64892411cb956f6074808f82e6023aaddc1c5040d56e62e38d38ab6f03bc0cf8114ab6b33749b08aec81a30b440685097862a064484b40d181c2) (ReplayFast.packedGroup 6 0x1a344cb83150d7e57d432d845908ba1c942718051119a511a0acc03701462c3c6c580590f821ee426082a11f7e0a1413e81590553520c70a415981461f0c77787bd1d9a1f1441484a717ee2fcc30f868d132e0c5435f95f50cb61c9425e925f1ec207340d795a3081621d4a2384090fc20562117c15d1a4e0c04117815d195508be0ae82a906b21cec7338e1524461ef4766822f14b2362a117c15d05522fe45fa84ab0982187c038822f08ee4a548e08bf917ea247a117c30102ba0aa41ac8e6724461f1440982bb17ea57c4117868b064610cc74f4359858a0c5435f83590e7642fc3de8ecd1b16296470a42a982ba349c0ae83011956057418082a92be20a6c26480eb1d26399c6c592230f8a1ef43e088011d9a1f7415d803f14b238540d7934511ea06c46ec44c986020aa40ae95f11d26399c15d84c908ee4d7c94a8bf50b624dda264ce6705763f443e088370f721f144008071007e13049da8f9d26661cd4271814d001e37641138365235204ba154c15d161e3a4c0318d8b08ee016401f94831c2a0aa4a6687ca8553155425e83150d7e1a3426080bb017a071c17192a905523a7c79a85b920e6270c6ec42a98c3e1a3426086830c1a4aa44fb89970b8e1d5c22185b125a629ac3be854e82bb0574082422f96c61304255861f045e176c9c2883d0f8e42fc15b866128ca18348e0415d86020aa461e815d0e760aa418084c916b92d262b0855f0a7d132626084c908ee308c0ae8631045a12ac30f8b4892332464491864d124913260ae82a90602132439d8b5d806e0b1448ec0a30f7a314c9ce8c788fef31349ce8c72899305741808631045a0d6415484b5284e325a154c4c109920574318822d055211dc23c8c231a3a249493785050be617b48b08400855312d40ae873b099200c418087f716ba3b0c14d80eb2bde247424082a89d8754f40ae4d6da0f25272154cccd055233ba5aec15d09921fdc5b184ab1dd215842af8631045a14fc68e47f789920574a9e95ef1a260ae45de85db234234e42458859102652da264c15d2a7a1fdc39d84c1099211dc23c8c23293a18c41168b5d1ada3b1c52c87cb0f7e488c72f8f8b1b8935b62af85610a7e382a5aec55f0ac214fc6c046db9c0629646bc44c98db61cec5ae84c929392d765ae8bd300b24752264c2c50abe158425a80311fa213247b787bd234216ec7668d9f14b238a23fbc4c102ba18c411684ab0c3e2d8c3fb847716934a548e08071123f42ec82c81ef03c238823fbc4b5058a00c435044c98c6208b42ed927509920a0c72f422f96c6130430f822e8db70b148e5422f845e470a29fd2751249132676191d286b3130430f868d132e12ac038947d06063ba47e0860d1dea157c20091c1238640ac36d86610672170476742f3897200b42db8479236e4c0c9d588510a7e4f8a0aec10506020bcc659835905e618c4116815d09921fdc23b84c11846187c74184a7225247bc6f08ec71c3a57d41178a1e8fef01648ea8e6d099218c411684c10c1e3a0a264c05908f21fdc8ea8e6c82bb0d6417984c10c6208b4180861f02ba364c0388b63123e11dc94a8e83225247bc6f08553143e387437f81c71f863bd417184c8923f247c25a80372b5e39b248fcb0f1b2505761798d9306b20bcc3fb816309820c040388479006e555c7368c0b24460aec7ce91d50f8a2e8c0a6800f00b6204c40084e3044e0d941d2810d02ba37843f0812f271a4634171842d06391fde58794bc8993555c77d8e6c85e70bcc264835906021fdc62985b7006e3ff464b47f785e613241ac84c10602314c3fb85550b6e12e430f868d132e00dc318822d1942129c16280a31ede1ef43e1847716923bbc0e58c792bea116432d84e326e51fde62984c10b6e15544e18c6720a605ac346861f0f7a2d240e381cb18f206c4b1387f588861fda179c5b7096a0d64264803709820c0430f82f301d60a6c3fa91a300b2520c9a78477123e3ff42538c230c6208b470195f5225235b422c491f9cbe0a0cad0891f0b8e3a3a9a7c5b7096a00dcadd51a39af20a0c911891f0f7e214ca3d8a2f8b8e367a3fac03708f24c0c7b78855057645946bc42f3a97a1fd430f84c1062a1a34179847720a61a342aa85b7096a13043de8ecd108a2ba417192a90e9e16b428c938f20b50bce2aa85b7096a00dc33389cf214a4eac42888551d9a2d243dc8ae9039a073c8a8828504fa0bca3fac4c10c6208b43078d8089930d642648301161e52c464b44c986b22c3c18685b7096a00dc77a81c703aa132423b935f0a32525443887bf24464d3a264c5b7096a00dc7b784c90576214ca9b8e028b63147428f91a286b334b42608631045a0c0430f835900e22d8cb2784b50b6e16c423b8479252a4d7c7a48d1d0a3247bc9258ce3143e33d43fa81a1038e3f0c77a95ef053619dc51b93cf1361287e25395f50ace567a2d8c5550b6e12d4b2783590602429442888450b62429442a87b910a616dc0188d132bde0a6c9998083001e287c68e8481145d287e0a688350ffa13048cd845119c6138c18680710f563bd48c693cd143e07b40978a2b06ca0c6411345b180e21a341818fc10b623bd2b14c5190b5928be03884c11e9228c4517867727990d66180835901d6593c66996291a3a595623c87af246e2c9c5928222ac5316dc689829b2bde48dc48f84772496))) (q (ReplayFast.packedGroup 6 0x265c0ac860f01ea0e8492d86110d05183e02790f91f12183a40ac815141a0a7a515c04f1f8d28a6a8286848847109c21186849443056402789e92705285e4cb833508823e9c506cebf27851b8650686e11a6528360d781a31c451b8e3718f2a93d30b540ac49e79a563a646ef92291d01277e4e78d25035a337a4e7c1af0352375a4e5cecb2c2e34924e2d6091a4d26eead98d24936f52d40c949b5939627144da89b68f932b7c56d876f15791b860d38cfa8c1f013c87c83a12486147c834814a86b34cb467481ad1a6504ee1ac813b141a2a6c1f08aae8b07160c4cc8e891baa12d44e746019a7232fca5e8e8e8b07348c6998c4300664f121f6c9e713760fd44ef43db87f60fd454b435988560f6c09d4301a1122e9a16ed41f2486416a0c6d31302b305640c6861f13d10a168ac8a16831b0c040c68cab020a0564142804d06b2063418082dd2be20a6c25791db0982187c30082d7269644fc6ab922d22b257cc012821b03ee07cc1bb83ed08ee308c90f905b0cca147c82083c70e42444c2c143ed89020fb2142c15906b20a121f6ca1914520fb45104601aa8a05621acc159269606345268159095e476c16e81b30aca159c18095f10982187c16b922d003a00844f582e306b211dc61184710c1a19dc3638ee50dc219821acc0311b16016425e91510f9202f216ec159062a1afc25784c105ba2a0c389917f23b60d64307860086b305640d98358944f5934715418d8c3e05640c689e9895e476c7ab82d7227e0084aa7418d831a04124e8c4e3287920f60d6963c8d1b580485242238f5e088a33fc923143a289c05589b107c60f741f58a25145a50cc521453f85ae20e2117cc95035a317a0c6c22f0a7e0564180818d0cfe12bc8ed8631045a1b0426084811846487c8b987210e2644a42858377009a0b5c6ab922d03ee52ac64b467f82b20634142c4af23b657f425791db09820b5c77294ad0d1652a20c6c631045a05640c6868d05090636180853f045e05640c69559192e32842db867f197e3ffc5808c668cff06cc2e38b0126ea06b41b384ed13a244ec4f4418d860214fc1178159031a32cc64b82b9197e10cc19188130a6721649e5418d836612bc8ed84c10c6208b430f868b0b8e265c16b8ee5245a3d049cc86e1003a0634a5a860d263611c433f85330f06081a264c0711e9214ac23a4489809206f47c6422f82b212bc8ed822f0d8214fc2608301107a28ec34594a915f618c411684811846487c244872122e5122614d8631045a120490f8eb70a1645cc32683770e363c147c1819b03ee07e42448b0f0b7613245154b0fa95639da57dc159107a0134aa14a3b82b220f411784af23b6187c16b913f098200945ba87130ad2136c240905a907b08bc0ac84af23b6130441e868b295257f448fc2d7295920f61178159095e476cafe8ee489135314aac964b1ced08be117815909121a36346883983663e0a346c64d22f51226117868b02b212bc8ed853f06022934244868d160228f2346c177006211e434682b7161e20e4aab93e3123d20e641e830e8d1b11e40188a3b08f200c4346828327c6367c2de84331f9d122614d8489285606cc58082d7134a20e415c8e5c90733a3c72f8fff1b9d12260bb803108f22bec5878a3b08f200c49e285db295a1a34392883909da12249bc4b0f809206dc7c64afb88f20a6c018865115f628eeaab8a3a95f711e4018868d050654c49f1872d1b3d293657d8158845f056430f84af149a08bc3708eda845f056425791db0982187c4cb8631045a2934117819b296a173c768867f0ebe2c3c32b87830e223e3400e8049263611c41bb8533040e06340a24b0f895e4e1a526cee502b128f674181ad1b9d28ee9f18d92907b11e40d68839a46e3532187ce6d035a3712142c4c10c3e265c25795f51dc908be260861f132e056425791db0ace05dc29f8631045a0c0441e865f16ea176c37087251e7a0a6ca5a85cf1da21a0c33f82e3230e1e0c1878285045e20e4526891f857235da187c071252a0c3c98d85250a66147c81b83a106ee0f1a41ec2d702b120e65de94c52ab21a365e88bcd044635e229fc15906b2130430f868d132e12bc16e91db16ea1c4c32f853f2ca6180229fc4af16ea197c3708631045a456a1acc4af2ad10a1630f89970c6208b4afa94b50b9e1a0c1718d810972016405e87cb10ce3c64741422f806211e422988391dde1c9478c415982b204120aed4b523b505660ae8d27006e056439d822f02ba0b141428359293a15842af840b0a7e068c05387bd0fe722f46c5453f8e762e545cb853e881738246bf840b1cb50d66a9e8158850b056414284ab1dd2157c2b08b6306b20e4c29f4359898258e4255830d06b105660ae81591a4d132651d876b1479102e933827d83464e920acc15d1d260564180827d053603ac0ae95f1058a00dc05187c31dde568cb01427d86020574162827d19550d662608ef52552076c3af42a980e2472213ec15d02b23a4c7e887c31dde0aa403884c102ba38540d28301053657c4ad18e9f0d160c3413e42a982b205747338071060257c426087f323910a160ae822f1cf509f68c689b082b308bc0ae815904fa34620acc22f02ba0c040ac8c9d04fb0c5435f84c10c1d05660ae822f1cf60b1474980370982028c3e18eef161e362c02c815908ee0aa42538e930c3e) (q (ReplayFast.packedGroup 6 0x17dc2ed813b030a061c3ba8a291e4a0f5418393d525a6147410584e10b8e14e429b8f3504ca04a44c189e6825324fc1fd8960824329d44f4811902b2063402794fd027a04a408d812102b20dac260861f132e02345d392431da2108c234846b237e082a09ec9e9031a056402794fd0982187c4cb808d027a27a40c68159009e53f453a8119011a130430f813b0eea06c475e8f252006107440a83c30f2e0994231836284e309c41fe894507fe24a2138c8f911ee0fec4834241803e4d0208cca750a8a02340ac89e9031a013ca7e811914ea10fc4814195973e0eec40a413d8caa55aa08cc04f0982187c4cb85f5042e52d407b916921f255ea048c1d728e90236120806b02b2011409e89570232063416e8271012202340e28195046a00a40c38f5c832b05645588240811b01ac04683730d5a187c558823522ba08d4035808d175652b426884c10806423433c83a71e8610640ca409182b201ac022823b090a02421d3c1170e690b76120806b02b2255c08c8271011a2eac54d408d808a0a541db808c84e32abc120c159048204641d3864f23b609c45de81c484e3255c09e818d05ba3c2c12083a70c9e2e7c8ed81590782080c8218f130a5e09c21e0d1471eb90e9e16e861f098206340ac811912e62e7c40a8241027a1bb478589570e7a07144f28f032bee0e9c132c26512a90e9e0c682dd173e090430f84c102b204644b9881512ae1cf409e81c5076a3d741ea87470d92454c1e086ed043a25e44788943074e258a39ec11912ae151655d890284cb25e43b7897c84832a840c6813d05ba1bb4785811912ae056430f873d038a14d40c48679030e42dc08b86530a8a0ed41208265053d15162a28775925a249c49c473d9542063409e82dd0dda3c2c08c895702b21cd433c81168e6b0d6432c88fd120e08ec1f888f88ddb3dec138853113ed19661ac83f48a6b3d740ac439192f625e43ba895485bb063409e84c102b20e4416e8b5d0a6a0ef4a828f248a6b056408c813d05ba14d40c689570722187c4f48663094e19e408b86590a8b118c69c453589a214d42a2924920b50b7616e8159031a04f457d8ce885bb255c16e86ed041627a40ac9033072213044ac46ed82b204644f281c485bb0564260813d07222d740ac811912ae04f410182dd09a21cd4a568b9d07ea205c0cb8f350dd90fd647e890707ea23da39ac11912ae04f41c886530e6a205c0eb91db20ce1bb608b835885bb0564260811912ae0e44106820312e6085c12892490ca6100c39a881703ae476c16e94b50a6e1504376473592ae23f4483861f07be0fd447d88f7228e194c85b465994e61cd21c8caa1027a056416a933f04a10b76260852b0c22416c16e852d078d04f609e81730f0504f63c1868b031a130430f813d1e260f045cf8391102904f60ac8119027a355c54c413d82b2046434587830982187c4cb8217027a07144b989670e7a2ea4a5a82510cb242da4b3c68b153504f60ac81190f0604f439e925d19d104f631889570d161e0c260861f132e259c2e3879f027a2f3429a82708f07255c08c815915321e0c022806b172a02323c1ca990982187c3458957023206340ac8e890f063afc0e285c71d491e0e3c1844121e20a7a75fc9570b8e0832744ca990232056474485c71aae04640e2895702b23a964f2820a9d132a644ab811902b2171c1068d579e8a33a616a825095331a2c55043e5955a2a641f28ac2981f108c77f4bd193ee0b725e6c79b0f3e1d5c8104bbd83123d725cbce5d035e343255dc8cd19c606b469649579576255c08c815914ea01145cac29517561c425aec6510c9e587c1284b0fa9ca00a257dcf431eb9255e55084c114ea056455d808b8116255c9f34abb94ea0564558c04523b12abe0ac80450e212aae0eb82dc9543056454dc2d50cb92a5e260842306212a3ea72905a950727844d8831b139129d60ac818d238a03aa39acdeb1d1e34e439a8eaa94e726dc4c1ce8f08f232fa1d3c10d074d256629589578cee3c9208bc983022e25644ab4a5f840a3c9c106452b88ea14ac2384a5b87d20fd4555475f94ea29cc3ba8a5a884f109c3af43ed87da1b8452f83ff07e62aea510c04f01ee43e4752411982b204641c98a21098201acae384038dfa100a510c15914420dac0c68a83053e099c7924a8382b2293602791d8947716ec73b4a0d8b763a3a08cc11902b2130430f899714420d74ae34385870a2a845584385870a0fc41f28aaa870b2a3c1ef8a9682330464260861f031a056410b8385141a28841b6811b2c3228a62118997079e4b72506c159031a0e14260861f132e28841b592432c32013ca7c49e5830a3d721c2c391070926de69393771cf51e46a778aa707b22ad2388c21505aa095a1c2c385053e303a08cc4c10c3e265c0ac8a2106ba571c08c443f93ca10fa307ce6d1a26397ca458d788233183c30f84c108460c440ac8a2106d60db41ae8997031a085c075879101f2046436382030e2240fc32d479182b2085c510835d0982187c4cb860f08460db44db861f2c320562388c20504061e443888a288c1f0564510835d0982187c4cb95c702b228841b5836d06ba130430f8997031a085c0b5860f01d6283407a80f907421b1c13889f721e21d54222852b04192836510835d02b20dac260861f132e490c0278029042a0562307c4c10c3e) (ReplayFast.packedGroup 6 0x43b40f884e30dda2d1c6088b651809040e1c6839907721112046c65d0bde0dfc1228067011a3c2c21b8102811b019c12294f102363c240759499028a39dc046814b1e8609c208dc245087a10dc921865d0bea17bc5ba806729e206141268f3b01622e9c08f81310236480c36391750e46499431a4185848a10f421b92430cba17bc2fb85db06fe019c14894f104820ee41a59323222214ac238851f08ee09b402786ed03090ee61978f248523228448686af0bea19741dc82db05223c24785861324921cea122c2450dee1be46db8c24848b0b54122429187fa0ee4148870b090a1abc75a93e687fb01141fac23f076d0fc63b0875b070e1ab47a843ed87fa41ba1dcc497229d06161ac8184871f25541f88942848b019c1bf865d0bde09141488eb526d109161dc80671f8a19741dc80eb0bea17bc1bf806707da0e441c7871d04890fb632e83b901d617dc2ed80671cee05740a2939b0e7a0c4c1fa86590736288437042459ea209141c489f8877319742f7837f00ce0ee411b945b07da040a09dd18b02750fb609d841d239d0ee61a482f700ce19742f78349264650b49eb85f50bee176c5ba837f077236dc0ae873d0e6a013c17a900320d255ec1b5917507da1494888473d83360614027811b042a400c844802887733d441dc9003003a1cee23a853108e102360fb81fb01191cd630089e6852301141db424581d6051473b8db702b63d444b683890a5a150493c4103846e0a4475a8103048a052488846ed92da25e43b6897c8837106c97d46e3893a45aa365c2c120951b26162963a8d7b027caf2468b8352579a33cc2d52b09195625594da8c9f17044ce464ba98a32f230fcbcb23e514be35e852e8c071be4371407380e6459a0b6c16d1f5d16c62b0924e8b07128489f44c9898613222bbc48728950ca6194937a8a9f12ec5c145458956470229dc09b1c7514d636588188a5f1ad4504452180ce47b21d2c04b159904e61d2813889c3026c30144d7a20a557a098c0f909fa2e9c098446b835e13da234c5c302e63d2c2a844178b86105a231c6af0d761d1a22acf5d262a1c42211c0331105105e0b9854e87d72b0c4f083eb15590f9621983e487ff1be438d86c709b613642a643fd8a76464a1c7c8a1121a04ea10bc4852c91056685f80a503463842033c159071e0b540ac80670e76187c1fe84ab042e130432f8663072647021fec39907f90e3e0ac82d502b217d4033821707fe0e641c78d6c87ff05642fa80670e76085c1fe8ad3293a019a1fec6b520ae3d721e0ca1120b50ede03584850fcd0e9e260806b080627dca314331806600f401c8c2e860313044fb82dd9846022a11cc95312de52843bc8980832b38546c58dd919563b1c693418d8a6e11ba0aec9831d3d056e2dc815a828b051449a415b8b7639920a2c923062e24f2046c08d12d904f64bc897d0ece25ea08ccadf15ba1dac55e408d92fa1da44bd408ba4864a341d0406782b2187c03382df095e476c91781b302b64122033c11900ce0564044c0452185019e0338159023202342fb8089027a45140fe8201011504f604481590232011404684c10c3e105c0fe848522420482045c06b090a154482d84d7227102260338119011a02240ac806b0bea0dcc1c582490472187c5d3808b098201ac201815908aa03f2045c0ff0d7a4572044c11902b201140468089027a1304045413d8c9a400c0ac408982320564022813d01120b54801413d80ce130408c806b08060564022808d0bea17dc10b861f090a416c049851f0a3a08fc89c93490b6251d49ea8ec50eb207e4342841d02890486260806b08060114049905b046e0524a3a406782321304035840302b201147d280668233056404685f5031a085c30f8119072619343258649024206540ae81c5102e04f479d91db02b626d20cac4c1071a0e742018373053e40c209ec121011a046432581590bea063409e8373047209349fd838b070e065407581dd0405065603884df1dd104f604681190c92192c32681590c3e476c0ad813a82430464345818d0242370c09e414b9256253a090c08d0232192c32684c102b2187c090813d0d6a08547ae8fe50312457209ec159042e02342fa81190c960e4c0ae864d0c3e04f40ac8217011a17d408c864b072605740a5415b8e42056a0a5c08d0232192c326861f23b6052c012913e829728ac0ac4121811a0464324868b14ea048437b86f9022e3092090c08d0232192c326839302b217d410b861f02ba048409ec027227e476a090c159042e02342fa81190c960e4c0ae8a750c921934345818d024222841fa8679022e1b82090c04f026650449b689f71e26093c01295ac8233056404685f5031a085c260861f132e04644f4812103ea04f44b981c51e7606540f1824125ba3c941ea9003060e4f5400e814b1f4e07dc0f181fb0aee147419841858b06279a0a5c521029504f60ac811913d2187c260818d0242013ca7e8195027a046e08d8240827b27a40c68159009e53f4090861f0982105c4cb808d060205640c6861f098204844f4804f29fa0654801412992aa25341ef897a82430564046812914ea04842fa837307120e2c9fd84d10982187c4cb8973023207140cd85f70bb614d40c2920f1e6a09944f389830b0504a60468a75024213040ac82170c3e265c4b985f502320714a5a8a6113d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x439c6d74271896a04a43b28631045a023412280670522421c1388d851ae2315c1ccc03f08d509c603390870732149474685bb0b860ee41388c6b06ce10cc54f83b31579149625a8e3f191a00cc235c4792a7e1e921ccc5bb1cc635f471a8c9b258e071c0e582711fba381a148c1290eca18c4116808d048a019c6ce85bb052212d43b283991736115617183f9895e0b5c3128ee50cc208c438b8f3c873339449e5885310a2219c39692c10b96358c6fc81ad09c64ffc6dd4291983612bc7318e711afa38d41fc885f27c2381c0928dc8849b418485f41298eca18c4116808d048a019c2dd84b5052204a41268ed90732334a1fecadf29e22af21ccc4b508d5093603382450eca18c4116808d049a0a44255839919961d4425a85bb0eca13344288845250633b42e183eb95be3d1ca514399825212d42dd9539099904a603382450eca18c4116808d049a0a443a884b50b760e641f58cc902520bb4266885910a2226c422845487d712d42dd84cd10a61efc1f58d672c5e42fa1f5c4b50b76133442888451d9a216444d88530f7e1d44255876500ce04a41768edf1186428c00082b70c2a197c97685db0a9e11dc3d2439985221d442dd84ab0eca38ac67e8d6500720e643dd4291896a16ec14883fd0b7639d488f8d36852338d46848e3f1ae200e42324265a4461f144098b86849b16ec25a8245049a0a4413283eb1db2334a1f5cccb2c6e35da132c291049a09143b28631045a023413284b507d611ae1768b9a87d70a44126803f048a1d94318822d011a09942dd834b1a222c945938223186a12d42dd84cd10a621444338845250633b4794965119b50a463b28631045a023412684b507d633246b5803905210fae12287650c6208b4046824d04ca1d4425a85bb00ce04a41f584cd10b221444258ecd1dbe000423594171a0511ae2dd83eb08cb0afc3dd4455890a153a1f5c4b51c5e33f42aa8039294a270c0d28daf1e5237b2094c0eb12fa462ca788f470251099625a85bb00ce09941f583fd9afa3b6466b43eb87d6019c1fe8d37007e16ec7fe8e711e524cac70343fd807e306c2dd83f91ffa34c4b2a8c4087f32f74738822319350fae03383f907d6345c6988fff19cd0fe625a85bb19ae365c9e98d5087d700fc2dd8ffd1ce258c46e44271813612d42dd844708f2016498193fd29823722132cc1b096a16ec6848e511ae22efc179803927a63234a528dbb034a3ca46fc424d80ce12d412285bb0eca18c4116808d04ca133442c884b10a61efc3a8824d25da396468d94171a190936433824c84cb398c6908d851d0e568471f4245848a039c586424584ca349c1328067048a1d9418a86bf011a12ac3b282710b7634dc3a88af687cf26bc7e843b98b8606e21cfc1b50ac60ee2132c2651b161d9418a86bf011a09141328067073e0e843a884ab04e20f9c4e284771ed90f9e16283ab1bb20f860da856306ce06a41dcc74313ad0e860338e9c873f1d9418a86bf073702340824399856e23cc57b42df86ce2aa2132c765062a1afc046826501d20b7c08242658eca0c5435f808d04ca00e42dd8105297a314c1a5c2c50f7509c6ab2875b1e8e551a132c5bb020a00dc16287bb1b0109161228765062a1afc046876504c909b62dc872d08d50916122806704da09c2197d18b285a08c2195cf4715bd09c613880e927b634da136c2450eca0c5435f808d00ce09c413642df858a201a148c5bd2c5909b607493db01d209b475485bb0aaa270cb1b90c51b7509c6074876529e21d6c7a3942d0d5a0e44385834e84db3a1c71f8251a0a63bc4ad1424f94b2506494142458eca0c5435f808d04ca16ec1278105007e09441228c3d2c8a314a127c5bb096a093c266885310ce0934b208d1c84cb26dc08282c51a4d094612882451879094603184792701093eaeb8d1c849b38e4ad18cfe848b0414a5e8cd31a5a2cec59b822283e336146528a591c1d062e2bb890c811b0234257922f036619e20c2c5b71b31052e56f8a130b562b420a2c1451382293c1f18a56828b05141fc83e7152505164ed83e113a503f63e4924d0ef21dc4572408d828a019c04682151eba0b547928717083a558c189839b073a0e240a592630caa0e7c07e87a882973d7438b81851e7a052a0c2cf5d0e2e0b5479e8bab04a1052e0278454828b0514853814b09560b6c79282f505ee4bc433c81b527be061421e8c25074106169eb86011d3d052e046814509560b6c0338f47042a3c949318679073e09140a5843d065e0ca48fd86ed03e23f720a5c4ab0cf206d4978862509460b6c9318f251eba09941959003031606140a5418b836a11942e194b9174e062c103418588ee170ca5c8184848b3cbcaff424186624a6a0c2d0272379052e55c8ac70ede2b2a0a2c1450bee4d620a2c2db011a051410a8f5d0e2e3ce479e825104ae2c4c13c804f02ba0d643008d2b1b22495c658414585b6019c0468f471eba3c9438b814506523ce479e8250828b3d7438b8f251e721d1c79e86d921520cac132413193f61db44ff408d811a12ac08fc62505aa198208dc79107d5040e79280b1a736558a046c08d095e0b7ca4b408d85aa02340228067048a0dfc32e90c301d23c248c49368811b0b54033824505220dfc0468c23080611dc00e8025020632241c686b516ea019ca78824f23f602c47ae93112202) (ReplayFast.packedGroup 6 0x11ae1f688a1020a0b147b78a4b08ee0d9c7c58de8885f46542dd8d371d521cb48ce8555035e13dc0168cbc87fb00cc23c87a487e71d941fe8adf08563d1ca168ee323320d221f0c85910a2226c422854e877b4b74013852e86b7130c0388751096a16ec1ad43998ea212d42dd8071098613341adc85107c24f4442282e30c0e3bd42d98474866b2b7ca788f4705bf0fc477142659b3a22f471341c9834a5292078c3f304ca12ac0e482df062a0e643a880f10eca019c0da875d03aa20c47f4871d13fe10cc5628f43082a111455483bd066a26540848cde866b1054033871d057e06a417382a5066a0b541ad8a451b660a0c63143f384ca12ac16f876500ce0fcc33c842f04ca12ac0e4875107320b7c2198679158a11acac189ff19e2067c3f58cde88d707040df8d0119be0d9c1d98aa887e7099425581c905be0e643b280670cf20fcc217c761231653c43ad8f47070e122a1f9c4330ea22b141f9961312fa07b47fb43f3885e27fa132c2df073210cc1f981c9062a1d44078876500ce09943ae8d2513761554a0b872d1182219c2e5857b0336277c271961102d604bc38e8f43158909963a8846b04ca3492235c5b9282e230443385cb13962f5c48743f383920b7c1cc875101e21d94033843308d60fcc3b0918b29e21d6c7a383872c221ab41b983e487e70afc53f81d507e63bd40cd89cf054a50ea235c4330ea21d94033846b0ec2462ca78875b1e8e0e1c7ae848b8d5a0dc41f2446b813e272c4ff8455958a10be0fb897c87e727fc56281e303ee22d216fc2df0732399a1f5c2e305510f8626180710b7612ec3a8885910a24f4444d88450c0e428c23a84932c510e663b280f103921d442dd806707321d84a1681db1de90e6656f84bb099a4f4430384c885cf23cc53f424581be397a0e4c3a1039203c4033824500ce099425a85bb0731091625a85bb07c20fac12282e71a1203643ae8bd7038237e4ac78dba85cf12acac68b430c6208b417342458b7612d41f5824504ca3422122c5bb2b1a2d0c698872d048a31041f9861f19cd0fce25a84ed13da11dc3fc4245896a00cc23c9599253606b40d384e3048a339a1f5c4cd10a61efca3743e19c7e10ccac68d21057e133442988590f7e204c7e892b3064632943d18dd2873f06bcacc43999db234da175c4791ee10b9e261956a85bf0344078426581b22c32122c93319f10726078806701a239d2094c0671d1903c6122876500ce03c41cc8751025207240e084332c160704a1682d7161a560c5628f8f03da1d320e4c7510eca11543b2806708660724a1694531589072654594f1150d04a61cc875101e212bc09482450eca019c35f8e5b011a38b40e481c105ae2c34aa4958311e63e3c6e0856321060d9c3a181ed073e294c1f98a9c8393056c732855505ae3b942ed8489107a3702078c1290eca0e643a883e107d6122c235842f199e10cc13282e305d60b9c31282bb00ce414c3e287bd0f82204c3ee940906460a040788d5b036a158c16f89010e3a25f40f68ac481e30264223855b1d9212ec0d183790c3613c40e480f124a513c66278b5116aa3ccc3ea87e109e235240a981bf02ce2622278c03f06ce03bc278811484cb099466742df8ac606d410e80671fba44f46a4874305bd10be094839907c20fac245846b09761d443b282ed085e10cc15c92af043a019c0e381cb19e206d42b18fdd227a1d0c66f82df8e3a0b7a235c76508d60bb4219824d16620234680424d857e0932245c3eb07c20e64094848b0a023624b1b8cce8a031d443b2842f1a4a26ec2aa8fff0e5a505c66f88c1117e219c76685cb0af644244e584e3290a30e2217c2ed09761d440b182bb2446519c3e287bd050209ec409889b1d9a0c84519866f215610bc37985cd0c1207348c1448b87d60f8409487650916023468085d11c85122e5f785d1166111ae5a9808d1ad10fae1cc83e102521d94318934d1a3235fc04682ed04ca38da1f0c3990ea204a412287650d7e396c04683eb1a1e38b41628bc91aea1afc25d8067217e1ef43128ecd273a37fc0da856308d601ac24581c703ae02fc3b082e312020f541f094850a2a1404773964287c338b41f08dc08917158c0da8e2d00ce3f7489e87431b821c740d4836713ad11ae6ba8d0f217e1ef49ce8dff0ac63b340758c931ec20f9c17181c712023f7438e8dc1035224221f5c24502521d9435f808d1c5a343c72d96371cc90e6609483a084e33c8470c422f85722caa094c06704e21d4411781290b761d9421985c307f9093e9c9910882531d94318822d011a04a41179087048a093c6b98d65189600fc23c848b2a82214a127c2450eca18c4116808d025208bc1388067049e421c0e08751096a16ec25787650c6213344288845250611ac1cc83eb2b2511ae640803308f254fc513424f848a1d94094822f210e070413887510b7612bc0338c91049e37f41f5c2d7161a0fac7c7829183de420a117c271025208bc3a884b50b7612bc2668859109610cc76e877a845f09c40948245045e35dc2aa94e9033606b4aa48d44845f09143b28631045a02340948271052211ac1cc82d7161a038c64a84890aaa08bca744399896a0e62235c4b50b7612bc3b28e5d279621447668845250637f45db8c9100b2115405e42919c5e38ac2dd93cb10a6214441a884525063b946f685db1602)) (q (ReplayFast.packedGroup 6 0x7e47824457858212a4240926d1d26565c6ec415f96c650540af41219a4e04841c08457058211d46588b072bda318c01a81a9014e1f147c285c5160e2c2c2528505289216c49758c750efe185c90e855f195e494462744759d3e0b0428285c521161f147c284a500a642cc2ed864124761c942c980871d39115e09083811d2632ac69383f3a1161f0c77787c51f0a12040d783f2870304841c095f10536115c0e08559289226c493f8e15033e376222bc105057a3a4c3998a430c0a458c28592150cfd0e0609095f10536104c1f24375835e0dd2115c0e304550dd69ec8258846f1ac48d64121a66e05cc84f8487008e0484271850d046e409c03583b706ea1b0c264828d052a17c480a849708de19940458f0729ca40341e7900f25ce3a7a1bac2c1008e0edc035909f090e05cc09084e30a1a08dc813807708960e0480a849709363e947da866522e63ad422b837505c2293c53c8a65131a29ec36a847b17721c0222bc06b08de147c14a94750eb211d21c0c487204e143427d804700ee112c22b9125285208fc5278a65224211ec1c0884328fe22c47e586cf0a4e29ea264c1210a1a142c20982e11bb2546c08242378b6a171c69584c91d3104860b98487008e116c7be849700d6448486183b71f6a308c237947f0a3a08dc1e9816d047e048487481f903c21d6416084f794e2282c2d38a7e87a73df4243804708b6125c7da85cf218605cc98e846b0dd258fc9c84237890e011c22d849700d611bc28e83b71efa3ed4a3f8c232242126c0b984f7047e08dc75c812121d253941e982b289ef121c0b9846b0aa2171c74f415f898601c49af8f490cca148c29485cf02be19f2115c4a9213a405478290df2aa608fc769401389760a0c018822b002504d60a6813489e34bbc3cd4013a47646c4009888c899351b46ef448b83ae0f3c2144475a2261a12235c047213a117c24b90e51f6910be04c8d691b1e10bc911437591aa0dd4049442f8976229a209c2bd058634021ffc2c72a250fe60c7802887e7545ca7685db1ecd0fb626180710c5620b41f68fe5152e419a1f6cfe1105a0c3482c903b0eaa47241eb43e585c228721eec2c105a624d21d8d235093e17547da43a1890e13043158ee106023ed41ca8f9e873718ac889942487233adc90f8f490b9e4492155c2ab054a51742514381a1d201ac373905b28d601ac29494e51d7253221b8d47317b50ce624087ab06572bac49242e7aa2e200c00342df857a17949f94261842a2c3a0afc7130a461e5438c83ff0945052e161861705da12fc4498b791dbe22e485594130cda09849df805f0826460a09ec4c1010e3f9209cc48126bd048e2418a6a82370a5460740fd81e2034409c81232ba603f408d413981fa03c4253876500ce04e409e876123165594a7883870cb60cd41f2879129ba399209ec13902961d4406880f12ba603f4253815f008e121c22d8539027904e606880f12ba603f48ca811b9d2604141288d2681a303f4078876500ce034408d814b0ea204e47a390a7213e057e14d95f1148904e60338765065603c425381390eb61c6ca9141538eda28b48fb8a408237019c07e814b0ea20cac2dc8e9281a303c48ca80fd023603c48538d27020a512401b82c51c2a068c05387bd01a21fca08dc11b029703f41d041398eca2b9c3bb8773158a0dc4572411b8ea203c407e84a70eca019c19589bb0b722fc495e8e43058a0b9a084c4a722bd03f608d80f101fa0424091c1230cae3c140fc8f828247013409185371d6d042607e80670eca046c7a381090ea20ce2084c0fd02361c9409c80f10b8612d42dd80672ba60b7c23591290d924f4cb1540fd80ce16ec19587510ea61bc44b6876502363d1c09c80f10212427c3b2814b07022b6c07e85ed03da07f47858ad71426264451b81371cea306c29a8cbc8213019c07885bb0272046c3b28f4712da0cac3a887530de218c41168463070201dc06e808d18360e4456d80fd03ee07b40fe8f09293250cc4fa8a131322184c5448a9f021204dc1d88ad902be1f840a94391808e3cbc1db43818eca052c56d80fd03da07f47848f0b142626443098a37026e0ec456c82610c16306c8c1414b87da3cbc51b864b1ce9046e03385bb02961d4419580f1094e1d94033811a8297019c07885bb02960e042e180f10eca019c1c8813d285a0fe21c8c5390a82487a1c0c06701e216ec0a5842f056e170c16fd5d308e904f66db82010279052e253876515ba0cac16f896d0ece1d3c0f68adb02961c0c48685310be61162173c2d105cd0dc6381890d0be60e0209cc39b0ea216ec09c43358bee5222195c765066904e63b28067065604e47a3833992fa170c1008ac503f227fc3b283ef07ba2aa498a8ab68273019c19580f1094e1d9408dd5d302720ce43b0918b29e21d6c1c383910d5a0dc40fc811a867325f41008db682730fc445085430a721504245852d155226545678acb28362b54522807b02710cae3b283f306560ce2245c5390a82116216fc76505bd11d625a85bb00ce11d4698872d08d511d626688530f7e028c9598037225236ea19cc76512da0ce416fc2df023111ae6989599035a44a4673442f894e525a1cdc2d101e20e6c2e18067085d0e6e0788067096a16ec21780f1094e1d9403388f3232a18c41168d37233a32f4016846b0dda4a8c07082c50735) (q (ReplayFast.packedGroup 6 0x42fc3e28f8524761a9427187a708ee1ef4223806b0aaa153c02181671ea6521404983b504e210ba1dac4c113ee416c2388299076a0f0c09781f9202d153ea39927c86a70d4c29d454384c2004c73d80cb1a4e01ac7498541858642fc3de85411b163c849838e148a83155416190bf0f863bbc3de84471b160c946ec81ab245213b489840fb9a3212f4459855517be2f84022853b1e4239fc70484c101f63f940c78fbb061614e6a3a83b68a63171c2984537abe20a6c2ff8e7b2a9651cc4904261802609840b58e9f1cf6349c6558e930b8e032caa5803305864eb46c587bd1e420f9c70a81c70a6306c410242619cf649f46938e931bb2111c065833109da06ac9d685551b161ef43e183251dde18cca23412189522cfa009c261009a49bc13080130a62048229ac481243e3adc37384fb203212a480d953521d114c6240921f09c653ac292cea7251e06b46f342618a4a427c009852524de141449284810b86014c13080eb1e92173c87292610aa207cc2cb452f89c64a3a292c121002634d40918ea68a2b2aac10444df8b8e25b2130c29b04c2248a1e9cdb91c9d0986a628cba8027004c115826087a3214c4338f6307a1000e001800911590986009804d24de09821a9c8b90b5242aa130c26100260d4c090437385824fca1a9c4a924da120475b921f0bb61b9c271837706a61ccca8b8fa91ac50d4e14d9559144a0a9e08283671bc10a8e03884c3009a12a406c875d06a63c143d588b5054e076415184df09450986009826106e50f46a8b87b320c90dce1b982d308ea0b0453843738902487c27d8eb70bf212a493685b505a63fb410a950b1e0a20e40f98583204e406c874956120462bcc8248ff107a20dcc1d0c38906250986009812101b23c549e78559095225b42db82611d55048e29293ca8027048400983a102460f4c16095b905c229c21e9c047076e05cc84f83a10906048c25a85b50b6e096c59a8d330a2a0e1c2208a810e1214742a8879f0f3a464477086028743048c1d043b1892e11ba1d0c3b10582011c25a84cd10b2204c1db829504f2427c91c807708960c7c1e98b351a66570c17683a12b550f4e02384b5099a216440983b704f20c7c17183230a56138c1e9928e8a5742747be849b14c50ec602383b7052a0a3484f9239096a16dc59a8d330a2a0adc10a83a10761145691c844b2b86026c84f8b35008e0edc13c83a11a62185c4bb82ed00220c7c958880f0b421fea091d09f0586011c25a83b704f2048c76c84cd1c9a214c42c8851000200d43df88131d9a0294191819b08560f4c28a8e531b7a06947948dfa8a2b48e42e38f4d071e071c05d8d4287a7066c84f816d07a6171c1ac43d394e208ec1f78a9e824716dc28a85b7213e0e3c0918eaa871f14341e94123890e268c02382c3224216dc1db82792472427c1c787c510260c7c19182e30856048c2958b791d5114ae84f8d92824716d40358173090e048a28ac5b5008e0edc14682950d8a14548aa93910a1a125c2bb8f7d1f6a1c2c1d091888a2b427c91c86c5008e0edc14a8279090e0b0c28a8d991bca2de490e8ead1c460c0418583cf1f75145684f92390d8a011c1db829504f20e840aacea916f2364a009c12102aa14542958c431a160af45a38b45090214bc699926f2892141449285c3003a008467d85db0aba004c69f84c113ee3e5c23892d321ca1542297cc431a160a0c15e84b50b6e4f2c42c88511026211418f82e3099203ac296c29b124514ae161851502aa048425a852b191e488c76c87c50f7a2e4c7c28ec9289242d44928c7f18da176c2ae91fd113248ec62c81c71d76330a295c2c3053653141f2451582aa34e4090815500a612d49378515172632e4266852590a61efca07451580a649bc25a802d1c9a16dc75544c9a6be508477a437ba2d255ea0aac12102aa0dea1c7d223256636d21bdc4810b8e0a6c1bd94490a0a42d449282e1058224d450e80eb298a0e3c7a4898b21ca3ef44e0437b8b8e12041bd805102d649b42868551092e117c8728471004647a21bdc5c709920b0c14d837b2ab20f92264c29b071e28dc2db8d2c871f531461e437b896a16dc9e98ed9146e531462e436985863f444c580a484ab1cccacc415584aa03ac029926f090208742e3844b12da257c2db8d93071e04040b5850d11e23e044b1837b10c21eb43f4836902aa250c03d824312450e3e029926f0902171c4b685b7181213241c7845d08b6176c2f885f909f634b455d8c0d058607448b9946b1d510e3e029926f0902171c4b685b71812233c46884b5092e308c6598d2d1bc22aec02c82c31fa200d4481923d0f8a1ef40e385a10b4a3e149ad8969071e3aa428f852913ee3fe21c7c9351f02258c2ed82490c82250c1c7810d03ea23c2264cd2d1bc2395470e425580a612045b184c300e250547a4826109360954264816b0a1a3e0477e918d025e092441742559e9209549af42618902014c22e845b0bf2057a12ac51f282a130c5b185c704c20aa41398fa7084a1c247bd84d124b60952212c79f084a1e72130c07104c1048e1d0812309823b8482d87090d0a1474280c6030aa1132626084810b8e49b4286816b13ee126c2a8887f08af1c24045412182423a6a1c0c4a905a608547f288390b0504861c0812108ae12a4943447b87de478222bc457024111d625482d31fda) (ReplayFast.packedGroup 6 0x367c0658cd300720b0c05184b52b3a11dc3de8099088e175431b80451e9e1574035935b078236721e5cd9f05820f2c2ac8cc8879700e416080a30f8a204c25a959d08ee16ac17085c514e20f2c93f89d9138207840fb84911416297452785a707b229fc75e8a56879717140b985ab05820b840da92410c6a27040f683f714b909061e5954b0af6055425a80ab0c3e090461e8479099621447668a5919e90eae2e281bf274214240b58f230f1a0eaa120c1b52142240c1988c3d19c611e4145810b0481187eaa584b501960b0c01c80cf123a06d448190a10352319a1e5c57b02aa02ac30f83cb1a720b0401c80a32c6a1ef21e5c2c1008a19541e5806b090a0edc13c8657063e0bb41e08d368caf203467a8ce3033e22f21e5c1730b8a06fc1e593a10b3e1424392873f0e7208f43638ee1246234da32ac4b50072028cace87bd08ee18dc9ce804500d60edc13c8b7911662a3c71346378b8a06fc11a923e8c3f15ec0aa84b50c3e02aa31ac1b52106081c7cc92aa8c3f01142ea8d39218605cc2e181b50ac64f7c5c080450072567423b9027067e071c0eb8a1528ea015c049433f82e6170c0da9083227a3d3419f92aa8c0708ec1db45d59166172e24285bf82e6170c5c0902704764aaa2bdc0130af516ae17086028b4727d44f785a313fd15ee2bd810487ef0fdc1f78a7d149e1cfc1bb457b858215662f283188843071c89e84211e6a29fc2d385c314e110860e3913d036a2e042e28a710b4e29fc210918b1e9a1214220830082ab055474d427d84fa028a29bc6171e1910bea689290832b01ac2e08ee10982100c2ca415582aa02ac0098e9f032a15ec9828d26832b027caa58537019610bc6ec81a9032a06d4481442f8b8a06fc9d0850902d6013c791878d118a0eae102843b286a152a0aace9f02aa172a18cc5ff1f41055605580130632421c0aa8d2684770a342e281b50ac64f7ca3a8fa703ae3d3211ac215037e490478893a10a1208ec96f858882ab01141db8279090a17141618039275a2de43de939d046a05542b585bf10f62104161827900724eb43de8b7902e601dc9ce823508fe38546ec8ba3036a261a11ac28d02e6409c0df92411e221424aea91751c3208d49c443198b8a421c03b856b082617fca398d270f4e0b8453790290b7d05566ec83ab035206d44fa40ab802602ac0aa8e8a85e7442496290ea82ab02ac7538155019602ac009831905e610bc6cd804b0b6e32ec01984790f5e2c7496b84511c4a466c6f3814d02f110be065842f18aa242c2c5442f820a32ec1eecc13182e088a179c0cb2a960bcc2178da085e7552c2178d3d198230a461582f286334cdc0aa80cb0156366c2db85551a6a0c644e18f291bcd0c6669a932b1c49055674d80ab802602ac0aa8e82830f06b46a3415587ba16ac05581550ab2004c2db818701b222d44b681e5221d061e16993cb10a23b342db81870022234447288ed040223a418c8f771b01061e6c0821505a64f2c4288ecd009615541928615055e41241718ff31eee015c02c802918e6061c07b82c1138206b4630455981c623442ea43dd8b5602ac00981550ab20f742f8c29b0bfe3284a628923147e036448543dd81c6234446783dd115915662d580ab02aa4cdc00993cb10a2155425a853b1d9a16dc14d8e8d0bfe18ac2608ca1298a016451f8a3711be02f419282e30c661a14747878114850f762db896d0bfe25d431985f112f502ae2ac80ab019616ac0aa83dd096a364c659860b80660ff423c928927c50f7607183dc8c070b0449a45d5919e22b4169910f126a066c31b95988ab316ac2ac81550baa02aa2f8c5c70e9117562db80cb0baa0b4c1608a2f14e1175622393cb10a21554192861527962144766885310ce012c10a900705c63ddc7f9805700b231e4afc83af9f36319a055c5ab096a02ac1d785d5190e51cc1fe45d5aa3232ca1d7c15500261752055c5ab002605542ff9473020a4f2c1b882bd10a629e47b18835015619041d792908bab038c1b845d18e9225ea2d5c0131cf63a4c2d585cb8196362a2d9cf9b10d2466a2d5c1550b56012c2ac80130d2632ac5fc805905a612f404d8555088e0b0439994f51d3a4024315830b060e0b8c82492d3017a1f2c4338f9b1bb206f48ba850f242a29f22d5c559002615eeaf8829b0bfe51cc51f4577835a479a2acd33702a9153e2db84df8aaa0dd2138c0131cf50986022870682ab0554696827102aa137c13080130b6e17fca3995b915ad09c60aa8d2d04e2055426f80cb04c24f2c4288555096a153c669853b1a6d153e24293cb10a221142aa85b700d612d482d85190b5a1d3c03584c10806011459c862b076e147c342830b28e9055626f827104c212d400982c30072393435085b708ee0554161839b8bfe51cc7d0415581960e6c02283b704f205521cdc6c5008a01ac260905b181a3aac1db851f052a0e6ca3a44df80263474130801307d909c6009827109be552c1b844df80263474009826104e212d426f85b71d05137e76c8e4d005a320a138c26104e2552c26f8d2d0a8716dcadc896c89bf12d41618039019e39342db8cb284e30984009827101d60fb46918d1b085f16dc26f43ed82463a0a138c0131a3a098400984b11d06026425a85b70aaa3934004802d231e0fb465242619a4e004c13085431cf6032c74994730826)))) (q (q (ReplayFast.packedGroup 6 0x96664a84ad0382096464d8f2d2b010966256813c8467004c04881f11cce397c06582410b661ccc2db8555214a1a34429885509c6219c41a87b91fc615fc119819b00664f14a398d791c06371402580592899090623c8c968467317c9ff8c7083e34cdc0484195ac1e4804013914282d3032c72f40c19cda15542db89c31b8902ae794860e8123004c73b809102d2030472f819501560b1ca388cfc81571afc05541958d7e0b2c055c4a50b8a141424089250a8e16c484082e1126a03ac7a485cf21ca02ac0f9867c82d3556c06041558df611ca060c0c11ccd024604880131cee055468984b501961afc0b481f1036a06520f8d54b059642fc3df80390b8a032c6bc8c9708f242520b4c169032b35e410b8e0282d306d41658bd31e5237140d48169008a180a0b4c44b05c251cc2ff89be82ab004c73340c19a26030c73640918196004c73b80910182112c307409180260244aa581550a8634420aac4b50596033c0618c948183024422584b101961afc0608155274e35dca2a8cca82ab026c22380c102aa185c4568e6c82ab39c468b80c38e660e7a060c62b098242dc4cb85650ace01ac2e38173090a3b8482d89f7296a147c7d38705201614043cf40918196111c7328d0f1aea155439981af00720b2c25e80a70f7a1f0c3e38ecd1d923bbc27082591f36160473585b51b82138c0488dff2c46072c0bf800d07924074060409182d606bc5e18bc7036252149238c930aa211dc9d14013802605540488e8a815717042ca40918026055474780130122055405580c3038212b47f682c1194204f42f88e8d298a5002061c195096a02440aa801311fe030c6538d23005a260c35040c3802605540618d1c81f323b48c740c381560904009815503e2065404885c511fe12d40ee80c30336244c05284770f8a204c44d80f9116a1eac7a481df05c6181c478831f1176450207cc47716c607dc0f084c31e923bd43038273084a0b8c18488bb17d6115a061c1dd0132171447f84b501f24d841b48913120627043de847705c205a44cf80c303da03144f089c9063626c411994e526bd05a64fa88d70b424d6c74640f996c603e42d5804f00e21eaca0a91cd122903e60ee8b630b8a0c6410a804f00e2505401480f902d2076c0f680c523224e84382921120a105a6027941500e23bd448a844102d2081a18cc2e1274214247fb921125be0d5a120c1f1032a12d404881550156004c0da88310ac607545ac8241194e348c6ea8f35005a06a44ff8e4d0b4e267a120d50d0046158c0da8b5903aa23fc2e283d5079e41643b184f7054a3bd211ad459211507c604880eb02aa004c0ca80ab11fe16ac11a81f11a46384410b8d8683e307c461b8ccd19de0eacada41f191a20eac1b493610f8a1ef448188131d9a1fdc12081f10c2e44247ef8d588483171431584c1027a16444bd87db1d7a40e44a682e30fdd08d607581b5120616ac85086471a39052e409889b1d9a052a0eec30d2a1e20b2048c0ab210e02420acc2c3256503d6a3a83a68123004c0aa8195048202aca7f88ff012203d425a84cd10a23b3442987ed0f7e22cc0ac8ccd19de485c2ae81cb05c60bb4a6b8d2082b302949b0811b0b8a056207ac0910b6a03d402283b7090a01ac10a88b30236539482d846f093e48d207ac091042a16d4022806b116605cc24290c3076e046c14a828d26c2539420b854908de3f2c36e84f9092e127407a905b0b1e184c7a880ff03ee1e6c35d83970ec503d62da80f50b4627742cc411b808a08d41db40f580d603d42428a8e81eb1304315912102ce03d408d8207179e285c1db411ba7120772048c8ff023624d42108a0b03de0244538411b8ac606d447f84b52196024418c84cd10a23b3442987bf008a3934959800100d657e46a3811b1dbe374a048c563036a4f7c5c080450b6a22cc242817321860edc2df902701220cfa18cc5d51a45046e3158045098222cc24293e70b7e430c1db811b067d09060559087048203742d542418156421c1204271a15616a429d4241832a055405580130582090467f8947063109062d582e1058212d403b824104e23b6453885c51c8109c616088e511c612d413880a513821f143de81e103ee07cc7c28a0b14ba26342d085a7081a10c498f87d714fe1f8430c8ebd1046295c1ef83cd0c82072c4854271a4fe4d82120c5ab05c20b040da84211382282c0f6824124821c52120c2c105c229740da89c124820fda10bd39d0f7a2aca0cac27102ab090496d81550482065410b80aa878329646fb4217896a085c75884ad19762eec09e8eae842f32ec69a82bf019d065612092db015609045fd81951d6217140228173090a0edc813823b042e421c69a8e250aba1bfc11a8de6842f072c712419582aa090400980ab17f63ac4843806b0b8a12d460c81051a6a00fc15d92230d421f143de847710263b340b983c11d5e416c4fb82e10632147c9ce844d1f4e38945338217036a16340ca43c185da42ac90b81c70c6a3892120c0ab04824c141e583c10196004c14d85ff28e628fca628c52879702ac12084ad03823fb40aa83c1096a0f2ca3983fd197d0f2e00980ab02aa09041e083ca8ab329646fc43cb895a17fca39829b147e0b0409e93f30c950f060559087048309040aa80cb0782334c25a82c3019e314a1e0c24102aa032c05580130796) (q (ReplayFast.packedGroup 6 0x91601b8e6e82b3056487984e30f8a4f1c7c285db226d02a620980ab012e427c3b2872b05c202a204bd337012d04c63b2899b0ba1025e04b8e73012e09dc09880ab0eca0cfc1228d72867f343403b84b91476133442988510f7e3b3416580a32566029400081af236a56fa13bc0971a2604c4aef8039015616ec120c2cb0f75025e04b8e8b012e34d404b813101564b6c15f83a2828b0bb41f040a98e9229f204bc131048223fc0558433015201141db8279064612d44098859012d02a6055872b0866090447f876505c2051453e80a90e9109061608240828b0b842d58a7d14ba50cc13b81f7028909061208b17073601141f68cd3076e09e40558765067e10cc19180a90cad0fb685f87c5102602ac1cd80452b620eda1e5c4331585090605587650e922c5c09882411a5a364c1d1c0392b4d09062de872915ba10cc1e5897a82b306ac39490f31faa1f0c24993e88263399c74d813101c602ac84387650e9249c2098c13102b24e7c6c64159826205649d88cce82b302ac39582c1086604c43b28241067e02a46c580cb01ba22d46e590c11c1102a624281730b86409c5c081b502b202a219fc5c3090a0e8a120c48502e602ac3b2874914fa0b8445987f9210a36240d783ec82b3037496841319d3604c469340a98b8612140b980ab0eca06d40548a5f20da0252054c563036a4f7c24280ab0eca0cfc0eb81ed14ba02a429c82e0826302ac3958433080202e43b2840b0b86376401a81590e561d940d481310481100679480ab090a1d9439584010b860e8e78888a10745102e3a489df07da25ea200c0ab08661d943a489cb07da1742120c1a912f6240c0da874882b3102c20084330172056488c824d2c261f143de824105c620a47dd83c90d95100666f82171b5104c60da876513ea04c44fe87770ed227844ff81ed1e6a4772098c1b50eca10cc16089e1138207b420d91dd234e04c21fbc9fd03f22b721f6c9ad13f90f2e1008ac2875735843ef8d5081270bb49118efb0f7a09e4766809300ae3b7a1d3c2bf2a3d0d660d2916f000a591a1abc4b924790c6623793eb161d0a0621882810639061613780288157024405580e31619060e3a094a2815702440b980ab213e011c25384872472467c8aa902d09c6060c73b81851a5634cc1ac928e830b019c74f94c904f23acc0c28dbd2a4e394a0c1c06703050c3e176953a8307121c0b985c7204e011c81695c50be617b4b129239299201aca3f847327ce147c293849f234a1b1c39b879f0f2a0ca47d3918b0305061625b8ed928ce0612055c0ab061e34e424281730b86409c0488e770c623a7c1168319098603743d588b526be56a47758095060a0764536914714d20eec2c343198c6208b4033808d1d6612dc7b681731bd6367c08282ed0576488ca33921d0f7a09e47148ecd012a49cc19f430f815634e40558e77090a05cc0488e9f061e03743d587f9012a0b8c13c93e4861f18c4116808d1d1e00e47558d9f020a16dc7fe40ab812202ac68984850b8e019c18784ab0e823db4a51831900ce0c6e69b8cd319ea0d5c671430f8636019c68e830f1a5a0e5e67184ed15764a3a187c485295e3ca4060cd371a5a334c82e8cf481570244318831b045a12140b985c7204e019c18780ab09561d047b6864f29460c642ed836909c613e428392030cc20adc3528dbf1ae648746fe40ab9cbe0c6c0608485295e02aa187c091063618c4116848502e6171c813806700ee0c3c25587411eda193ca5183190bb60da427184f90a0e480c33082b70d4a4d8405287bd1d92373caaa91fd1c150da63a084ab090a409c2c98551093a157c38293e70b9e1002187c09106361214033830f01220fb40338369072e058c01c839f896e2aec05094a50f8a1ef42db881311363b346058d931dbe42ac15f82ed00c2017c0e785a7282619c433783830b9a221430443979d5255cc6f443699e5209961328039096e10fc05094a50f7a16dc7668e1d2442364a132c03915fa028413287bc8637399c18d8d2686af03bc0cf9460861f52bc187431b9cf6171c242806703e212ac3a08f6d2946404418cc48501ba1eac7a48efd0d4d09066c7939d1c3107c603381f113be0904187c48500d6130c06e87ab116a3d249af81d528d20c1435c941f038a4732120c0671d3a3a4c0b18077048109660228103076d090615f8039014e1f0c77787bd1d9a111c04c8bf71bb2362c2ad85550d0e46dc2be84ed1dbe42ac30d847f0b0200342d2883f0e6213543d841f1857e00e424294af1e52272c05187bd0fe638520cacd75039637fa0bccc991cd216dc25a8bd517b209a473082230f5e11e498180331c66381442992d7009620d40a6919b276e05e46e3415f88760652048c013012239ca07cc98f02be4a3a048c091002639dc07c81f0846742944298f6310ce16dc2aa857f0d1a066c2718f8322c60adc78b415f856e534a07cc04d01f249bc73640f9809a120490f84a91d6e142c0af8e670b6e15542e386bf046635e45e9809b0a6a03e473a42339cce08cc0268481243e12a475b850b02be138c120825884e71b0480d42598e66358c4328ecd0db50906240921f0a163adc254926d036615ac1bb8733020a3714302830f13a908ce1158c96816f070405b41f183e2004c73b80910466397c733824104b209cc9828e6c84e700cc25a94730f49) (ReplayFast.packedGroup 6 0x17143a0856108821d8c81e411586ce06a40884103812e010c8438103031e04540d286970b8a1d0425594a31a3a360484383b9202604145f1824c822b010c081811502be025c0d287410b8a421c25594a307720c6a121c1b507aa4cd48f241158086090c0c78103012e06940828485077205cc25585c50e82528c0b1803907260aec91187c10f7e1f74429824d1aba36744ec8d4d01de3f2487590d10b4e0d9c08a84e3089a55742a8836909221e14552424da4461ef47648ecd0f8a226c4008813057612e43dd824b05da519c76f90ab0642504c13d800f00be071c215840d1e9a066c45e85a7174236b43388821240a221c9df424b9bd247f471342438206057a0f8c8010fba3dca0c7c043012e040c34b81a52c2a1d049d085c50956528c808410380ce010c04b81a501f7421c17080c18b8a01ac26084030c560e4ca1b84851dc2147c4fb93e71f4e19d433b82af00420edc14c83c308d21ce43cc4043a66e010a049d10f037a07c2021c04301ba025c3d5809300ce03f2049c6970cee12147a4404381823a0c04b80fb0182010c66680931a420694176809b16522cb40b985c7090a16dc9e585551fe621644288cef10263b347948edf21563374008806100be073c192855b0c3606b4947959909c613bc273855110de1e4c26887d507b6504a049c0fb0182010c666809700ce347c0d284b9165e0e4c0b985c7286e121428c851f13ee3e9c2db93cb10a22114a4a81c7040e066c7609598808703ec060818f0086361425b80931696351a049c2bf0485010e07d80c1031e093402182590972099427a4043849a063c06080fb02ce010c794824b02063a3417680931fe637ba126c15f031f03ec06080671d16063c1268d4704b7523c998424d8586090e7948d5927963dac883418f812e030403380fb0962090c12684c1090a50dc9f3867711663f947dd818f29c9093625c8e8b202616dc7264243812e03ec03384b1049a059c0358043090a430c1db83b5035e14ba060c2951a5a03ec14a80c1012e090c34b816300720e7c7544243812e069414a80fb00ce12c46c9839304b6011403584c108060e4ca1b83b7090a147c14693e728ea3e9c33a86771d4e122c121425b897200e412d90bf0f761a843e085b5181a04147538477106e01ac260905b25224f9c0b98ee109c6405c7f282430e0a52d214ac29501820e5c07d433f8586052c05142779b3a09dc6a6429581f6030425a8039119a09f62db94a484ef12dc5a54265897216dc76c415f8d2e025a060c15f00ce03ec79482650181098e67592c11991057e0af90c484c358049e542439c3a085c6c9415f812e1a5c25883930486057a126c393048718ac021806b098242dc20183b7286e22cc14a851f2bf6444c390903882bf025c34b862b034a12c479490b7098201ac0b380430b8e0edc2429437076a13644fb93e70a4e15a490d87131d9d03ee73d80fb02be038c8d7415f81f6038c020929d02be39ea0f8c9112012443c18581f0847f01ac76a41f1836607c482b415f81f6038c04b81a502e6171c0af8911221e06f40d9930903e31ab435d85fb0749057e07d8e9302e601040718097034a057c2aa8dd9035a3a6ca39873323cd057e2e381bd209a47340af820c834b1a74033869a82971f140a587bc8317541c04b4145889a545a07dc0fb1cf503f606e8173012e121413087ab26be3d248628095120a4c9428e869b0e121abc2e3895081f7349c07d8067012e07c434d40fb812e1a5c90684b101fa051473e8e791a3235fc47f81af01f643f20a2c09707263b8403584c1090a11c434e905b0dfa19d4992851f13ee3e9c07e8045076e51d433984b11a4e00e415f81451b1a09f42458e16828b130403585411b12085c4598fe51f6e063c70940fd9a4e39ec15f90bf0f8a3e147498e9b015751cca8b4097828a025c055909f01f905b6219824c82b70afca8e4145812e03c405540a9857e00d40d48ef681270aec90484770125025e04b80a91ce5025e04b909f0156056c04b80a90456062c24192390b7605b46978cd5096a1334429885110ce21140a2822b24723354241806b20b61464a4a81cb19ee3ca4b288ce482db16ec91c81a51b2a12d49e5855527a6214c6a788672b9a05b20d2c047076e09e42dd84b9099a216440982bf296d062e2dd9239071e062c6978d071ffe33920a2c1451a75062e6cd84b9223e0f4a0adce9b0153025c84f8097008e430c0558097031602a40ad872b0eca011c1db806b0e920fdc56e8201034a08fc1218a48831702ac395818a834b121c023845f20fa148c1d8418b8156025c3b28749034a062c1e541a5815202ac04b87650e922b8c16087650e9201dc22581731326121c56481a515c2011c1fa8a7c834b11f41314159914a223c2498ff5098d02a604b822b012e427c04b8483247202ac0ac80a9008e05cc861815b034a344425a8729099a1554429885110ce21146b184e31efa4274235854d092e154428c93e7040216b42e792611be9069613b8e2f1aca1ca425c959927a60694ae04277859200dc97a87bb0f7e52346bb4245839645249a18f1882b3399c054c0a90156025c91c8487213e05641228cc91a0612e4160897e848b056404b909f090e02a405582bd096a25fc6964159812e427c2439239015202ac122838f02b236d401a8e6e82b30b0c0ac914b12fd))) (q (ReplayFast.packedGroup 6 0xd260338e72866b548452c432782be20e4169806700b2130402684a90d7e120413d8eb7243e308c37391252032406c13a860d0aa6146425c85b727960c9c4284265818635e4061815f04ca0d2434b8335279602447c18853033606f44338a0f2ca236921a4c0c304ca057c41c83358d2e0adc0488e75111639ca132c3351c06069c57c94f301de099219ac53f02bd0c9e7668845017a16b417194d884cb11dc9258dc482bf099468940f580a63c942fb82d5042a2bcc12940c381ea057c866911701850c6e87485f928d5030e18d8327187a030c65d432780ce32f218dd117063630f4a2a8cbb0ad61a2c25b8326865317cca8043278b6e4a3c9e994a509c600dc8c98c5c86370c6ca67945518621ccc0d395988637533c25b856b2252315461f8c7b043e09669ce81cb0f7a21941ac80a11e3200041f490f484a3308c128413380a20c9c87083350265057e07a815f219a096217dcf55047d037638f80dc85f3129c34f42998a3208fa128c4a70be60942146c6630cbe1a448a9425984b20134254926b04c7066c240852f243d0966146825904c50a5610d82ae84c7334c02c8617096e15ac399829504c62aecacc4263890201440b5926d0a1a126c22f90ed0bb618e44448ecd1122098a14ad4c71f0a14ca146c6bf04ca0a3469a427385a2189402985f71e4a09cc83a428d8c4a0b44253926d090215ac59e8abb0aaa53a469c869110f219842f985ed0e6e1b1c8b9916104f712048964273865a42f2132c1af291e435212dc2d912910966016929884a3480cafa411b805a12dc08d415fa19a057a066c2f91b560094066423f896a16dca4a418f8c0a458a0afc0f5222e063c0af8d37018608fa126c5b70aaa1bd2122c207029a01f41d489e0847f34dc11f8eaf090241ba11fc22b058a0412115d48f1fa1057e115931302be00b435f823f0d1e110c2e3848114d61c940d78a06847f019c082823b84a23ac20afd31302be08ae03391171a6a1afc115868f0886171c10984c1090227dc5358ef31fd61834118c7570eaa1df48b98a90845716dc25c856b1a721ca4acc84cd033621447668a5919ea3eb455d41c9834209120c7c0f5222e334c01684b50b6e096c6a6805102d6143487681c91ab9061e3478d3882bf5694082413b898212a42408eb7243e308c11b86e704e6449207acca1027603d406d818f01ce061c25b815f1d1612bc8b6415f81ce0b64a1c8b671e0215d46c18e0d1ba2126c0cd805902bd063e0c380e704aa066c8a682cf015e01240c781a72b12369a0c7cdef034236c20c3c1b324563a2c30b81b301ce12dc16792f9015e125c24c849b003e0074010804903260abc0e382e3031e061c02c80bb25fe1f4423b889b0f0e11c20c7c8c9119622b209dc13b1d19062e2579607245504ee09d818b01ea019c073856b031e1ccc16382cf20fe559c17d89391d7a1a043a4418f825203d20c5ce8d02cf4c4c082415f8aae03bc88d413b80ce3a2a094c1b3226903f60d08aec81eb347465080f50252433407e810520a61ef43df8ecd10a6213c09d414385a208c209dc6671b02180457486910886171c16882e3239e0d2410c8f1f053a0f0c8c841298252030c74540f59a3a328407a90cd01fa06bc86a81038f7a3b346c08ae9042a474207ec02d25323a2a07ad3131d19038e3de87bf108a214c25a85b7214a11dc26440dd8e42128a060c7330bca4a4404b883b092647aa04bd3472521011602292390085024e2db91f8808b010c84f80430906011c04b81a5008a1a5c253919f264e405432685ed0c86192489486eb0b8e0edc75a8092808b025c0d2804300ce03041c9848313ee01ac260840320b6147c7d38047076e171c0b98fb50cee19d411580dd008a51d206ec2990e1215443cc850b242a3eea060c167299213047da86770a1a14ac1c740939f96149c049844106522e62049c13b0f3101167dd88b3079e5392021c04301ba22d40ec80970726069426187ab16c60114033817301fa12142e3905f1dd64d7c7a48709239a161480b40458316010e0218093008a4cdc6864093812646cc02280431a25024e02280430126421c68940938086025c34b80450182344c07180928183010c04b8697008a344c02080e30182041473983ff1cd9030623b823e808b010c07a8e5b1ae6025c0d280c100ce040c022815f013e39745cb8d73097216dc9e5928f27a64ce42718dbf290a395a081c09f1c564bb401b90530f761ef42da85b7273a39746fe84ab030503060218e5b012e06941c98e610d2e0304081804517820edc11d82171bf9040e0618e5c81833984165809f1c560b8482993af0f8a3e1432080c10e66397207dc56d0d4212dc6be40f58206010c01c8143012e06942e280fb008a03d40af40fb8086063c04b81a51af2041482987bd273a380c2b181b505ca03ec34b418f8206010c01c81439af239b425c811b835e09f2081ce670087010ca7f810281eb121426088b300d60e4c82d93e7028619dc81c80f5079e046a07ac06b0982100c02280f48087040c021818f012e01140afc2150726069434b85c502bd063e0818043012e06942e288b30b96046e459811b29ca50da0afc4ab0c4a0b5479287410a4248d49cd83130bea17bc801839d071241e445191fa8207010c04b8393020603740328f932b522d8c3d584c3060a069434b8eeb2302) (q (ReplayFast.packedGroup 6 0x2340618e5e8207094418c40c3811a040c0618165033f1294038862b061a494482c8087034a40aa0b2c0c328e205920c3c2d50a410596061810316c6129435f892504ca12043d58ef51e9207bc0f085cf043e4984710410382063c6c0614103811a030c0818d7928e2019c689816508ee3e2c6e28ec72892380a0b2c02d09724b343504103811a35e4061808d02061afc10f8e728207092c12040c3811a030c736408d811a328404680c3020601349378cb28207023406186bf1966061c0818067196612940cf8c2d18aa1204936926f289242046228021188e24bc2ae90f702c9067e26080671966067c240926f0a0a24942e1944913ee4204611801d20b611c428f860d21ca405c930817525a64d442cb82ff086e07cc767834f0cea08e4660821718fd067e2608067094a1204936926f0a0a24942e19449210230bc00e802b186230cc82d847101de439480b8367033e05343ec418781860234659818718a6038419c41878d7e02340618cb3030e06e485a81d10902512410f908118f2586c64541d1843e31a20dcc21f187d061e04680c3196642d461e818718d6512463e81a9274a45f20c3d449124a176c4c582cb03a104ce800887c823706fc0f582d10265045e02684a90982120413d8eb718460c6a046c08d0186424488b8e82817701240738b84805f00c40178db4811b433405d808d0186045c0338e8b1b023a0c08d85c300b212e40168fd10f7a1f045f18be71d9a1ee45749099038e569c52c81cd0c02382c3478443036a3f746e781a90489045e05d808d01861afc08b411b8592059a08bc1172892170c03384c10902249485a926f13ee420461185d7003a11c482d860d21ca147c930867d09fe44540ba92d326a207d425085530336077c0f982ff252e3b3c86a83470cea1ef415b823908520f24b1a8d52822f364c0338ea70596120401680672b4e3aac2608c2313ee1a3c22185c714d63bcc7f5900d0e8a0e543aa92d32a5102ee061808d01763472081c4a506063bd49378021060649447eb938923ad02ee35f84c11a5a019c9378481124a170c00e805313ee308c23885d70c1a4394930867d222a07d4969935103e6424c33a8117030d023606186bf0236023468e8e8301c20bf481288b5087a071c7918e0b2aea373a046c11b1d1a1afc061811b1d06347405d8d810372170c08282db020643540cd9321011a0a2c23b8f6d0c8d0a2e02c84b7005a4bcc14593ef10a205341a28ecd248a08120dcc21d17d20b440dc8dcf1d8e382c2b181b50e860b14a0340bb865636047458be90c2e02ec0828215059a00b497882cb1fa23ec43de87250e563b340ae8ae905c6432458c849b0c5a4f7205dc61700b2170c25b802d12960b243de87c70f763ec47668a0d0e4a296405d8e0b038e16942d085a7036a47743fa84e10b2e462c29488ea865712dc016833d0d420cac1658d8286574bcc42987bf21aa2144766802d096e01649f1827915d202ec17181c7096e1a8415b832b219218b41a4801f009e420c9b04349a17a5244801433da6de3a2a195d3951c790ca617188ee8373170c2848f6d037e4e84788816b25be42b4aae88a10372152c2a291bd08ce538208dd0cd02350c9e25b94a484cb120419542258d2210e208dc0c30d7e046c112826509022494840824b1b3a176c497888084970c9c85a944905963f443de8ec904950c9e49285db0c2e0b2c95d428d894a144c869935d0b35099611284b50482335c30b84812102332485a8cc5124a176ca248cc7058e48ec444888d06f21ffc00c9204848342d4a24824119ce52fc67c4241924a1204a2485db210227cc67a923b1eca296211fcaf9002e4a9a112cd931a5a12d475482250c2e01640168099180e302c10b82cb1c3a3f447d892bb299e1f143de872f0e4e2aec44d8ecd247a2ba42d385a105de19ac9ad85c9277a11248814225805a090210fc50524de120449285c322c206320aac6fd02a9080e24084a708b2198ca4d8c2323e906362f685f30a0a129c2a392f724e904ce31284a70a2604ca08dc11b0406063410f90b51c4a379c7638d9a843f00b46ca821f1c3e01640e58356831b12d4253827305a2189413285b5044a063411f87bf10a6132c23b850524de24942a380210be617b483c85890b2508fe11f90d4844b08943de8e1d273a364a112c22521a909961688273005a12d4a5284cd10a621443df8ecd044a06344ec80591eee0b8c8e7802124dd08fe0d481a320a6368a112c1a320a637ca101cd35094e0b443128d2d0a0a49bc2e180210b12160c2c9418d8c4a129c28981bf026704cc013915d0b123cda08dc18d2bd6046ca2482d104e6129c15382030b763aac348832910f106360c694cf289208920c6c2730236512425a8d2d005a1334a52885303521efc0c6411b894e03dc0d881eb23ca04cc281811b181a49d2112c4b51a5e00b411294a4840704141628d2c831b33848298db482371894168828c8187030c64b811b0186397a090c1b102d644048398205040612742e38f43285e04bc00e85230319046e0618121023612049af8327054607540e3851900ce0994438823e864f3aec08d42658d561efc43390d519da34542db8fe282370a8c08d415fa67a1b042b493230e4223ba08dcd13023639d2090c0c304ca35e40af83270692019c2b586bf0276048412a81ad0679) (ReplayFast.packedGroup 6 0xe4193416585a2110c34885c704260d3417a82f725a60594857820a81e7023435f801b019e05e461e8cb300ce1af40c584b501e631f412c8c5681e71af40c5826705a2171c12f80f30389099e25a855529d2316412c8c7e81e7110c3488fa301e5097e221869125924b2c109834d0dbe0822079c16b0886171c348835104160d341338f7501e60a720c5c44b019b45e416883551b560334012921107ae539c76b4179803630f4046801b019e062c0bc8cb300ce006c0d78cbd011a033c00d825f2ae6319a12fd3290f7e214c427803900ce112c0d880f702d6057450384430b8e1a443fa91e50e4a13c20c5c01b18f2006c61e801b0316023406780e1096a4ca43de825f04b2314a12fc8bd18a106e699487c31dde2ed49cb85808317069c3f8417981c2059e0318c3c81f7138c39282c70bca10ba067cc970037023400d81b9096a059c73b80cb02f211e406781c101f60ff426585e510a23b3413480590316097a134c4ad1af503ee0e084ad006611e422582690b762bbc9638853039620d4702949f08a1033e046801b037212d40b3817908f203ec333828b07fa132c2f288511d9a033c02c825f88461bbc84c92ff04be0eb42088288819f12d40658ccb0596033a145c44b096a39dc23c8d1504d22f645ea85bb15de1edc17540fb819600cc23c828b01f60b2c22584b508f2132c4288ecd056e21541fe85db04d2296492f842322ca38140e38279164238ca122c6970121059e3b2801b011a06e40658179006611e435f85c502ce070425a80912536132c1fe84e310a2176c970931725be165c766873f048a41e434b833b0c1a5384a398e32848b2d3452c8b9082cf05e42e28765003602340dc80cb006611e4225954b096a024494d84cb09c6214c3df82a50f1e0a440b38ccb048a033a152c5970523066c9948d128517032c68b8d150316332a122cccb059609a2111cf8f0042162414892e283730a9404684b502f206e41fe85db08f200cc94d84e30e82247c27941b9803605e4046824500ce112c14582ef096a12ac2e28741294606e466d8ccb044633b20dcc2cd033606e2177c067089655bc14542db83520c9a166c03308f217143a092b90b2d091600d8067096a02341668d17048a0b6c6e4428b851639da16dc1a90371091600d8067059a345c25a8179011a00cc23c8831048a381c73b85bb03465292166c01b02f2023423c82cd096a00cc23c92b9096a55740cd81b91a250b3673b835b25e509162e287412572407a112c4af05ae1894a994223806611e452c80ef03961f2c57c8f3126d505e60bc801b1cd905e6122801b011a00cc23c82db019612d40bc84cb25360ff4429885509da179441a87b904460b343058dae844711e4aee8059044a088a0bcc08d089605e2111c7af096a2e345c782230c1637b216dc2450036023423c80b32a8a0b343d782db036648bc9d48b6b16d2088c6d742db896a3052166d3a91a8902ce06c84c3016622d2152c01b1cee0234225806705171a6c0784265835e4ca2122c01b048a344a12ec04f1e4a1c441b58914848b006c04682451cd909460ea85c702d6584407b8207054a01cc5d78fa6848b11e40d793290f7e521a0dcd3290f7e214c23c84ca82cf08240dc820c803743340b382cf0036059c25681c125f1059e046847900c6334c00d808d02ce12ac02c84b5006611e42e184cb253621442718ecd25c609420b3c08d048a34dc23c8b3b166e202c0b34251a36a33d2122c18b1a69077e0338d368317185c25b847925e6216444d91df10a23b34796805908461bbc42d92ff213204dc1d682f105de33ca00dc01b01b6077c122818b00ce199c046844b0b164ecc48541df848a062c00d808d03be4434033803308f2112c5bd906308a1077e04681df031509160c5808d1b26019c75381df848a059a0c5c1df003602340c58d9d221a12dc019847920d635320c5c1df0036062c04642258092513a0c5c22508f2062ca1c8b6716f6466c6f3418b820a0894073844b03160f72112c479044a09140828b6716f6092e8cd8de8848b11e45bd8eec844b12e404d803308f2111c30b92f3244e4a6c1fe885b10a621642b78f6311364fdc8ef880483bf364c00d808d0896039c12281eb03be0892122cea7048350e40c542398c16393a112c60b020907ae25c84b71b2d077e23c8f2d1dda2dec6cb401b811a11e400d81d1a19a018a00dc01b00ce02346968d35006611e49e2931328e5006e866801a82cb0e241c585c70e120892079c04f02d6082c10a88628037023423c80631a6e023423c8063011a05946968cd300b2026c25b803308f2111c26587a52536108c377885310a213ac27684e5075a20d4766825d2132006c09b943f0fc21ebc07941b9838e05349b54165a19a02340b88d37011a05c436b816508f2111c97988550f7206e48d5847900664a6c27687a50bb608541668b8919ea338c02795f88373185c23c92f310b2226c8ef88511d9a214c7b180330f4a17742f0929b088e2ccc668809b00b2108c377880521323ddc91383ad0c7a104409b82ef0e1a134a0b2c08d02ca05c423c8d37088e3cb468191ab204a33aa0b2c08d02e21b5c69b803308f2111c796861725e6340c6648b1f16461e9494d8853013620147b187fb0ade18f2061c5110982129431582151fca15842af907921d243ba046c08d192e))))) (q (q (q (ReplayFast.packedGroup 6 0x32c22580cd1d0a07040068fb91abd00362568b6116be138c0198447013a16bc2ae855b0c3655fc14193330106003402e805b01b6353c274810b02a21aa40be93c10301036e96782b7026903365b08b5f0da6138c3f6844709ca13b46a7816b009206f49dd812d1abe03b495a86150c36187443787e302ae069c6b793f122e102d602f8097019a30f425b803901b602d49d68e4d0f8a1ef444d8ecd1172169c85540db80be035e18a80cb18a503365dd83150196033466940b59976017e033816d01ae017c0e0922f012e12dc06d862505ae48b401082b313d6107417191d705ca04145cd8cbe80bf036c02f8cb280eb0bec852405f81ae025c0bc954500be11dc18a80670c4a0b5c03a80b5036648b47c78021056627ac1e7941d08e211cc24e85190326071c17d93ca816b551406d80b480bf12dc06d84470996214c42c8851106a204c766919b15e2311457a92c10aaa026c1768fcd064a42ac62d855b0002018402f861b039e06cc94d922f09d6139462e86a905720a0441041798166035a03ac2d700e905b606d8cbc81af019c06d8cbd01b630f40bc809701ae11dc0c585c31eda12ac06d8c5318ce0afc176921d02da31e40c18cbe815310cc054418b812e035c23b8f4926be112c0bc80710986019c77580f3030f158c0c3805580aa0c620c3c5c31e2214240b59423202d01d6312802500ea0acc919944482f305e406d8c3c82f7071c0904179812e036c15f90bf0f7e214c9e58cb281af00e406b4167895e46ea0abc28305724ccc191808300b610c40ab40db896a036c0b3803308f2132c94d885309c620d40e084ab0c4a0b5c9168a0304461ada079cf5d1e4a3bac20e91d681b7036c0ef80f3003605e40b340f381e6006c06d819c81e7006c0b380f302f30c5425b83fd0bb6189416b8520826b0a0c9998135010503ce00d84b707fa176c0b3831501e60436312818681e7006c25b83fd0bb6059c18a810d056e03ca086c071098611e400d92f310aa1ee442c881310a61ff43f68033096e4a6c271816701b604341ad8d0b0b8a1d042cb94c502f24632086c10d0035059e0bd816703a2062c033801b05720adc06d847903d61224128922f0366092c1d5425188f235c46dd8b1d233507ae15b831508f2019c66b82b9163a34248cd8363042a189467392351499074615b80db00360c54019847900ce12dc5dd83fd2536176c0e884ed19a20ae40f58d6a83a30adc18a806703a2122415c8d4303d708547d986252469074615b8315198a0ae43128cc9105e013c05891d882f705ec05981d101b634b20e8c0b308f200cc25b929b09da036c67184b707fa176c0388b630c6208b412e8479003600cc25b929b09da4bcc42a87b902ce036c18a94c505360204041805b0b6e0d6c36682b91a16146c2e38a23284628e20b3c16701b6006c03381d104a2365c0f58d3100ce108c14182598c163942128c25108f2019caa2825904972c741254259a7523542128c0db03bd07460b3801b1776364c23c801b006612dc94d84ed1776059c06d819d2a8a35320cecbbb19a5062e0338ea882cf059c0bdc0db0166077a0bcc2e3294d059e23c80330036036c25b929b25e6214c3f687fd10b2204c42a87b9021a0ff42ed84c30c6208b4059816705520b8c190843316fa02cc0388b63036209741288d0a82cf11e425b83fd0bb600cc94d807116c618c4116816704ba2df20b3c47925e6214c25b83fd00664a6c3698447163e340c5918ceb09ca207a086c4e300e2130c141933301060c8ca53800f001a05341718227231a1eac77a91c906ca04341f783d901b2071c097817b19b103ce312852081c30b547ae8f2523b21c445d7841d14d1036e00d82bf2395033e23c84b926fa108c4288317265d0336019847901ad02d66598c5318f205e46334097812e033c848808d0036033c04b80b5187a097c0668b8b036a158c225806705ca30f46298cbd02ba16ec06d90a118ce00e416d40db87720cc41a58104819b2e2c0b340b5812e033c84880b48177068c63c40b5819e006c046818b003630f4046801b019e025c05a844b0176225497880cd18f6435c62a40cd968231e4629963302b902ee00d80cf017631ec64581a3219e43343de88bd18a902ee0468097019e006c22580bb24fe04141628c6718f2487462940bb81c2033205ac1d11879025e12c80f3019e006c04680db2b3606cc04b8cb5190e0b1c2f280e7059e44d405780b5196e007401084970936378c91d82af08ee22241718471108e067204bc75d0366566c13382cf226a02ec2db8555012e31ac64685e51079025e2aa8733088e09a40d684ed2772025c04d8c4884d3185c2aa8c5d188a531c192888884cf0b3c2aa85b70366039c05d80af016a31a400f801d092e12640d68a050afa064c23b8865038e11bc422829881b732cc145873301ce0b3c05d826905120b3c05d826901b6099ca7985b318b50a2e63d85b701b60b3c62a80bb024a31a2144c28918ce31e427682cf0aae025c2c088651d92436c1e4956712223232144cc790c2e111c2ab94d51112219495b863884d3069c0d68c5a84cf58846234259811a006c06780f304b1097e0b88cba84b332ec0c5c171187905e62db812481e7033c07980e7011a0596225824081e7006c61e801b1966023400d80cf02f21afc0798067035e32f403381651726) (ReplayFast.packedGroup 6 0x24e04985b72b320f6c2bc40878006023403380871b0208bc746400d850600346a38d8706ce0ae421987510b760c8c40788110ffa2124003929f0ef5025e25a8d671c7e39042dd824e810f359c71c8e3f0b6e0bca02ac0b30027015469a80ab00aa000c046822d062a025c0758013098218ac06793191832030c05a80870349033e04b802d00aa000c0468ea71b3616dc23240b5862a5314296409781560154001808d062a130c0388013061a416415492fd279a076c0ec80b5012e40e409f81dd1d7a0f5c9088611034a40f440440b58006023418a819e812f3a9c08280e32445004e001808d00aa0c5434b84b5002616ec266809710a502ae02a80031d150156001808d062a019c02a80b9015603d405a8067298a34dc0068104816b5314253805900ce00b40829223057647543e287bd0f8211dc4008ecd0fba44248948de906ce3dcc5ab80068157000c68e8003011a019c02c8e8d1dbe1f2c04bc7bf2bc501561168055012e334c3128b63098647bc5a48003011a0c540388625098647bc04e829b298a2d8c03384b5016a02ac15b8baf0996120489488551e924d7c51893eb0f72184c8c4851f0d36511404186af04063e9c82f814d06ee1e2c1e340b58c4a130c8f7806708ee3d249af93eb1a5a44a426d8abb02be4a3c15484e305f102ae001808d062a01c431284c323de027414d8b6300ce129c24091291e924d7c5188a1927d6136c28f869b0c9a057c22c82a90a161994294830520be0ddc7d383c6812f019c001808d062a025c07580f5298a0a6c055962f123102ae033912904ee364a04bc62516c6130c8f78b4900e2189426191ef013a12d404b409d9eba085402983f91469025e31284c323de019c001808d012e11dc9f58f4926be041426d8b7f07d6057a04bc003011a0afc455405580aa017e0018d1c80ab0154001805f1b02000c04684c30f560b8c5bf80f30209015600184b5005a017c001808d062a03ac2618eeb0ac601c403380f31a821a8423b8f6d00a9017e74184b5005a575c13e400d85725002001c44b0006003406780b5003651cc256809d012e12e408282c1112e4c0409e815c80371304256862b1fca08541698f570b05003606780b500be025c18a954b013a000c25c80b90036112c06685c3066230f458a8b112b3a085c737847718f205744fb8563036a4f7c8e68fa70a29000e00d8cb3019e025c006809d0b6e12e426688531ec6035c00182e30155000e225801b0006027404b800d08ee033c25c85b7099a21447668bc50982308c429886701ae3ddc99d810b00ae071c06d83ae8007033c04b809d0972132c4298f63001a035c00180aba01202aa001c0d7012e003404e80cf260204dc0d984b90996214c41a919b00360c2c1838b11162a041463392d3000504de067930101ae500c085c09d00363fcc63c400d819e027404d84470b6e22b49e5861510a6219c7b1800d028a4192006c0cf013a0c5406b80b9003600349808c8d00960b4c10a92352b96094a06bc01b1966027404b80cf0972006c2db84cd10a61efc7b48c3c819f017c00d8cba816b006c0068cbc8007429442988350b6e45d4271868d2966113c3198002813b017c00d80d7012d006e00d809d00be003406780b5097211e426588511d9a01647bb82e308460a0c0198b1d08a64edc27185c325c204dc8049473021504de25c847909962144766860b0ab1042e804862b1eae0f0205ac0cf0036027402f83152a961bbc25c8479099621447669099026e071c21180591eee0ba442a87b9029a0a1c13f828310b602d458e93b70066114c04d83150196111c08585dd0b86033410281b52b9e4d4c1088b3b0705042e05a8d34819f006c04e805f001a12e423c84cb10a23b3484c80591eee0b8c211828704fe0a0c377885b016a00cc58e84530216033c0a8900928e5054637784b908f2132c4288ecd213204dc02c8f7710b64edc01984530da60544a1f823882a31f843f2887510ee1a8c2f440cf897211e426588511d9a426402c8f770dde216c0678258821734b4067c13708f250fc3f0824d10e902d625c803308f2033c350409d80360274a8c80b502160704256945e821711e4019801b00be0c54065809d096a567466940cd8b8606fc791850902d6227c027812d040a23140138419228502d600d805f062a032c6c9805f08f200cc00d8315019602d46a684ed0b6e52ca05ac01b00be0c54065809d016a05ac024803308f2033425a95e0819b35742db87330582069c0ac40b580be006c04e80b5062a032c66940b5806611e4845959d05861efc95f8ba310a615cc267409d80be006c18a92da801b025c066810b001a02d42e184ad29461c9404e82c12461003604e81510216170c05a81c1095a025c176809b019a185c00684b7088e0b0497485091fda31745518c6e82a3025c16f80cc821702740068cb3012e002c066409d80be025c18a80cb001a033430b80b5096e054462884ad0382027462385c325c2138c786810a813b12b418a80cb013a157492a810a82a354949e5410b9fda312206dc1b3009203dc96c95f902d6471a066c05f1976003605a805f003611e401984b72536138c97988550f7221644098853062a032c42883fd17760034a8c80cd038212b47c385530ac6111c913809d1fda3552066cbbb1b2611e4abc400d8da6138c3fe87ed062a)) (q (ReplayFast.packedGroup 6 0x1eec574859d0b7618ac17181c703963aac7db8e1d079e4b4c180838b241d01860068003011a006c845801300ae301c6058d9302963aa202bc0290006023400683f3003500a60068003011a006c84587bf10a61f043dc87bd1d9a1f1440982c300160c5400980eb020a01849e58d928037004c005800d1a5a334c02c93cb10a23b348da8cf5299e2aec12a40138036004c0058003011a0c540068631090242044f982e10536531450c401b8026006c0068003011a0b0c01684b50d41006e009807100160034696848126be3d2425a85b7214a1464303885910a201d444d8845038e132417188bb20b234da009c477002642040388013003611dc7a4935f09860034001808d0c6253140828efb05c61eac77a93cd03ce141449290e5202d006e23b8f8b0016000c0468315001a18c46718925210247fc14d94c5020a27cc170952a802711dc9af8b63098601c40098053042a00a40a484dd00363d6418689f720b20aa48c681db03ce03fc28691748037006c0168003011a0c5400686310d2e39bc048401b88ee3d24303800b001a34b425a85b727962164428889b108a132417188bb061a34da009c4771e922d8c26180710016000c046800d062a18c414d94c5020a0af40098efb05c61eac77a92fd279a076c0f3801b07261a5c0d28bd10e120f1c7678fbb0dca485200dc00d0006023418a863107c9004e0068003011a041415e94c508ee002c69684b50b6e004a005c0970016006c04b84ad00ae002c001808d062a0a6ca62813d0b8606945068a36812f015c001800d1d061ccc04b8a3d2b31025e006800300ae3a0c399804902d6025c0d38e0b21da138c130409780ae000c74182550019015e026926f001613041c0805701ae000c046800d298a041401893e31b261ccc1194057801613041c08477243e3adc373800b0982308c25480d70006023400683150c6253140828237224a0af436185cf0c4e174c80d847108da154c02b80971b2612e45d9813b0a4614a417181b326aa1a0c34482070f12069204bc00d0006023415e8eb70bb61ccca7d847b012d035e0389509001700343188003011a0c5434b800b095a035c07180db250e0034001808d062a18c414d94c50bfe28fc48585172801036e06d80e39e36002a06bc0cf001a18c4001808d062a015634b80e31d19002e001805501ae036c7418003011a00340058d8081af015400686310006023418a8697012212d407c80d7000602346c985bb05e503e675480d78b7a021202ac00d0c62000c04683150d2e033c06b8003001a18c4046831500a9038e001808d062a003431883990121015602a809081b7000c74640d7801a18c4001808d062a033c34b829b298a17fc46f88dd147e103c74686171159033e2618071009a12a4240926d0eba0c6205bc283296d02ce90f84e31d6e176c00685b701f1025e15e82e6810b0034001808d07a21332030c283281210ac01884b900b2426411487ba8023464c837853d2ba6455c9688a34801f1c448cb91d8801b003c0068cba801f08b4006800f043e02ca007c067012e0034001808d062a02dc007922f2c0a06cc07a8003011a31346528c9f18c20c3c639400f816e019c04b800d0006023418a84b5001e00446288c872ab232dc17682b905ae4ac441c81cb18ed004602682632459003e04b8067001a02dc001808d189a2c0c57f8ca5193e320c04d82ed27963fcc429885910a231cc3fe88131d9a06cc99d8edf2a92073c0e6800f0002004403082b90502318434387d506ce06b4902861b109a179c04240b780ce025c0068003011a0c5405b80f5000602340338c4d186e329464f82ed074e4f2a061c003019e023205bc00d012e019c001808d062a02dc2db80c2819f315c620911f1919030e25a8c3d0006023476c8104816f314461d8c872ab2519c65b40b1899a43ac25c8c56812f025c006800319460a8c0584097816208b405b8067009a025a05bc00d0167000c65040b1845a003465d84c300e202c4059809d813a4cf2059c0b109862d8c99e8b490162130c99e862500ce01c45b18003011a0c5424091291e924d7c28f851d0536025c9f5802b02be0aa493b8a1f05c60be482f86af0cca14a41bb83c7085602cc15b8003011a0c8440788130f7e216405193cb187502ce10192e50f1e118a058c4c316c6000c0468315186e02c40598c9f021a411c77540b38006048c04640b1800602340338ca5096e30dc03884c3190600dc91182bb0f7e1a8442984771e924d7c9e58c9f030e3baa04bc48126be147489484a700e2130c081845c80ab012c06c8fd30261004e9e5885910a2204c422831f05c61322006c01300aa0134937800c81271a5c09e81a4801b004c02a804d09520034240926d08b6138c292408789860aaa02ac0031d1600360098003011a0c5403382d700aa1224006804b042a3c94058939b005f0e848fd400d805e000c04683152aa20b5c312852128ee12242578067010e06ec2b182e50d3603c404b800d1d21021e8ae8021016d00be001808d298a0b5c244862500ce021c7828f83009a20e40cd81f703f2024c0178477205a138c94780ab9c3a52fc6f0402fa88602ac017896b1ca102ae02c83351f9a37e2049c003011a0c5414d94c5012611dc6c9852f2059024e25a915906ee02ac0498d6a815712d48ac83770126352c1b382b90509) (q (ReplayFast.packedGroup 6 0x99e40d929084c70224884806884c318941689445243243fa12fc8250799096655d8a4684ab01644a580f929ee1ef208ac1c902e2055a01bc0370229094607680ef210603e2127c14702e2073a053c2cb014d06567f68068800300040ca424d8002584a125c0012be108e6000961c84670004487422d80024dfa115c001160908a60008ea08447000474e421f80022fd2108c00117ed080e0008b0a83eb00045fe41f3800234a20f8c00116dd07ae0008bfe83cf000460041df8002300a0eec001187107660008d2a83a300046ec41cf80023a6a0e4c001195906ee0008e46833f0004751419d8002376a0c9c0011cd1062e0008e5a830f00047354183800239920bcc001179105b60008d2482d3000474a415f80023a4a0acc0011d31055e0008c9c82a3000473e414b800239e20a4c0011d01051e0008e7a828b00046e5413f80022f7a09dc00116e104de0008ddc826300046eb41238002318a089c00119bd04460008dde821b00045b6410b80023702083c0011cfd040e0008cae81ff000474b40f980023852072c0011c11038e0008da881bf000470b40db8002386206bc0011be1033e0008e128187000470d40c1800231d205ac0011bfd02ce0008e668163000465540a580023a7a04cc00117e5025e0008bf8812b00046544093800232c2047c001192502360008b088117000471b4089800238b2042c0011c9501a60008c8480c300047214057800236ca02ac0011a01010e0008e4880830004693401d8002362a005c0df0089000e16891cf065a536a000c00b0002010c0748173090a4fd4a028001051e0a5c035848502aa0074318822d00ce189416891cf065a0bdc04588b7230a147c0018fca803b000402a8b1700c20104031801d183e000201dc3670072044c088844d002a00ea00ec05500022c5c020806100c611dc00e800b01d204149fa85ff04f243146f3847700722dcc1628a5506ce25043e287c1089a07c2020c041003a34d202ac01d00163a2a00ec01d00aa002c00081710085015602a800b0002015c06f816880af002c6c08001008e0004022800100ae018400e8171003a00044b280690972021497a87bf10a61334000806b003a25942428155001600049fa8a0d042e2d3c8588e0a810b002c0008bad0a9e085c0748173090a38e46f79085012a01d60da90b10e9901a6165801c803712b42b1801a803b0074020c04100c30114000405f858e13b40d680c08083000402080e52186000200ec001008e344c00e800100af03a4044401d8002011c689801d2716002c2ff800101d20dc402b847727ea27cc19b950280af0004242895c803b007402ac001008f0c54022401d808e0074000800b00863a0c02a93671c150156399800b0002010c06f8d8103924a946e7401d8016007472f40478016347200ed4df0001006e0dd859880271c94767400d81d2011c0b98487011e409ca0289a300d2426c17b841f209d002e000806b2b7a0112001c26f24324622000c0030002002c65040098ea20912000c4b50002000c0468013001a0b0c04f83150c621204260800924de14144929081003a00ac2388e4d0c1a43942da92610bfa154488a86e903ea07cc17087748013002c65985b700060234009800b001a393426680350036533c632800d0006023400480128037000c046800d00260b0c42987bf014a002c35e40098586137a000c003011a000418a800d0c62006a000c4b50002000c0468013001a0b0c0058e4d1db2133402a803510a6216424985530f7e3d8c409889b0c7618f405286d10ae2066c030805705c6017a000c003011a004c00682c3001602c442988510f7e3d8c76692b301460294000807500160034001808d01620b0c04c88530f7e028c004918f256631ac04f80c3163602941ba80bb020e32da03ac19b0926154c31e857100c23b7c622828d18a10186635828d196d017e26182a90aba31e202bc003011a0034161831f0bd622ea02ac003011a003400982c3099a214c3df80a51c9a00d401580091db20264005918f191a31ac03882152bf202ea00dc5bb0489004e009801b001630f200dc04d24de006a014cecd06a5006e00d84c109520134005800d0006023418a8631005216d45c98765090253ac13d80911d6e487c4fb8c2307261b9c1c08377224a0a6c09d860d036609d49b885290a4e3e9c10383c7155500a600584b5010a32ca00dc00b001a000c046801b09023adc2ed80290b6e0dcc65b40298016315c0598c508037002c25a8003011a0c540068631099a2164428889b1d9a006c0428cb704e24f2200dc00b18ae314424080b280271204005800d0c62004c61e90770721004e00580cf1879002e0058003011a0c5401480eb001a006c84587bd1d9a00b416180131b022fa45f280590ada1eec57482ed0b3a11dc2da8e8d038e27dc2608a0d045646d47418e0b036a051c42b402980522d8c261800d0006023400d908b0f7e214c01682c300260c543188be5096a39bc9e586a11d1e0244741847726be3d244fb86770f563bd415481c71f12079c70590d10e1244bc6e74029800602340068013062a18c402a401b8026002c02f40138016000c046800d062a18c400980eb00361294a388315012602d200dc00b0006023418a801301d6003400d82c3005a422c3de8ecd0052120403084c113ee308c02b8c091b26) (ReplayFast.packedGroup 6 0x3a400680670212000c0a3400d806a01ac333808d00e6000c0588147213e057c2aa81ab02520c5435f8035001a16d44b84073806a01ac333808d000607240fa815101d205cc0948487212e50144d181bb0256037c90e82f7288101ae0538222800702c402280b900e601ac0018171013e09e403a80858202027c12c82c50f8a1f040af88010fba09da03ac293089606ec03a8443068203c4042407580c2035c0b980e9020204942da81c5041901ce35993f480d705c40e78173062a1afc074848500d64fd4a02908502aa0a5c858807304c1000e05c86b30b8605cc074817127ea0d0ca029085204e01d400182c5243a03e2001c1bb0956000a03ac3150d7e01d20c7c04502050236022808d020504d609a815082eb464c2fb805305aa085412980e1809e097403680e0826712f40d390f4814f019c05381ce8253574402240a78252029c10b80f8825304a402f8041095249b402280a700be3c6c0ba82a9026615541198733090238020bac05f1e3612a402280a700ce04cc0ba87650122402416982150cf649ea0bac733034a1d2404884750b722b72099c0cf026252fc04a412980be445c020411786ce0152053c067039e02e408b80a700be5124a67806702ea04a40c785c7026612347d541338172027c02281330f863bbc3e087b90f7a3b343e288291f0a00b402c80eb00ce017c7b0909905c6071c1658abb1f761ccc7d586410792124c2ed84050b0210ac271820b029a0a8403e84771f02092a0c7c09f008a03ac0d280910e5217420bac0a7054504ce84595da814f017c2408067014e073a095d44902d207d418a819101d2437c8588b4f0475029e02f80a70b8e110c3478213062a0644a248067098227dc5358feb201a08c2053d31300be045ca2494cf0472027c0af8abb014e1f0c77795710149045e03381cf00be04ac020848100ce04cc3b280910726171c02f84a90366011441c94cf243e3adc27d850b20e213044fb8c23022e09d428f85270a523e9c1038aab23fe0f1a099c05f0902017c254883900ce487c75b84fb0a1604cc2608c2302ea1b0c8924175a03652d40d2827c82673adc0d9944900ce09240d28749052227f455383e3156a0d7c08b412d8b8e4b2ca4092d28257017caca80408253017ca24815e824310d40c740898d960b8c7ec405f828e022401c809f00be02e4033812900ee0164095954b019a04b40c981692906037c09081c7057e0f9a096c089025204ac05c805f00ee019c04f954b019a04b409980590072520c07c4133830608d4067412d80ee027caa58121038e0b2c1f3412b8112019c127412980ce022404f805f017204ac14680452a9651e410181c9019a3da404a87bd1e42030409081d703a62884094412ba18e0452044c1750082051c02f81bd0092019c0b580b9034204ac09681cf008a017c0b5815f0266022407680f9034e2be2099c05f011e030403481ef034e179407681332a2d04b6223804500ce04b40b481c901be01640d392a7254209ba096c05f037a01140af862b05a6402410a90b905c60c1c185915d0d6a45d4271812d00b2155439984bd017a1f2c4338581034e03e2096c733011e4a04060412b82d63f6c0de80491e22170c28492cf095a49fc2cf836d215a08f496f82491b9a1834a70408980be04b409584e306ca022408285e525220af41418bb08113022405a829d252107be03485e5011e0af4096812b09c60d94948883b1002092c00341a180be05ac9dd84fd009206f407b92131fb6019c0d0960f071a479415986c68343017c024816b037a03dc9098fe71fb6019c31591e520123fb4887874b060e125c24c826722021bdc4cb81ef03da3e540d2417580be55f40204129a8e60a9207ec44721f5017e033805f028d02de3e88813031612b47f6808b27f202da07dd08f297e039202fc1cf03a2017c07d8f1d02bd017e0e880fb00be04a4020815f0aaa05d407e80f882eb13b40d981ad05821ccc2bb82810bb6012c169821504a626f2094c0fb016612f4223804102be155409480f901de06840e59177226605f207dc1d101f6027c02f803300ee0b3418a93ad0586552c3df821f097a3b1c1f385c301f2071c0da913d050e0814104841508ee05d418042cd82e202ca159c60d0bfe3de207dc05f03a2010425685c3012e087c26080fb297e03e207dc28b25c218a4ac8401b895a4b8c07d801a85571c242a842a58bfe092c14d892080bf02c40a381cf008a05c415280b1028e017c02242a985820b1c044405f839e0744154933700aa017c0b642a9a9be0102152d31305470114058429d93e220ca13ec60d04f90a6605a94bf02150a46395873302b10a3ea398146851b0114047428b8ac6128a014c847005108de11b8460851301140ab4285809a189416b824b05360a12017c62505aa3d747928215246a10740174287805a4252115c447045613843e98262822b04540ee428183a2041402f81ce826b037c3ef819c806300c409a4029897e00a213bc1ad04ed09c6162827084c3530c1304269886609a213fc2d51a09090e317824284fb128437142198432486213acc2304e909de01e934484e300d47b9426f897a43d2134c1ad2861099e0d8837a81e703cc85c891684af3d1c3ad871b0b25094e129919704ad03d633380f528ad08ae22384bf0136185c133408d811e0234115833f0391)))) (q (q (ReplayFast.packedGroup 6 0x67427681f5002a00fc00080e7062a1afc03580a70ad60d9c0d682cf006a037c0d992f9015e126424d801f032e08648c5812d033e1d243a8872d140100d60e592252b6d00a600080e7078a0014000911702a1005600280010052005401a825b2872054201ac1bb232a022a014d2c316ce06ea00ac44b088e000400280e700d612fc00a943905b2566c780819d026a08cc2aa80df093600f423b81cb01de0d0c0e4805900bd00562258001000a039c12081ba800b00a401a806b0c2e000425f809b002a443439980570aaa001201dd10d000100a601a802900d6185c00080e701361ccc885808b058e1a1c444828f0c7d00d600080e704b62d9cacd8f0109360b64318958a8053000407380b9088e445c014804b05b2566c78080e509361ccc116816121720854417841d2286236a014c001221a000488b844701160b1c399814506ce0b3c473930f11c100562aa84470c2e01fa002c447252600ea000c00100520012000c015008a00040db80f7000a012403591e516022fec0fa81c902d608bc876942f242606ec27e86c705a60854a71836b20463c1c7189242802b0014035802f0f963d8c00a80352996037a01ac0a7002a01ac002802f0f9e21cc25f81cb006a0912017c2ed2212485c02280c0802b5514000400580020014aa28192800b001405a8001036e03dc035861702f21afc02484bf013601140b5828d299e43b490980590316155427184fd204603f411587d3224e401a002c06b0c2e069c1468059047d000600081cf00d601cc1768045000a016409181ad154603040d9922f00d248bc25782d70c4a3fec98791ff0cc50016035807305da029c05c8085000a00bc03e400580e60ae410e82d7010a08cc0358edf0f9612bc02284bf0136155400280e306ce54bc14280e4800b0ae40358edf0fa2204c3e587fd05da2a8c9b18133024600540028283044e0f6481a407d80fa035a042c1b3245e01cc2578045014e02e416b8625245a20e401089eb1c620c4c1c4836f00d63b7c3e584bf01361554042805705724dd44bb4085835a3feca97808a80e7000403584bf0136042c1468193035a01642578555053206ccb0680bd0f960b5c41c952f0315000603584bf017218c430b87330052042c14681ad00b200040d980851d9a55b403940858e6622244328f9b0316544441c407382f21afc03584bf0ad6026c7668687017a111c46c82e300e6062ca718120805301aca658029111101fe24a8f9a8003155405a800122ee43742238865031627442c0407daa76015a03ac2c714a1018e81182950d8d017e88e817d05c6448a01dc2c724b100e60018040806f016417693ec805f012c0174003800600ec862801981d20112001c05f007200dc00180b9003249fc02b40198032018c52c87cb0f7e433a02fc03701f200640168a9502bd00e601b801900d612fc04f803900c6072c21f9356807351c401b801900d612fc01c805f00c629643e587bf1566068c994815080c700dc07c405f8a1218947928f5d05aa0b8c1e48f610f961efc3f6805f01ca4ca40cd80f280bf072c2ae81a302fd00e625f800301c6072c1269356806f00dc03586670006027c05c803903a100ee00181d08073170c0da856301ee14245f68fdd21423c4406693a122d23f9c1be92df03da508c075902f00420ccc8c8403782be000c00c81af005a02843e18eef2b4600dc08881e703be533c0a4815d274500de05c809f0006006403584bf035e4d5c0e3802d01421ef476691090f863bbcad1803723c607342aa80390362074201cc443005a02843e087b90f8e12fc9ab81c700b2000c3fa814d02d601f409d810d0752234c270819d0d22278201bc0eb021639dc0b58530806b1554a4940198032023c0018123006a055ca6780c1042e4e740e487bd04e6046c0348f5b012900d601a80c10176217201ac019011e027c2258115006a000c09180b9036200dc04a90a1077100de2238019011e01ac25f8667035e4ca43de87c31d9a2ddc77780bf2b460b8c334809302861a448c589fe806b000c091816b038e072c06094cf03623f7488081570fea02542a9803904da024a00cc09f01720c540758003024601ac066809500321ef47668f21215605ec0604019862a02e4911806901ea09940ab401780be44240c54003814e088c01d808d05c6000c1768099012e08440598063039e57a400b807f020a11dc02990c92bb2135a00bc00300c600ec0e795e90f863bbc3e087dd0f8a20a44008f850f8e185c046821101320bc401a8101013e0b2403a817728922aec0af91190e660d9c204863f080e178c2ef944709ce097c38784e10032005c113814f006d01d603181cf04aa000a031c08d05da02cc04b86bf097e00ec171800300b200d404d862505a2050c8e780750792083c010821b0f7a45647668ec92132071c03181a901f203bc86c848f0f41018e253807304f61b1a01dc147011a041c03582ed097e0b8c0018059006a026c05c844700ea02cc3de87c100c6473c7928ecd0fba083c08290990f42071c128815f0356021403d803a820f000c02c8035014e073c1278223183a02ca046c00300d612fc7b087cb0f7e0234af481ce80bf017c083408d80ce088c00184bf1ec21f2c3df807580ea29540a34075a662057c282919312b60412039c6ad0d760f541de400d835649a2001c0b1008a) (q (ReplayFast.packedGroup 6 0x19601593ea80bf0214822405d810a40e202dc01703a1014600b8136809f005c0984045802e044a021c017022100de00b81f080672684a16806c806302c403280b4802f005c01a816b012e01442868ef900661204018845e80671434028816b005601649368481093602f422f93eb1dfa4624157809b07124a2c0974031817a173c0b58059005627dc04280cb013602a40348bd122ea05bc98e4017a2520114020800b0162017c0a38163006603940b580970056016400b819b0156026c171807d057e02843e287c110261ee441b815f0062033418e842d086610c401b80810106017402d943f0fc20844799403788ee057405d8551043e147c384804c8063039400b81b10086066c0a3803701da00c201bc04f00b23f1a018c00b016200cc05087bd1d9200dc07c401780fa05ac02f812f06ba025c00b85c7006211dc05d85510a3e1c24382804d261900c602f814701120afc00580b10066028c3e287c110021ee40188104811303940b5805f025e0d740228147012e013c876843f0126266202fc0670112017c00b4089824e047402c81850111017e022805f0081024e2ed80da81130164015940a80bf025c07284fd0a1e0114271807d043e480c04485c7001602c40b5802d057e028c3e28813028e1a942ed80db019a017c895832280bf002c037805f00c607b4035843f150626ac4d286530ca2128c4d9914707be26a2044c5c702d608148e6821f012e024c04480ae81cb42d42848147017206fcaae8016808b551405c8ba5028d005e0458016806b02e40a3401b808a00d2001c01b0005038e457800281c304e400140df808a091206dc0e1000503660ba800281af3d640014087810e000a008c01100050246022809081ab3e4400140d38622000a067d2fd00050336022824a8197416400140c9808a3c22063cbaf0005031690380028183011434d40bfa176000a05ecf49000502ee9af80028173000c02280ca816f0114a8240b59f26000a059d181000502be3d5800281574f3c00140a9a79a000a053c8b50005026e8c68002813320b400140959152000a049cf890005023e06a8002811b1314001408b808a0692044c30500050216186800280ff0114222407d808a02ca03ac04505c101ce184800280e3011414f406580ca000a037c045053501b6069800280d70754001406983b6000a031c0c50005017e063800280b301c40014057808a1a52026d05f0005012ea0680028093415400140478f324c3c1e34045a19a000a021c5550aba033a01fc141000500f6771803d0eee1dcc560403d95861de4571403b8352022405440398902184416e92d3055500de8718180806b069461089fc805f14140c6845880030d841af91f1000100ae2618002803f00ac00f8625000612bc0648f0e803f000c015801f01b2059ca3b822480571d74001401f809a4a7400ec0d90005006e2e381d50c5641644548c2700da01bc1e781892a2900060008b5a802f03c4052400b8016000a00ac2b91e7d002625287412615000e00e80018072000c18a801500ee002405380010172005c07f84ad03861424a2893a124fe1c9410e803a802f0054001801f0c2e00dc3a883150079000e0018041006a02ccaa68008802b00040af8039003600240008003002a2e94abb816c802b005418a8003008a077200ac009014e00040238095020612b40e1850902d64eec015400980720744004801700360054059881d01f5005601c8009002e006c02c8015003e029c223802f030e391405a402f8072424400b401ba10e424404740178072000400b93370129005e00080150155002618a801f0c62029c00a80170012006a015c315008a12f400f809b01820a242ae92550329006e00f8315117222743e9802e802f029c18a801503a2063ca5f80da802b00e400f80a70c6206cc01580170092011434c803f0122005425685c325c6528c27187250096006c7f680428097011400a84ad003e14dc01d4015803e029c0008014809300e4015801f014e18c4000908f2b3603fc0ac80610ea2012c02486ad059e1d6c3a482c71509012e8478291003d01260008061003e18c4167874906ee0a9c03a403f802e0ab400f84bd0c62000414681831cee016425685c325c6528c27c85070e4a00fc7bf9245227900fe00f80a7030e185c000818302f21f2c3e88f63113618f400282b705c6090c0314017803e029c3188001007e1a640488017031651240c14017800200fc022801f014e005c00ac0ff012a185c00a4017800200fc0d9801f28920a2405b8016807f423caca814a807b029c3188244805700e43b2801f014e18c401582448077007c1608fed003e029c02182631eca4fda015c001211e057a014c4a10c42188c322920a803f00e401481cf006a12bc053821d01724b540e082d70c4a48b401082af05c638c4189839d0056061c0c7801f00b20a0c14584b305722eca015c62505ae48b401082af0172029c7188313073a507417184af03d200ac7c18f8f269612fc2e1801f0ac64794a5192e321060b947a581c70bb202fc324824b0f9a03c43dc809302ba454200fc5c30c4a0b5c9168021269612bc00f85891c4100a608281cf0006010401480358002057a014c1c1245d007e35d862d22b900563a880368003000c0008040800b185c8514001800a000407381650051001600280290076) (ReplayFast.packedGroup 6 0x400f8041001a01f4000804f00b64cc400880330f8a0016a6292ac800300d40028003009e037c00980190002017402580890792003402081cf1fa21ccc4134001800a003406f8085002600640468091011601f401c94c5003a017c0248027004a008404d80cf0002008c4d54001800600fc04684990002037483d82370ad10076006807d298a0adc191880f2372007200cc019000a00c406f400d801a00be00e801f0081007600280df0082004e00e80d6801b000c0af803b00b600140338091011610ac01e83930aaa171c02c8097090202f401784e30102004c006403d80ce00d201dc003085600ec0af8009800a00f42e3807d012e037c10f805b0446051c2aa9331097613b48db87c5001a11dc44d872500ca02ec05e851f0c0e00243cc874f23160ca433840098b8e002c3848071009a3c94a628008807b0014052403b800a029400285c70016025c06f80170856129c02c802b0902038404e8065017a147c01c80870d720be4991804d00e6149c29486bb0ec6011a019c07d012e0adc15d934901b20412014c08301b1006e012809a801301640158081013607fa002c005086601f2002c003003601f415f809f011200243928005003254b43e287c3102620a4777840507925024ad1800300121d943a48f5d00c1006e00180090eca1d24392807d00ce007c0b68089006601d4a0b8a8d11810026002801b003200241dd8765019201ba00dc0030036002413c800500fa002c219801d03f202244f1872d02da0afc01d401b8eca006c79a80288037000c002801d011201f400d8033057e00cc002801900fa10cc0048279007754b495687c48067000c002801d0b7205b200dc07d0866005c0048abf070a296ca5d84d10ebd00260048003000a00740444009800a1d940458009006607e4100801a80670024002803d03ee091a011c0030336035421f4009800a00240f68003000a0024031807d0eca00740f0806b087e022c54140098eca002479a80950eca0fc4004c7650012022c04c4009800a1d94004802303f200a604580428047000c002801d006e01f400b84d1086627344f183fb0e561cb44dc809305aa05a2004c02b077e1d9403f8003002e00143b28073082a023c0118025056a23bc250805703ee066400e843f09a24d92002c7650012001401d80330052002401d800500ce01540278765006624ec02881ab11ee01f449881fb086624b2028c75100a100ce033803280ab001400f8037000a007c033804f0b7201d401d80090eca029c4d089c703ca29da01dc005003e00dc01d800500aa028c00280670eca0e1c3b0806c8147019c00f807d057e01d2019c0331e8e03041bf406d8eca028a02ac05500d9028e045897c80eb1d440f9406d800a007c033800900fa1d9421982bf03e60cbc3da40558006005c002801f00121d940e2807f016e00541e79004809f000c0af4005800600140b4807d009e05b416180090eca24d402a8056800b0014004876500aa015c114875112fa3cd4a169565056100160278009006e0154002957080ab012401280b4800b002c2dc872900fa21ac4368f851136212c3e3908b03e6088400287512b91013e0048f0500690026004804f003e3c5401a404f806e002401dc9030eca022a01bc00301110026001800b056e01f40cd8009006e05b4027952d0f8a204c414805502d201b401d807480db000c01b800b001205b415b819b2a5a1f14409805502d2013c88c80fe80ab000c03e82d51436018201bc03700ce00240cd807d05aa10cc03682e302b61cb403e8433008a07cc02a85b90ea209a43bd882b118d01b60018009002e07140358069805601b201bc0030012005c01b808d038a01ac042806c806f1cb4001876500ae1742004c00300fa1d9400f82d3015a02fc3a48057086600243968ac303c6029a004c003003e1d2405c8017029605a4049958705222a9a003c02d1ded000e0018007094a00d2003c5c3000e00243b28003006e095c2828034806f000c01a803700d2001c1114069801201f42198003000e1d9402b875108a900de04b8003000e00243b280571fde00dc2af80688087010c08c87770ee22b9a034c07d0012002c2829115215a3d7c3bf8039298a291451b877102a500de0048003000e02e41ae81eb006e04fc3a88505159e2aa408789fe8087046456287691585001e00180b9028e129404680090eca001a014c93b0eda1dc43b48937125a47dc49c40078116001a004c00300fa0024014806903b2010c0cf94490586024406180e300ad01a600180a301bd00be017806901a5028e00484a5027900a678d8009800600d2003c099084e3cd404a40038012000c2e0808a8007025c01485630ac209fc03e801f00820afc0058003028e016c0038104800700a42af800907261204001402980120e4c01484ab0056128a03cc2e3015d00262e18079095601f400f804100b60afc08f86a7020a00240a380070015002606880a5012e087c282800880f31d0405180a4800f06a4a9687c10fba1ee43e2880106ce0a0c03c800704e2113499940a38b860342043c625288a021c15a4077818a1104059407184d60f0c037c07700e100e603b806e8017002c0584019803202c2017c08d0071000e253802e800300040014029893600a2049c017054d005600a807c8113005c55d40838d8a4a12040c02b0cc9))) (q (ReplayFast.packedGroup 3 0x26ac015933d005e00cca9687c51026071418e818905c6006c47740158006007c04440138006000400f801301120046002800103ee0042009c01f0029004603e94c50072005c00f83b3134e001c40787bf2a5a045c0224007801a0c8c03e400580fa00bc000800500663f443e28813000e007c01b8011001a00e4a6288f503c60c741718068800f000403e8097000a00a40068039298a246a002c001003e0104003800d00fa0004027805b028e06ac998855509da06e43e282b705aa0012003c00100ce013c1c9808b0026001c15b802f012e031c01580770011001e000801f009e0104006807d00b606ac03c80068027) (q (ReplayFast.packedGroup 1 0x1f143e08813106e0afc00882d5000e261403d805b2336051a001c001002e000c2fb8053001e464a001c0130006003403e94c50072000400b801f002a) (ReplayFast.packedGroup 0 0x2c000801f0082000400280150006019c027807d005a002405081f703fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38145 : (runProg 6 (evenMask 217) (s38145,get4 s38145 0) p38145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h47 h52 h56 h80 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s38145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z823 80),Z5192,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u30 Z1521 30),(R Z6625 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2591 u116 116),Z7337,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3780,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1000,Z5506,Z1000,Z1000⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6794,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2854,(R Z7747 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z459,(R Z4761 u8 8),Z459,Z459⟩,⟨Z1183,Z5990,Z1183,Z1183⟩,⟨Z2150,(R Z6951 u104 104),Z2150,Z2150⟩,(R Z3074 u52 52)⟩,⟨⟨Z643,(R Z4902 u8 8),Z643,Z643⟩,⟨(R u27 Z1369 27),Z6224,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2354 u38 38),(R (R Z7133 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5342,Z885,Z885⟩,⟨(R u91 Z1592 91),(R (R Z6697 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z7386,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3833,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1041 u116 116),Z5636,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z6844 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2918 57),(R Z7815 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z497,(R Z4793 u8 8),Z497,Z497⟩,⟨(R (R Z1225 u8 8) u56 56),Z6046,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u99 Z2211 99),Z6999,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z3150 121)⟩,⟨⟨Z678,Z5071,Z678,Z678⟩,⟨(R u91 Z1393 91),(R (R Z6279 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2386 47),Z7171,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R Z5412 u56 56),Z923,Z923⟩,⟨(R u80 Z1651 80),Z6729,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7530,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z326,Z3888,Z326,Z326⟩,⟨(R u30 Z1110 30),(R Z5747 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6882,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z550 91),(R Z4832 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1245,Z6094,Z1245,Z1245⟩,⟨(R u108 Z2266 108),Z7037,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3198⟩,⟨⟨(R u80 Z712 80),(R Z5098 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1428 91),Z6456,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2473 108),(R Z7230 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z945 27),Z5462,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1763 u97 97),Z6754,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2803,Z7649,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z387 80),Z4319,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1147 u94 94),(R Z5858 u56 56),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2112 u97 97),Z6911,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2977 121)⟩,⟨⟨Z593,(R Z4866 u8 8),Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),Z7066,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u80 Z805 80),(R Z5144 u56 56),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u30 Z1505 30),(R Z6540 u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2558,(R (R Z7279 u52 52) u116 116),Z2558,Z2558⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z827 80),Z5215,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u30 Z1526 30),(R (R Z6658 u52 52) u116 116),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z7354 u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R Z1011 u52 52),(R Z5568 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1878 37),(R (R Z6802 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2858,Z7758,Z2858,Z2858⟩⟩,⟨⟨Z471,(R Z4767 u8 8),Z471,Z471⟩,⟨(R u85 Z1188 85),(R Z5999 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2156 108),Z6957,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z654,(R Z4917 u56 56),Z654,Z654⟩,⟨(R u91 Z1380 91),Z6237,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,(R Z7146 u104 104),Z2367,Z2367⟩,Z3299⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3603,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z905,Z5363,Z905,Z905⟩,⟨Z1603,Z6705,Z1603,Z1603⟩,⟨(R u101 Z2740 101),(R (R Z7394 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u85 Z1073 85),(R Z5649 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1938 101),(R Z6857 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2929 57),(R (R Z7838 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z504,(R Z4800 u8 8),Z504,Z504⟩,⟨Z1232,Z6061,Z1232,Z1232⟩,⟨(R u108 Z2253 108),(R Z7014 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3172⟩,⟨⟨(R u30 Z688 30),Z5076,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1399 27),Z6353,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2398 47),(R Z7180 u104 104),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z5432,Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6734,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2790,(R Z7544 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z336,(R Z3977 u8 8),Z336,Z336⟩,⟨Z1114,(R Z5784 u56 56),Z1114,Z1114⟩,⟨(R (R Z2033 u8 8) u38 38),Z6887,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2946⟩,⟨⟨(R u91 Z558 91),(R Z4840 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,Z6102,Z1249,Z1249⟩,⟨(R u108 Z2271 108),(R Z7045 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u47 Z737 47),(R Z5111 u56 56),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1447,(R Z6464 u104 104),Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7236,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z970 91),Z5481,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u99 Z1801 99),Z6761,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2821,(R Z7664 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u80 Z396 80),(R Z4539 u56 56),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1156,(R (R Z5939 u52 52) u116 116),Z1156,Z1156⟩,⟨Z2126,Z6916,Z2126,Z2126⟩,(R u121 Z2981 121)⟩,⟨⟨(R u80 Z603 80),(R (R Z4879 u8 8) u56 56),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1331,Z6185,Z1331,Z1331⟩,⟨(R Z2325 u111 111),(R Z7087 u104 104),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3267⟩,⟨⟨(R u80 Z809 80),Z5158,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u30 Z1509 30),(R (R Z6556 u52 52) u116 116),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2563 u52 52),(R (R Z7288 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z852 u21 21),(R Z5254 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1570 27),Z6672,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2639 99),Z7361,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z190,Z3816,Z190,Z190⟩,⟨Z1026,Z5592,Z1026,Z1026⟩,⟨(R u37 Z1883 37),Z6819,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2900,Z7768,Z2900,Z2900⟩⟩,⟨⟨Z480,(R Z4777 u8 8),Z480,Z480⟩,⟨Z1194,(R (R Z6014 u52 52) u116 116),Z1194,Z1194⟩,⟨Z2160,Z6976,Z2160,Z2160⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z665 u69 69),(R Z5038 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z6248,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2375,(R Z7151 u104 104),Z2375,Z2375⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5378 u56 56),Z909,Z909⟩,⟨(R u30 Z1617 30),Z6715,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2753,(R (R Z7508 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R Z295 u69 69),Z3863,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5691,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1957 u104 104),(R Z6862 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2933 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z509,(R Z4806 u8 8),Z509,Z509⟩,⟨Z1236,(R Z6070 u104 104),Z1236,Z1236⟩,⟨(R u108 Z2257 108),Z7025,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u30 Z3177 30)⟩,⟨⟨(R u80 Z698 80),(R Z5084 u56 56),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1404 27),Z6378,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2406 47),Z7205,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z5441,Z931,Z931⟩,⟨(R Z1734 u38 38),Z6742,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2794,Z7555,Z2794,Z2794⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z4035 u8 8) u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1125 85),(R Z5819 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2067 57),Z6895,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2951 57)⟩,⟨⟨Z579,(R Z4848 u8 8),Z579,Z579⟩,⟨Z1253,(R Z6137 u104 104),Z1253,Z1253⟩,⟨(R u108 Z2275 108),Z7051,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u47 Z3219 47)⟩,⟨⟨(R Z745 u16 16),Z5120,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u85 Z1488 85),(R (R Z6479 u52 52) u116 116),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2519 121),Z7254,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3752,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z979 91),(R Z5490 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6767,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R Z2831 u56 56),Z7676,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4747 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1168,Z5961,Z1168,Z1168⟩,⟨Z2137,(R Z6924 u104 104),Z2137,Z2137⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u80 Z608 80),(R Z4887 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1355 u94 94),(R Z6203 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2339,Z7093,Z2339,Z2339⟩,Z3274⟩,⟨⟨(R u80 Z813 80),Z5171,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u30 Z1513 30),(R Z6608 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2577,(R Z7312 u104 104),Z2577,Z2577⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5317,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2708 37),(R Z7375 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1037 u116 116),(R Z5604 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1891 101),Z6826,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2909 u104 104),(R Z7807 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z488,(R Z4784 u8 8),Z488,Z488⟩,⟨Z1203,Z6022,Z1203,Z1203⟩,⟨Z2170,(R Z6993 u104 104),Z2170,Z2170⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z670 u69 69),Z5061,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z6269,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z7162,Z2379,Z2379⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z918,Z5400,Z918,Z918⟩,⟨Z1641,(R Z6723 u104 104),Z1641,Z1641⟩,⟨(R (R Z2774 u38 38) u56 56),Z7525,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u30 Z1106 30),(R Z5713 u56 56),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1962 37),Z6873,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),(R Z4811 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,(R (R Z6086 u52 52) u116 116),Z1241,Z1241⟩,⟨(R u108 Z2261 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3187⟩,⟨⟨Z704,Z5091,Z704,Z704⟩,⟨(R u91 Z1424 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2438 47),Z7212,(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z935,Z5452,Z935,Z935⟩,⟨(R Z1759 u97 97),Z6747,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2799,(R (R Z7563 u52 52) u116 116),Z2799,Z2799⟩⟩,⟨⟨(R u80 Z381 80),Z4183,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1133,(R Z5843 u56 56),Z1133,Z1133⟩,⟨(R u121 Z2096 121),Z6901,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z589 u44 44),(R Z4857 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6153 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z7058,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3252⟩,⟨⟨(R u80 Z755 80),Z5127,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u30 Z1501 30),Z6483,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2537 u97 97),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3412⟩⟩,⟨⟨⟨Z149,Z3757,Z149,Z149⟩,⟨Z989,(R Z5495 u56 56),Z989,Z989⟩,⟨Z1831,(R (R Z6775 u52 52) u116 116),Z1831,Z1831⟩,⟨Z2841,(R Z7742 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R Z4755 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1177 85),Z5966,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2144 108),Z6930,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z634,(R (R Z4898 u8 8) u56 56),Z634,Z634⟩,⟨(R u27 Z1362 27),(R (R Z6217 u52 52) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,(R (R Z7114 u52 52) u116 116),Z2348,Z2348⟩,Z3283⟩,⟨⟨(R u80 Z818 80),(R Z5179 u56 56),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u30 Z1517 30),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2587,Z7318,Z2587,Z2587⟩,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z824 80),Z5202,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u30 Z1522 30),(R Z6627 u104 104),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2592,(R (R Z7339 u52 52) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R Z166 u8 8),Z3786,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1001,Z5507,Z1001,Z1001⟩,⟨(R u99 Z1848 99),Z6796,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2855,(R (R Z7755 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z460,(R (R Z4764 u8 8) u56 56),Z460,Z460⟩,⟨Z1184,Z5991,Z1184,Z1184⟩,⟨Z2152,Z6953,Z2152,Z2152⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z644,(R Z4903 u8 8),Z644,Z644⟩,⟨(R u27 Z1377 27),Z6226,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z7134,Z2361,Z2361⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z5345,Z887,Z887⟩,⟨(R u91 Z1596 91),(R (R Z6699 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z7387,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3835,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R Z5639 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6845,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u57 Z2920 57),(R Z7816 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z499,(R (R Z4795 u8 8) u56 56),Z499,Z499⟩,⟨(R (R Z1227 u8 8) u56 56),Z6047,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),Z7000,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3155⟩,⟨⟨(R u30 Z679 30),Z5072,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1394,(R (R Z6280 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u47 Z2388 47),Z7174,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,(R Z5413 u56 56),Z924,Z924⟩,⟨(R u80 Z1652 80),Z6730,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2780,(R Z7540 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z331,Z3890,Z331,Z331⟩,⟨Z1111,(R Z5748 u56 56),Z1111,Z1111⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6883,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4834 u8 8) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1246,Z6096,Z1246,Z1246⟩,⟨(R u108 Z2268 108),Z7039,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3201⟩,⟨⟨Z715,Z5099,Z715,Z715⟩,⟨(R u91 Z1429 91),(R Z6461 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7232,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3376⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3716,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u27 Z954 27),Z5463,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u99 Z1796 99),(R Z6756 u104 104),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2804,Z7650,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z390 80),(R Z4353 u56 56),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1148,(R Z5869 u56 56),Z1148,Z1148⟩,⟨Z2117,(R (R Z6913 u52 52) u116 116),Z2117,Z2117⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z596 80),(R (R Z4872 u8 8) u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6169,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),Z7067,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u80 Z806 80),Z5146,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u30 Z1506 30),(R (R Z6553 u52 52) u116 116),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2559,Z7280,Z2559,Z2559⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3539,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z828 80),(R Z5218 u56 56),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u27 Z1558 27),(R (R Z6659 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z7358 u52 52) u116 116),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨Z1016,(R Z5583 u56 56),Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z6803,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,(R (R Z7763 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z472,(R Z4771 u8 8),Z472,Z472⟩,⟨(R u85 Z1189 85),(R Z6000 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2157 108),Z6958,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z656,Z4922,Z656,Z656⟩,⟨(R u91 Z1381 91),Z6238,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2371,Z2371⟩,Z3301⟩⟩,⟨⟨⟨Z35,Z3604,Z35,Z35⟩,⟨Z906,Z5366,Z906,Z906⟩,⟨Z1606,Z6707,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7502,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R u85 Z1077 85),Z5656,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1939 101),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),(R (R Z7839 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z506,(R Z4801 u8 8),Z506,Z506⟩,⟨Z1233,Z6062,Z1233,Z1233⟩,⟨(R u108 Z2254 108),(R Z7015 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u30 Z3173 30)⟩,⟨⟨Z689,Z5077,Z689,Z689⟩,⟨(R u27 Z1400 27),Z6362,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2401 47),Z7182,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,Z5436,Z928,Z928⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨Z2791,(R Z7545 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z343,(R Z3979 u8 8),Z343,Z343⟩,⟨(R u30 Z1115 30),(R Z5785 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6889,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2948 57)⟩,⟨⟨Z560,(R Z4842 u8 8),Z560,Z560⟩,⟨Z1250,Z6114,Z1250,Z1250⟩,⟨(R u108 Z2272 108),Z7047,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u47 Z739 47),Z5115,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u30 Z1450 30),Z6469,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2497 57),(R Z7249 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3747,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z971 91),(R Z5484 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u99 Z1811 99),Z6762,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2827 u56 56),(R Z7665 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),Z4647,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1157,Z5954,Z1157,Z1157⟩,⟨Z2134,Z6918,Z2134,Z2134⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4882 u8 8),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1347,Z6187,Z1347,Z1347⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,Z3268⟩,⟨⟨(R u80 Z810 80),Z5163,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u30 Z1510 30),Z6562,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2565 u52 52),(R (R Z7289 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z859 65),(R Z5294 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R (R Z6689 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),(R Z7371 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z191,Z3817,Z191,Z191⟩,⟨Z1027,(R Z5594 u56 56),Z1027,Z1027⟩,⟨(R u37 Z1885 37),(R Z6821 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7804 u52 52) u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z482,(R (R Z4780 u8 8) u56 56),Z482,Z482⟩,⟨Z1199,(R (R Z6015 u52 52) u116 116),Z1199,Z1199⟩,⟨Z2161,(R (R Z6978 u52 52) u116 116),Z2161,Z2161⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z666 u69 69),(R Z5052 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),(R Z6261 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R (R Z7159 u52 52) u116 116),Z2376,Z2376⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5383,Z910,Z910⟩,⟨(R u30 Z1621 30),Z6717,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2758,Z7509,Z2758,Z2758⟩⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5694 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1958,(R (R Z6870 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z510,(R Z4807 u8 8),Z510,Z510⟩,⟨Z1237,Z6077,Z1237,Z1237⟩,⟨(R u108 Z2258 108),Z7026,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u80 Z699 80),Z5086,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1421 91),(R (R Z6385 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2407 47),(R Z7207 u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z5442,Z932,Z932⟩,⟨(R Z1735 u38 38),(R (R Z6744 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2795,Z7556,Z2795,Z2795⟩⟩,⟨⟨(R Z350 u69 69),Z4147,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1127 85),Z5829,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u57 Z2070 57),(R (R Z6897 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z586 u16 16),(R Z4852 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1254,(R Z6138 u104 104),Z1254,Z1254⟩,⟨Z2276,Z7052,Z2276,Z2276⟩,(R u47 Z3221 47)⟩,⟨⟨(R u80 Z751 80),(R Z5123 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1489,(R (R Z6480 u52 52) u116 116),Z1489,Z1489⟩,⟨(R u121 Z2523 121),Z7255,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3754,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z980 91),Z5491,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6769,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2833,(R (R Z7682 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z429,(R Z4751 u8 8),Z429,Z429⟩,⟨(R Z1170 u21 21),Z5962,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2139 u44 44),Z6926,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4888 u8 8),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1356 u94 94),(R Z6204 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2341,Z7108,Z2341,Z2341⟩,Z3276⟩,⟨⟨(R u80 Z814 80),Z5172,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u30 Z1514 30),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2584,Z7314,Z2584,Z2584⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5320,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2712 37),(R Z7376 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1038 u116 116),Z5606,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1892 101),Z6827,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7812 u52 52) u104 104) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z491,(R Z4788 u8 8),Z491,Z491⟩,⟨Z1206,Z6024,Z1206,Z1206⟩,⟨(R (R Z2194 u35 35) u44 44),Z6995,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z671,Z5065,Z671,Z671⟩,⟨(R u91 Z1390 91),Z6270,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R (R Z7167 u52 52) u116 116),Z2380,Z2380⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z5401,Z920,Z920⟩,⟨(R u80 Z1642 80),Z6725,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7527 u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3876,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1107,Z5715,Z1107,Z1107⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6878 u52 52) u116 116),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z541 91),(R Z4812 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1242,(R (R Z6087 u52 52) u116 116),Z1242,Z1242⟩,⟨(R u108 Z2263 108),Z7034,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3192⟩,⟨⟨Z706,Z5092,Z706,Z706⟩,⟨(R u91 Z1425 91),Z6390,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2443 47),Z7213,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z5457,Z936,Z936⟩,⟨(R Z1760 u97 97),Z6748,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2800,(R Z7644 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z382,Z4247,Z382,Z382⟩,⟨Z1134,(R Z5847 u56 56),Z1134,Z1134⟩,⟨(R u121 Z2102 121),Z6905,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4858 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6154 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7060 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u80 Z758 80),(R Z5134 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u30 Z1502 30),Z6484,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2541,(R Z7269 u104 104),Z2541,Z2541⟩,Z3413⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z990,(R Z5503 u56 56),Z990,Z990⟩,⟨(R (R Z1840 u35 35) u44 44),Z6776,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2842,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z443 65),(R Z4756 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z5974,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2145 108),Z6931,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z639,(R (R Z4899 u8 8) u56 56),Z639,Z639⟩,⟨(R u27 Z1365 27),(R (R Z6218 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),Z7115,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 Z819 80),(R Z5187 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u30 Z1518 30),(R Z6618 u104 104),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2588 u116 116),Z7319,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z825 80),Z5209,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u30 Z1524 30),(R Z6628 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2593 u116 116),Z7340,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3789,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1003,Z5508,Z1003,Z1003⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6798 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2856,Z7756,Z2856,Z2856⟩⟩,⟨⟨Z463,(R Z4765 u8 8),Z463,Z463⟩,⟨(R u85 Z1186 85),(R Z5997 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2154 108),(R (R Z6955 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z647,Z4906,Z647,Z647⟩,⟨(R u91 Z1378 91),Z6228,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,Z7135,Z2362,Z2362⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,(R Z5348 u56 56),Z896,Z896⟩,⟨(R u91 Z1597 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7392 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3839,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),Z5642,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1936 101),Z6846,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2925 57),(R Z7817 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z501,(R Z4797 u8 8),Z501,Z501⟩,⟨Z1228,Z6053,Z1228,Z1228⟩,⟨(R u108 Z2251 108),(R Z7010 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3158⟩,⟨⟨Z680,Z5073,Z680,Z680⟩,⟨(R u27 Z1397 27),Z6282,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2389 47),Z7176,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,(R Z5414 u56 56),Z925,Z925⟩,⟨(R Z1654 u94 94),Z6731,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2781,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z334,Z3891,Z334,Z334⟩,⟨(R u30 Z1112 30),(R Z5749 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z2000 101),Z6884,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z555 91),(R Z4836 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1247,Z6098,Z1247,Z1247⟩,⟨(R u108 Z2269 108),Z7041,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z722 u94 94),Z5100,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1430 91),(R Z6462 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2477 80),(R (R Z7234 u52 52) u116 116),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z964 91),(R Z5469 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u99 Z1798 99),Z6758,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2805,(R Z7661 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z391,(R Z4355 u56 56),Z391,Z391⟩,⟨Z1154,(R Z5870 u56 56),Z1154,Z1154⟩,⟨Z2122,Z6914,Z2122,Z2122⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4874 u8 8),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1307,Z6170,Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z7083,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3264⟩,⟨⟨(R u80 Z807 80),(R Z5153 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u30 Z1507 30),(R (R Z6554 u52 52) u116 116),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2560,Z7282,Z2560,Z2560⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z829 80),Z5221,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u27 Z1559 27),(R (R Z6660 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u99 Z2632 99),Z7359,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z188,Z3813,Z188,Z188⟩,⟨Z1018,Z5587,Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z6804,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2889,(R (R Z7764 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z475,(R Z4772 u8 8),Z475,Z475⟩,⟨(R u85 Z1190 85),Z6006,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2158 108),Z6972,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z660,(R Z4962 u56 56),Z660,Z660⟩,⟨(R u91 Z1382 91),Z6245,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2372,(R Z7149 u104 104),Z2372,Z2372⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5369 u56 56),Z907,Z907⟩,⟨(R u30 Z1608 30),Z6713,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7504 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5659 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1940 101),(R Z6860 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),Z7842,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z507,(R Z4802 u8 8),Z507,Z507⟩,⟨Z1234,Z6063,Z1234,Z1234⟩,⟨(R u108 Z2255 108),(R (R Z7023 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u30 Z3174 30)⟩,⟨⟨(R u30 Z690 30),Z5079,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1402 27),Z6364,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2403 47),(R (R Z7184 u52 52) u116 116),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,Z5437,Z929,Z929⟩,⟨Z1726,Z6738,Z1726,Z1726⟩,⟨Z2792,(R (R Z7553 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R Z347 u69 69),(R Z4021 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1122 85),Z5805,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6891,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2949 57)⟩,⟨⟨Z565,(R (R Z4845 u8 8) u56 56),Z565,Z565⟩,⟨Z1251,Z6124,Z1251,Z1251⟩,⟨(R u108 Z2273 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u47 Z742 47),Z5116,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1473 u21 21),(R (R Z6477 u52 52) u116 116),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2499 57),Z7251,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3749,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),Z5487,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6763,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R Z2829 u56 56),(R (R Z7674 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z406,(R Z4659 u56 56),Z406,Z406⟩,⟨Z1158,Z5958,Z1158,Z1158⟩,⟨Z2135,Z6920,Z2135,Z2135⟩,Z2998⟩,⟨⟨(R u108 Z606 108),(R (R Z4885 u8 8) u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1353,(R Z6201 u104 104),Z1353,Z1353⟩,⟨Z2332,(R (R Z7091 u52 52) u116 116),Z2332,Z2332⟩,Z3270⟩,⟨⟨(R u80 Z811 80),Z5165,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u30 Z1511 30),(R Z6605 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2573,Z7308,Z2573,Z2573⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5308 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z192,Z3818,Z192,Z192⟩,⟨Z1029,Z5596,Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),Z6823,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2907 u116 116),(R Z7805 u104 104),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z484,(R Z4782 u8 8),Z484,Z484⟩,⟨Z1201,(R (R Z6016 u52 52) u116 116),Z1201,Z1201⟩,⟨Z2162,Z6979,Z2162,Z2162⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),(R Z5053 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),(R Z6262 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,Z7160,Z2377,Z2377⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z911,Z5388,Z911,Z911⟩,⟨(R Z1631 u16 16),Z6719,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2760,Z7510,Z2760,Z2760⟩⟩,⟨⟨(R Z297 u69 69),Z3868,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5703 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6871,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2935 121)⟩,⟨⟨Z511,(R (R Z4809 u8 8) u56 56),Z511,Z511⟩,⟨Z1238,Z6078,Z1238,Z1238⟩,⟨(R u108 Z2259 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3179⟩,⟨⟨(R u80 Z701 80),Z5089,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1422 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z7209,Z2435,Z2435⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨Z933,Z5443,Z933,Z933⟩,⟨(R Z1737 u38 38),Z6745,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2796,(R (R Z7561 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R Z352 u69 69),Z4161,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1128 85),(R Z5834 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2086,Z6898,Z2086,Z2086⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4855 u8 8) u56 56),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6139 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7054,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3239⟩,⟨⟨(R u80 Z752 80),Z5125,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u85 Z1493 85),Z6481,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),Z7256,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3401⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3755,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z982 91),Z5492,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6771 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2837,(R (R Z7683 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1175 85),Z5963,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2140 u44 44),(R (R Z6928 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4890 u8 8) u56 56),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1357,Z6209,Z1357,Z1357⟩,⟨Z2342,(R Z7110 u104 104),Z2342,Z2342⟩,Z3277⟩,⟨⟨(R u80 Z815 80),(R Z5174 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u30 Z1515 30),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2585,(R (R Z7316 u52 52) u116 116),Z2585,Z2585⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z5323 u56 56),Z883,Z883⟩,⟨(R u91 Z1590 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),(R (R Z7384 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1039 u116 116),Z5607,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1895 101),(R Z6840 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z7813 u52 52) u104 104) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z492,(R Z4789 u8 8),Z492,Z492⟩,⟨(R Z1222 u8 8),Z6030,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z6997 u52 52) u116 116),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z676,Z5066,Z676,Z676⟩,⟨(R u91 Z1391 91),(R (R Z6277 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,(R (R Z7168 u52 52) u116 116),Z2381,Z2381⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z5402,Z921,Z921⟩,⟨(R u80 Z1649 80),(R (R Z6727 u52 52) u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7528,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3881,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1108,(R Z5734 u56 56),Z1108,Z1108⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6879 u52 52) u116 116),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4822 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1243,(R (R Z6088 u52 52) u116 116),Z1243,Z1243⟩,⟨(R u108 Z2264 108),Z7035,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3195⟩,⟨⟨(R u80 Z708 80),Z5093,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1426 91),Z6394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z7214,Z2449,Z2449⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z938 27),(R Z5460 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1761 u97 97),Z6750,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2801,Z7646,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z384 80),(R Z4297 u56 56),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1137,(R Z5848 u56 56),Z1137,Z1137⟩,⟨(R u121 Z2106 121),Z6907,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4862 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6156 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7064 u52 52) u116 116),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3259⟩,⟨⟨(R Z776 u111 111),Z5136,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u30 Z1503 30),Z6487,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2547,(R Z7270 u104 104),Z2547,Z2547⟩,Z3415⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z992,(R Z5504 u56 56),Z992,Z992⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6777,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2850,(R Z7745 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),(R Z4757 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,Z5981,Z1180,Z1180⟩,⟨(R u108 Z2147 108),Z6947,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z640,(R (R Z4900 u8 8) u56 56),Z640,Z640⟩,⟨(R u27 Z1367 27),(R (R Z6219 u52 52) u116 116),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2351 u38 38),Z7116,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3291⟩,⟨⟨(R u80 Z820 80),(R Z5188 u56 56),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u30 Z1519 30),(R Z6620 u104 104),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2589 u116 116),Z7333,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z826 80),Z5214,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u30 Z1525 30),(R (R Z6657 u52 52) u116 116),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2594,Z7341,Z2594,Z2594⟩⟩,⟨⟨Z172,Z3792,Z172,Z172⟩,⟨Z1006,(R Z5538 u56 56),Z1006,Z1006⟩,⟨(R u108 Z1859 108),Z6800,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2857,Z7757,Z2857,Z2857⟩⟩,⟨⟨Z466,(R Z4766 u8 8),Z466,Z466⟩,⟨(R u85 Z1187 85),(R Z5998 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2155 108),Z6956,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z650,Z4911,Z650,Z650⟩,⟨(R u91 Z1379 91),Z6229,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z7136,Z2365,Z2365⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,(R Z5359 u56 56),Z904,Z904⟩,⟨(R u91 Z1598 91),Z6702,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),(R (R Z7393 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3841,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1072 85),(R Z5648 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1937 101),Z6847,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2928 57),(R (R Z7837 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z503,(R Z4799 u8 8),Z503,Z503⟩,⟨Z1229,Z6055,Z1229,Z1229⟩,⟨(R u108 Z2252 108),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u30 Z3167 30)⟩,⟨⟨(R u30 Z681 30),Z5075,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1398 27),Z6289,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2392 47),Z7178,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z5431,Z926,Z926⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6732,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2784,(R Z7543 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z335,Z3892,Z335,Z335⟩,⟨(R u30 Z1113 30),(R Z5783 u56 56),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6885,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z557 91),(R Z4837 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1248,Z6100,Z1248,Z1248⟩,⟨(R u108 Z2270 108),Z7043,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3207 u94 94)⟩,⟨⟨Z724,Z5101,Z724,Z724⟩,⟨Z1446,(R Z6463 u104 104),Z1446,Z1446⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7235,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R Z5477 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u99 Z1799 99),(R (R Z6760 u52 52) u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2806,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z393 80),Z4363,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1155,(R Z5871 u56 56),Z1155,Z1155⟩,⟨Z2124,Z6915,Z2124,Z2124⟩,(R u121 Z2980 121)⟩,⟨⟨(R u80 Z602 80),(R Z4876 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u30 Z1324 30),Z6178,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2322 101),Z7085,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3265⟩,⟨⟨(R u80 Z808 80),Z5155,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u30 Z1508 30),(R (R Z6555 u52 52) u116 116),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2562 u52 52),(R (R Z7287 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R Z5243 u56 56),Z830,Z830⟩,⟨(R u27 Z1565 27),Z6662,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u99 Z2636 99),Z7360,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨Z189,Z3814,Z189,Z189⟩,⟨Z1021,Z5591,Z1021,Z1021⟩,⟨(R u37 Z1882 37),Z6805,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2894,(R (R Z7765 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z478,(R Z4776 u8 8),Z478,Z478⟩,⟨Z1193,(R (R Z6013 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u108 Z2159 108),(R Z6974 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3124 57)⟩,⟨⟨Z663,Z4981,Z663,Z663⟩,⟨(R u91 Z1383 91),Z6247,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R Z7150 u104 104),Z2374,Z2374⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5375,Z908,Z908⟩,⟨Z1615,Z6714,Z1615,Z1615⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7506,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5661,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1941 101),(R Z6861 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z508,(R Z4804 u8 8),Z508,Z508⟩,⟨Z1235,Z6064,Z1235,Z1235⟩,⟨(R u108 Z2256 108),Z7024,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u30 Z691 30),Z5081,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1403 27),(R Z6370 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2404 47),Z7203,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R Z5439 u56 56),Z930,Z930⟩,⟨(R Z1733 u38 38),(R Z6740 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2793,Z7554,Z2793,Z2793⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z4033 u8 8) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1124 85),(R Z5813 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6893 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2950 57)⟩,⟨⟨Z567,(R Z4847 u8 8),Z567,Z567⟩,⟨Z1252,Z6130,Z1252,Z1252⟩,⟨(R u108 Z2274 108),Z7050,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3211⟩,⟨⟨(R u47 Z744 47),Z5117,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u85 Z1487 85),(R (R Z6478 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2516 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),Z5488,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6765,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R Z2830 u56 56),Z7675,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4736 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1167,Z5960,Z1167,Z1167⟩,⟨Z2136,Z6922,Z2136,Z2136⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z607 108),(R Z4886 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1354 u94 94),(R Z6202 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2335,Z7092,Z2335,Z2335⟩,Z3271⟩,⟨⟨(R u80 Z812 80),(R Z5168 u56 56),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u30 Z1512 30),(R Z6606 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2574,Z7310,Z2574,Z2574⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z5314,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z6691 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),(R Z7374 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z193,Z3820,Z193,Z193⟩,⟨Z1032,Z5601,Z1032,Z1032⟩,⟨(R u101 Z1889 101),(R (R Z6825 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7806 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z485,(R Z4783 u8 8),Z485,Z485⟩,⟨Z1202,Z6018,Z1202,Z1202⟩,⟨Z2168,Z6980,Z2168,Z2168⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z5060,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),(R Z6264 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z7161,Z2378,Z2378⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z913,(R Z5399 u56 56),Z913,Z913⟩,⟨(R u80 Z1640 80),Z6721,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2762,(R Z7523 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,(R Z5704 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z6872,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z518 27),(R Z4810 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,(R (R Z6085 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u108 Z2260 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3186⟩,⟨⟨Z702,Z5090,Z702,Z702⟩,⟨(R u91 Z1423 91),(R (R Z6387 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2437 47),(R (R Z7211 u52 52) u116 116),(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨Z934,(R Z5450 u56 56),Z934,Z934⟩,⟨Z1755,Z6746,Z1755,Z1755⟩,⟨Z2797,(R (R Z7562 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z380,(R Z4175 u56 56),Z380,Z380⟩,⟨(R u85 Z1131 85),(R Z5839 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2093 121),Z6899,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4856 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z7056,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3246⟩,⟨⟨(R u80 Z753 80),Z5126,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1496 u94 94),Z6482,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2529 121),(R Z7266 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3403⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z985,Z5493,Z985,Z985⟩,⟨Z1818,Z6773,Z1818,Z1818⟩,⟨Z2839,(R (R Z7684 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),(R Z4753 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1176 85),Z5965,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2143 u44 44),Z6929,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z618,(R Z4892 u8 8),Z618,Z618⟩,⟨(R Z1358 u94 94),Z6210,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,Z3280⟩,⟨⟨(R u80 Z817 80),Z5177,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u30 Z1516 30),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2586,Z7317,Z2586,Z2586⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z5333,Z884,Z884⟩,⟨(R u91 Z1591 91),(R (R Z6695 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z7385,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R Z1040 u116 116),(R Z5634 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1896 101),Z6842,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z495,(R Z4792 u8 8),Z495,Z495⟩,⟨(R (R Z1224 u8 8) u56 56),Z6045,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6998,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u30 Z677 30),(R Z5069 u56 56),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1392 91),(R (R Z6278 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2385 47),(R (R Z7169 u52 52) u116 116),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z5404 u56 56),Z922,Z922⟩,⟨Z1650,Z6728,Z1650,Z1650⟩,⟨(R Z2778 u38 38),Z7529,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3887,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u30 Z1109 30),Z5736,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1974 37),(R (R Z6880 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z546 91),(R Z4828 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,Z6090,Z1244,Z1244⟩,⟨(R u108 Z2265 108),Z7036,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3196⟩,⟨⟨(R u80 Z710 80),Z5096,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1427 91),Z6395,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z7228,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z941 27),Z5461,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1762 u97 97),Z6752,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2802,(R (R Z7648 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨Z385,(R Z4299 u56 56),Z385,Z385⟩,⟨Z1140,(R Z5849 u56 56),Z1140,Z1140⟩,⟨(R u121 Z2109 121),(R Z6909 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 Z592 80),(R (R Z4864 u8 8) u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6157,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z7065,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u80 Z804 80),Z5138,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u30 Z1504 30),(R Z6538 u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2548,(R Z7271 u104 104),Z2548,Z2548⟩,Z3417⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3776,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z995,(R Z5505 u56 56),Z995,Z995⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z6778,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2853,(R Z7746 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z455,(R Z4759 u8 8),Z455,Z455⟩,⟨Z1181,Z5989,Z1181,Z1181⟩,⟨Z2148,Z6949,Z2148,Z2148⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z642,(R Z4901 u8 8),Z642,Z642⟩,⟨(R u27 Z1368 27),Z6222,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2353 u38 38),(R Z7129 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3292⟩,⟨⟨(R u80 Z822 80),(R Z5189 u56 56),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u30 Z1520 30),(R Z6622 u104 104),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2590 u116 116),(R Z7335 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38145 ok38145)
