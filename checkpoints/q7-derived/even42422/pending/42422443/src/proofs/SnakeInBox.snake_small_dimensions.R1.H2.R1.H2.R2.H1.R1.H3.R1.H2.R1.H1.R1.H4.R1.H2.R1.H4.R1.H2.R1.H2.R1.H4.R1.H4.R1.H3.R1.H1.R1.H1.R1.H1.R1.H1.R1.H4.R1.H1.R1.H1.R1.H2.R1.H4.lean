import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 1026919682362589316) (lf 136355549610104) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 15906611405) (lf 720652911562194956) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090799) (lf 140753058660456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 139648580960286) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1153019920293822476) (lf 61026184060943) (lf 61026184060943)) (node (lf 51133398294557) (lf 8781370833098833657870) (lf 51133398294557) (lf 51133398294557)) (lf 2023543)) (node (node (lf 18143619768341) (lf 16107864148) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564851) (lf 999906881429028932) (lf 1564851) (lf 1564851)) (node (lf 141302345490653) (lf 122055723565076) (lf 141302345490653) (lf 141302345490653)) (lf 140203773386943)) (node (node (lf 14966595743) (lf 9371909845535072895004) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 81372987424776) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659625) (lf 1071953475720052784) (lf 128108608659625) (lf 128108608659625)) (lf 3375385))) (node (node (node (lf 89070240841860) (lf 3375481) (lf 89070240841860) (lf 89070240841860)) (node (lf 1384489) (lf 98416223772692) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 8117450174931155845132) (lf 14430150867) (lf 14430150867)) (lf 132507192074417)) (node (node (lf 1216014783430770703) (lf 105564659515436) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071953480082833550) (lf 1044933529370951694) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890928797) (lf 9530114062) (lf 123709890928797) (lf 123709890928797)) (lf 1153058410315284712)) (node (node (lf 828746454143238280) (lf 16644964472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639513) (lf 140746078945331) (lf 8120639513) (lf 8120639513)) (node (lf 1053968771944571042) (lf 96767761055776) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926620958785)) (node (node (lf 53328528793625) (lf 131954818482216) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 8781532959386884407304) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 999906875724660804) (lf 1925227) (lf 1925227)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 1134990677303123992) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 16577003528) (lf 15637749897) (lf 15637749897)) (node (lf 134705007206597) (lf 129751768203276) (lf 134705007206597) (lf 134705007206597)) (lf 2056437)) (node (node (lf 83418980732527781374738436) (lf 136351119769646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 1044916485397217300) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364451359) (lf 8560289127390813863950) (lf 69825364451359) (lf 69825364451359)) (lf 17114816699)) (node (node (lf 119859250970770) (lf 7895918118056491204636) (lf 119859250970770) (lf 119859250970770)) (node (lf 4362559541) (lf 15973376110) (lf 4362559541) (lf 4362559541)) (node (lf 134706081112293) (lf 1153009474127659040) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506747171700960)) (node (node (lf 123705863938201) (lf 9150593961442522431532) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747322053) (lf 8781641045777941495816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639370194860933164) (lf 9445732872617296904260) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195211))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (node (lf 368653) (lf 1112485874379390988) (lf 368653) (lf 368653)) (node (lf 6376087635) (lf 9445795892225754628108) (lf 6376087635) (lf 6376087635)) (lf 8121131093)) (node (node (lf 7822230218758660702340) (lf 138550948364346) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417811) (lf 96762392371248) (lf 417811) (lf 417811)) (node (lf 1008928926708973726) (lf 8117360107336654782484) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1153060609606975724)) (node (node (lf 14832345237) (lf 6862999529118679597084) (lf 14832345237) (lf 14832345237)) (node (lf 3557138461) (lf 630578719991365640) (lf 3557138461) (lf 3557138461)) (node (lf 15638257891) (lf 8781695102167609573408) (lf 15638257891) (lf 15638257891)) (lf 3326217)) (node (node (lf 15369314467) (lf 1080969476167958586) (lf 15369314467) (lf 15369314467)) (node (lf 15638012101) (lf 8190993956846249820172) (lf 15638012101) (lf 15638012101)) (node (lf 130307497500845) (lf 1153043558988234832) (lf 130307497500845) (lf 130307497500845)) (lf 3293533)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 1135039062526099552) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 8560009903114404757516) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 8560289170271767347292) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1206988891270258692) (lf 102265856147496) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026049777679) (lf 806241099852414990) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701)) (lf 2040055)) (node (node (lf 31338296188949) (lf 125359358771296) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564823) (lf 655411) (lf 1564823) (lf 1564823)) (node (lf 140752589668572) (lf 8191345242015231868948) (lf 140752589668572) (lf 140752589668572)) (lf 9445881518900173848766)) (node (node (lf 122608365609119) (lf 8486529180390187106332) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 8781316786604770230280) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388489) (lf 129754184122416) (lf 132506789388489) (lf 132506789388489)) (lf 3326241))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786848227366) (lf 806222407751811080) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14430134419) (lf 8781532961585907662860) (lf 14430134419) (lf 14430134419)) (lf 141303419347121)) (node (node (lf 95668115988614) (lf 125355869110316) (lf 95668115988614) (lf 95668115988614)) (node (lf 1450033) (lf 1071955127135223822) (lf 1450033) (lf 1450033)) (node (lf 139103053652125) (lf 1071934784022380558) (lf 139103053652125) (lf 139103053652125)) (lf 1153058410315186360)) (node (node (lf 12550660253) (lf 139654620758136) (lf 12550660253) (lf 12550660253)) (node (lf 16711622837) (lf 14765416540) (lf 16711622837) (lf 16711622837)) (node (lf 64328745918533) (lf 8707655924293503942688) (lf 64328745918533) (lf 64328745918533)) (lf 141304359002305)) (node (node (lf 10625612834976808796184) (lf 6862999537914772619308) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197630113) (lf 999873890375827464) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960547) (lf 1153029265336959044) (lf 7449960547) (lf 7449960547)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 999897532694511624) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269653364932) (lf 8560280119092047478796) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056439)) (node (node (lf 83418980840616371656237060) (lf 13423247412) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607917) (lf 1071938083161489428) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 8781695092272004923406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2072701)) (node (node (lf 51129505521685) (lf 8412471988117571960860) (lf 51129505521685) (lf 51129505521685)) (node (lf 3959857197) (lf 999920075568562268) (lf 3959857197) (lf 3959857197)) (node (lf 16443580645) (lf 129753110380576) (lf 16443580645) (lf 16443580645)) (lf 9482770504547611443392)) (node (node (lf 1008894837821505688) (lf 1080969475362652206) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 954875284611965060) (lf 9445732839631948070920) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 132507057873125) (lf 14764703824) (lf 132507057873125) (lf 132507057873125)) (lf 3178833))) (node (node (node (lf 1188972293469052934) (lf 116558702215196) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315267629) (lf 12013633548) (lf 7315267629) (lf 7315267629)) (node (lf 14832853203) (lf 81373390077966) (lf 14832853203) (lf 14832853203)) (lf 7852564565)) (node (node (lf 5838725143) (lf 126456722931776) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 12013928496) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 882786896194338836) (lf 1843297) (lf 1843297)) (lf 1153060609204256988)) (node (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900732827557789724) (lf 8707493781512778776584) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16040911075) (lf 882802289357127728) (lf 16040911075) (lf 16040911075)) (lf 3260685)) (node (node (lf 12148121769) (lf 1080987068756918336) (lf 12148121769) (lf 12148121769)) (node (lf 127556839309448) (lf 5903624713299868942348) (lf 127556839309448) (lf 127556839309448)) (node (lf 8855504637150434525356) (lf 1153052355081388112) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 9372081019704308629600) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 792710505600253964) (lf 6375989263) (lf 6375989263)) (node (lf 1080995317913796782) (lf 8781695135152958406748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112160656171140) (lf 125355600674856) (lf 112160656171140) (lf 112160656171140)) (node (lf 131403519221927) (lf 9529876494) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492372788973043740) (lf 8707655914397899292686) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2039929)) (node (node (lf 88520954929289) (lf 138553498501216) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 120952453726259) (lf 2023575) (lf 2023575)) (node (lf 140752589652128) (lf 8560289130689348747284) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841377)) (node (node (lf 14966579343) (lf 1144046257217454108) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 8707583853505326350344) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 8560280138883256778800) (lf 136905372803273) (lf 136905372803273)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 720650710592782344) (lf 97318121824393) (lf 97318121824393)) (node (lf 51132995625029) (lf 999876089399083020) (lf 51132995625029) (lf 51132995625029)) (lf 1153054011731837104)) (node (node (lf 14161191059) (lf 98967723868206) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 882803943187972116) (lf 35737416605737) (lf 35737416605737)) (node (lf 9298167940976811278492) (lf 127552879132686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523833435)) (node (node (lf 14698373277) (lf 1080956279746527256) (lf 14698373277) (lf 14698373277)) (node (lf 12416524441) (lf 16577708126) (lf 12416524441) (lf 12416524441)) (node (lf 13134604255219359170628) (lf 8117450185926272122912) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304224751809)) (node (node (lf 10625756967207516209176) (lf 7084387488397454164012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1153027620231053472) (lf 122054918258696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906726115) (lf 129755526299716) (lf 15906726115) (lf 15906726115)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 13423018008) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966160048162) (lf 1071931485487259656) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1098999269653250196) (lf 8560289126291302236172) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056403)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328744) (lf 12013797408) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123710025195679) (lf 6493974571253223391252) (lf 123710025195679) (lf 123710025195679)) (lf 8389501021)) (node (node (lf 1946329101) (lf 6862963500321660567580) (lf 1946329101) (lf 1946329101)) (node (lf 8389091373) (lf 1062971569863491678) (lf 8389091373) (lf 8389091373)) (node (lf 15906676933) (lf 8560280130087163756576) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 1008911880453062808) (lf 8264979113515059462196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15503909065) (lf 9445804897225986129928) (lf 15503909065) (lf 15503909065)) (node (lf 139104396091621) (lf 15972810832) (lf 139104396091621) (lf 139104396091621)) (lf 3293521))) (node (node (node (lf 110512261111941) (lf 16107405340) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906250925) (lf 1112510063635562508) (lf 15906250925) (lf 15906250925)) (node (lf 16846151899) (lf 8707529813608332689422) (lf 16846151899) (lf 16846151899)) (lf 16712114357)) (node (node (lf 14429659287) (lf 139650862661696) (lf 14429659287) (lf 14429659287)) (node (lf 16443154581) (lf 990888683031461936) (lf 16443154581) (lf 16443154581)) (node (lf 70925010329681) (lf 8707745989688981749780) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634747966)) (node (node (lf 18144022421519) (lf 8265006121918684200988) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523358271) (lf 5903597689503081414664) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 8560172052492199690288) (lf 66527500755045) (lf 66527500755045)) (lf 3211535)) (node (node (lf 15369412777) (lf 1117024661869101120) (lf 15369412777) (lf 15369412777)) (node (lf 1486246157188972610) (lf 81373255860236) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1144046262183510118) (lf 15503515811) (lf 15503515811)) (node (lf 22549241934) (lf 8707655913298387664908) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107241) (lf 9445795937305731367006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 138549740404776) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 990890333842407438) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733455517) (lf 8117450176030667472910) (lf 121510733455517) (lf 121510733455517)) (lf 13872496543863466164280)) (node (node (lf 101715631349897) (lf 138553766936676) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 127555362160720) (lf 8120639541) (lf 8120639541)) (node (lf 15369789603) (lf 9445777882225291624468) (lf 15369789603) (lf 15369789603)) (lf 70927023611969)) (node (node (lf 8191210140627843072142) (lf 1144046257351671838) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8657575969) (lf 8707655911099364409352) (lf 8657575969) (lf 8657575969)) (node (lf 8855486620552901755048) (lf 8781650074967428808752) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440943))) (node (node (node (lf 10000375941) (lf 3309953) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 98415418146824) (lf 11879653513) (lf 11879653513)) (node (lf 12544308438262509879316) (lf 1152998479011381260) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 974947)) (node (node (lf 46730922074131) (lf 123156980039726) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318524526761) (lf 12013699092) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690034719) (lf 8191345238716696985614) (lf 53332690034719) (lf 53332690034719)) (lf 16980599003)) (node (node (lf 102265185861778) (lf 1080969473886257176) (lf 102265185861778) (lf 102265185861778)) (node (lf 516155) (lf 15839158380) (lf 516155) (lf 516155)) (node (lf 15638241507) (lf 990879885126402080) (lf 15638241507) (lf 15638241507)) (lf 141303956250849)) (node (node (lf 106113677910169) (lf 1008916279237279788) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221260487139394) (lf 140746616209416) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1126030764565946594) (lf 8781641078763290329156) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260741))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 806225706555179020) (lf 1417261) (lf 1417261)) (node (lf 14967038103) (lf 8707908114877520871436) (lf 14967038103) (lf 14967038103)) (lf 1728691)) (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 999897534305124384) (lf 1466419) (lf 1466419)) (node (lf 140202699612375) (lf 8707583860102396117012) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719085)) (node (node (lf 10805813397) (lf 8486276978811053899804) (lf 10805813397) (lf 10805813397)) (node (lf 8389140533) (lf 5239505895649074839560) (lf 8389140533) (lf 8389140533)) (node (lf 13208400242012188368994) (lf 8560289137286418513952) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3178761)) (node (node (lf 1368227) (lf 9298023803242437673012) (lf 1368227) (lf 1368227)) (node (lf 14362935430) (lf 7231763265011608305676) (lf 14362935430) (lf 14362935430)) (node (lf 139104396091565) (lf 1071977664975962192) (lf 139104396091565) (lf 139104396091565)) (lf 3490139))) (node (node (node (lf 900812293645844612) (lf 102265185058846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 1044933529236733964) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 87970459942926) (lf 1810525) (lf 1810525)) (lf 16443547861)) (node (node (lf 14429708439) (lf 16644636792) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1071955129416925232) (lf 1564857) (lf 1564857)) (node (lf 53332555735073) (lf 1044916484390387732) (lf 53332555735073) (lf 53332555735073)) (lf 141304358887615)) (node (node (lf 10551960982613844549654) (lf 1135017067730141212) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341871) (lf 8190993954647226564616) (lf 8523341871) (lf 8523341871)) (node (lf 1621353597059760168) (lf 990888681219424304) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195157)) (node (node (lf 15369412741) (lf 131956429357152) (lf 15369412741) (lf 15369412741)) (node (lf 15705260236) (lf 8707529812508821061644) (lf 15705260236) (lf 15705260236)) (node (lf 13503584176538449985582) (lf 130856782774366) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1026919682631024772) (lf 1080989269927690336) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14832738445) (lf 87970325725196) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 130857722298476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147336437276676) (lf 94569274638376) (lf 147336437276676) (lf 147336437276676)) (node (lf 3154436111) (lf 1153057303689166860) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057749) (lf 9445453619753585475598) (lf 68725987057749) (lf 68725987057749)) (lf 991351)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466535) (lf 1044942877702815812) (lf 1466535) (lf 1466535)) (node (lf 123710025212065) (lf 127553281785876) (lf 123710025212065) (lf 123710025212065)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 1080987066340999196) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 8117233999950018412552) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404873) (lf 120958090969136) (lf 132506789404873) (lf 132506789404873)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 12013461584) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 8191237151226128269324) (lf 14698586323) (lf 14698586323)) (lf 141303419363505)) (node (node (lf 10604372102) (lf 13423181868) (lf 10604372102) (lf 10604372102)) (node (lf 1071961176731410574) (lf 1044913186862333966) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218701) (lf 990869989521752078) (lf 139103322218701) (lf 139103322218701)) (lf 9445854497302812360888)) (node (node (lf 828750302635278472) (lf 16913399932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 140746079264848) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8117360113933724549152) (lf 1876069) (lf 1876069)) (lf 14167680482238421270592)) (node (node (lf 53328528777241) (lf 1080989266169593896) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 9445615746041636225032) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449976939) (lf 1044942872669454404) (lf 7449976939) (lf 7449976939)) (lf 3309873))) (node (node (node (lf 1613957) (lf 131955757334595) (lf 1613957) (lf 1613957)) (node (lf 101716705222793) (lf 990866690986631176) (lf 101716705222793) (lf 101716705222793)) (node (lf 121510330671253) (lf 130851279847436) (lf 121510330671253) (lf 121510330671253)) (lf 2007267)) (node (node (lf 83418980840616371656237074) (lf 138550143057966) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132504104607919) (lf 1062947928283119636) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364418591) (lf 8707863079980758712334) (lf 69825364418591) (lf 69825364418591)) (lf 16846250171)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 4362559533) (lf 15972884590) (lf 4362559533) (lf 4362559533)) (node (lf 130307766132933) (lf 120957017227296) (lf 130307766132933) (lf 130307766132933)) (lf 9482770506747171700928)) (node (node (lf 123708011454621) (lf 9298167914032467279916) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 9445723832432693313544) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441399517228) (lf 9445777908613570691140) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3260747))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (node (lf 892973) (lf 882803942651101196) (lf 892973) (lf 892973)) (node (lf 8255168603) (lf 9445804899425009385484) (lf 8255168603) (lf 8255168603)) (lf 8121131061)) (node (node (lf 7822230220957683957892) (lf 139650460008506) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 98418102501424) (lf 1482931) (lf 1482931)) (node (lf 1144037465621479582) (lf 8191147083631627206676) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1153060609606975708)) (node (node (lf 14832345229) (lf 7084360458003596869660) (lf 14832345229) (lf 14832345229)) (node (lf 8389042221) (lf 76974940848136) (lf 8389042221) (lf 8389042221)) (node (lf 16040927463) (lf 9445777888822361391136) (lf 16040927463) (lf 16040927463)) (lf 3178765)) (node (node (lf 12148121763) (lf 9298023806540972556346) (lf 12148121763) (lf 12148121763)) (node (lf 13490495625) (lf 8559928838321111941132) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 1062977062656868432) (lf 139104127393965) (lf 139104127393965)) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3162479) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1144046261780856928) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 8707583855704349605900) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8707863122861712195676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 105564391079976) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585039) (lf 1112485874513608718) (lf 61027123585039) (lf 61027123585039)) (node (lf 12839492374438441861204) (lf 8117360104038119899150) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2089207)) (node (node (lf 10330428900450345598996) (lf 126458870415456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023615) (lf 1466448) (lf 2023615) (lf 2023615)) (node (lf 123709958095008) (lf 8560280123490093989908) (lf 123709958095008) (lf 123709958095008)) (lf 9408965512754617893054)) (node (node (lf 10671546511) (lf 1080989265364287516) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 720650712538939400) (lf 12819226783) (lf 12819226783)) (node (lf 132506789388457) (lf 130853695766576) (lf 132506789388457) (lf 132506789388457)) (lf 3375401))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 11879653543) (lf 1112467182413004808) (lf 11879653543) (lf 11879653543)) (node (lf 14698569875) (lf 9445615748240659480588) (lf 14698569875) (lf 14698569875)) (lf 141303419314353)) (node (node (lf 1204243) (lf 16107536428) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 1153057303823384590) (lf 26941189365801) (lf 26941189365801)) (node (lf 9298167940976811344076) (lf 1152999578523009038) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8523849851)) (node (node (lf 14698143901) (lf 139654889193596) (lf 14698143901) (lf 14698143901)) (node (lf 12953526441) (lf 14764925020) (lf 12953526441) (lf 12953526441)) (node (lf 107598678076773038304280644) (lf 8781442900588476366880) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358969537)) (node (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 869299194036617376) (lf 1071931485487497224) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8255299691) (lf 120959433146436) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 94568200896536) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 1044933528968298504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 990909030104334484) (lf 8707854071681992327180) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023635)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 792721503333777440) (lf 132504104607913) (lf 132504104607913)) (node (lf 105785658228184424664121374) (lf 9445777878926756741134) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889492573)) (node (node (lf 2214830093) (lf 1080956280014962716) (lf 2214830093) (lf 2214830093)) (node (lf 3959857181) (lf 1071977669606621276) (lf 3959857181) (lf 3959857181)) (node (lf 15638241477) (lf 130852622024736) (lf 15638241477) (lf 15638241477)) (lf 9482761497348356702400)) (node (node (lf 8265006124671624773784) (lf 1080980470479093806) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026932878649892996) (lf 8707908112678497615880) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139104396091627) (lf 14898937936) (lf 139104396091627) (lf 139104396091627)) (lf 3211601))) (node (node (node (lf 1188972293469052932) (lf 117658213859356) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 9396215820) (lf 59926672416781) (lf 59926672416781)) (node (lf 16846135515) (lf 8117234003248553295886) (lf 16846135515) (lf 16846135515)) (lf 16980582645)) (node (node (lf 10268893331) (lf 16107700288) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 11812134960) (lf 1482805) (lf 1482805)) (node (lf 53332690051153) (lf 107762072190996) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 121506572181645) (lf 9150422815860589019164) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900736126092673052) (lf 8781280757807751200776) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16040911015) (lf 107763951239216) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 11611218053) (lf 9150593972437638709312) (lf 11611218053) (lf 11611218053)) (node (lf 745551) (lf 6493920523659648335884) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 122060555403356) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766215) (lf 1080990369707769956) (lf 11342766215) (lf 11342766215)) (node (lf 7449731087) (lf 96766418878476) (lf 7449731087) (lf 7449731087)) (node (lf 1144046262788374702) (lf 9445777921807710224476) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112161729912964) (lf 126455112319016) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015240155279) (lf 12013649934) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441811996) (lf 8781442890692871716878) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 13872528070710259515496)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361316282518) (lf 120958292295760) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6913040483) (lf 8707863083279293595668) (lf 6913040483) (lf 6913040483)) (lf 70927023841345)) (node (node (lf 14966841503) (lf 9298275991627431346204) (lf 14966841503) (lf 14966841503)) (node (lf 4362543137) (lf 8781370829800298774536) (lf 4362543137) (lf 4362543137)) (node (lf 132506789159081) (lf 8781641067768174051376) (lf 132506789159081) (lf 132506789159081)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 806241099449761800) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734814781461) (lf 1044912086343876620) (lf 46734814781461) (lf 46734814781461)) (lf 1153054011731804336)) (node (node (lf 1237139) (lf 102266258800686) (lf 1237139) (lf 1237139)) (node (lf 1369121227842879528) (lf 98416223453204) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9298154428528259072156) (lf 129751902421006) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8523833403)) (node (node (lf 12550660243) (lf 900814493674995736) (lf 12550660243) (lf 12550660243)) (node (lf 16711622825) (lf 15570722920) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418583777348) (lf 8191237162221244547104) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304224686305)) (node (node (lf 88521357631641) (lf 9297996777246626889772) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027619828400288) (lf 127552476479496) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16846266603) (lf 130855037943876) (lf 16846266603) (lf 16846266603)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965370924) (lf 1071955126732570632) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1761367) (lf 8707863078881247084556) (lf 1761367) (lf 1761367)) (lf 2056371)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880044) (lf 990879885126164512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202833862871) (lf 87970862596116) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768237)) (node (node (lf 51129237020685) (lf 7084324429206577840156) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389091357) (lf 1153049056546455603) (lf 8389091357) (lf 8389091357)) (node (lf 16443547845) (lf 8707854082677108604960) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 1335331) (lf 9297996781644673400884) (lf 1335331) (lf 1335331)) (node (lf 15503794311) (lf 5460875833932270125068) (lf 15503794311) (lf 15503794311)) (node (lf 132507057823949) (lf 17180917840) (lf 132507057823949) (lf 132507057823949)) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 999897532962947084) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827035) (lf 8781316789903305113614) (lf 1827035) (lf 1827035)) (lf 16980549861)) (node (node (lf 10671546515) (lf 15034024032) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319124) (lf 1112510066051481648) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332689952801) (lf 9445615752638705991700) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634616894)) (node (node (lf 34636831121423) (lf 9150449837458353291292) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341791) (lf 639585919246123016) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 8707746005082144538672) (lf 57731273498665) (lf 57731273498665)) (lf 3244303)) (node (node (lf 15369314437) (lf 1135039060378615872) (lf 15369314437) (lf 15369314437)) (node (lf 1794253) (lf 8117234002149041668108) (lf 1794253) (lf 1794253)) (node (lf 69826438324271) (lf 140752253354076) (lf 69826438324271) (lf 69826438324271)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 1135043461646352504) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 8781442889593360089100) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 9445804944504986124382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1215997190170861574) (lf 95669054717996) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131404458745999) (lf 999897533097164814) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766813) (lf 8191237152325639897102) (lf 139103053766813) (lf 139103053766813)) (lf 141303956283625)) (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 129754385449040) (lf 4362543145) (lf 4362543145)) (node (lf 15772475619) (lf 8781713109969049321492) (lf 15772475619) (lf 15772475619)) (lf 70926889590881)) (node (node (lf 1318945) (lf 8264916056523206393896) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 107761266884616) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150634525732254580904) (lf 8781713125362212110384) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178801))) (node (node (node (lf 1155205) (lf 10201096216) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 135798813491208) (lf 15637815465) (lf 15637815465)) (node (lf 121510330785989) (lf 120955675049996) (lf 121510330785989) (lf 121510330785989)) (lf 974931)) (node (node (lf 46731190542357) (lf 125356003328046) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 9933086740) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701911) (lf 8560280120191559106574) (lf 69825498701911) (lf 69825498701911)) (lf 16980598971)) (node (node (lf 119857371906194) (lf 9371810764144247308312) (lf 119857371906194) (lf 119857371906194)) (node (lf 1007675) (lf 15838666860) (lf 1007675) (lf 1007675)) (node (lf 130307497681093) (lf 999887084515360800) (lf 130307497681093) (lf 130307497681093)) (lf 141303956250817)) (node (node (lf 123705863954585) (lf 9298113870836938735660) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459212463387459588) (lf 8191345235418162102280) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 9445723865418042146884) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (node (lf 401453) (lf 1112477078286237708) (lf 401453) (lf 401453)) (node (lf 1108007568553951382) (lf 8781695091172493295628) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 125356808634426) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 1071944679626792992) (lf 434227) (lf 434227)) (node (lf 122610245099679) (lf 8781370836397368541204) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719069)) (node (node (lf 10805813389) (lf 1080958479038251036) (lf 10805813389) (lf 10805813389)) (node (lf 4362444829) (lf 5460866824533992112136) (lf 4362444829) (lf 4362444829)) (node (lf 108203214782563847118798886) (lf 8707863089876363362336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 1859747) (lf 1008916279774150708) (lf 1859747) (lf 1859747)) (node (lf 15436677254) (lf 639588118269378572) (lf 15436677254) (lf 15436677254)) (node (lf 132507057627309) (lf 1153042459476590672) (lf 132507057627309) (lf 132507057627309)) (lf 3178845))) (node (node (node (lf 7379454317793297612932) (lf 117658348077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 1062947927746248716) (lf 3288719375) (lf 3288719375)) (node (lf 53332555817045) (lf 8117288046444081840142) (lf 53332555817045) (lf 53332555817045)) (lf 16443547829)) (node (node (lf 14429642887) (lf 16913072252) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 107764152664132) (lf 1515687) (lf 1515687)) (node (lf 70925010313249) (lf 1071938082557263892) (lf 70925010313249) (lf 70925010313249)) (lf 141304358756543)) (node (node (lf 10805829783) (lf 8412670146501176623132) (lf 10805829783) (lf 10805829783)) (node (lf 8523341855) (lf 8707502788712033533960) (lf 8523341855) (lf 8523341855)) (node (lf 1621361843598311464) (lf 999895880608383024) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3227925)) (node (node (lf 810742502202294404) (lf 1135030264822464608) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 14832738501) (lf 8781316788803793485836) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538181550126) (lf 140752387571806) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 1026919682631073924) (lf 1080990369439334496) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 15906480269) (lf 8117288045344570212364) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 140753327095916) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147337511018500) (lf 95668786282536) (lf 147337511018500) (lf 147337511018500)) (node (lf 4228243471) (lf 806225706689396750) (lf 4228243471) (lf 4228243471)) (node (lf 53332555767837) (lf 7231916388498450808846) (lf 53332555767837) (lf 53332555767837)) (lf 1040503)) (node (node (lf 18143619768329) (lf 123159664394326) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 1062957276212330564) (lf 1466519) (lf 1466519)) (node (lf 141302345490593) (lf 129752305074196) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099734106302)) (node (node (lf 105014166282383) (lf 9150593952646429409308) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 8191020976244990836744) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 122057602613296) (lf 132506789404841) (lf 132506789404841)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 135804450734131) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916691) (lf 8560172032700990390284) (lf 14295916691) (lf 14295916691)) (lf 141303419347177)) (node (node (lf 11678113926) (lf 116559775957036) (lf 11678113926) (lf 11678113926)) (node (lf 8781505959783715618958) (lf 1112516660839645198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103322218653) (lf 1044913185855504398) (lf 139103322218653) (lf 139103322218653)) (lf 1153058410315284664)) (node (node (lf 828750302635262088) (lf 17047617662) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622761) (lf 140754065293392) (lf 12416622761) (lf 12416622761)) (node (lf 59930162520133) (lf 8191147090228696973344) (lf 59930162520133) (lf 59930162520133)) (lf 141304359002361)) (node (node (lf 53330676293661) (lf 1080990365681238056) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 9127460872) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255283307) (lf 1062957271447371844) (lf 8255283307) (lf 8255283307)) (lf 3326257))) (node (node (node (lf 1105927) (lf 131956428505155) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 990890333439754248) (lf 128105521225897) (lf 128105521225897)) (node (lf 134705007206549) (lf 140746884644876) (lf 134705007206549) (lf 134705007206549)) (lf 2007251)) (node (node (lf 83418980840614172431630340) (lf 102266661453876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766697) (lf 1112518860265586708) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364353055) (lf 8781650056275731136526) (lf 69825364353055) (lf 69825364353055)) (lf 16846119099)) (node (node (lf 18143888187405) (lf 9371657643955939688476) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362559517) (lf 16577839214) (lf 4362559517) (lf 4362559517)) (node (lf 15906709733) (lf 122056528871456) (lf 15906709733) (lf 15906709733)) (lf 9482770506747171569856)) (node (node (lf 123708011454617) (lf 1117024660526923820) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 8707863076682223829000) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788191944845590572) (lf 8781713136357328388164) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515))) (node (node (node (lf 1188963496369373188) (lf 105563585773596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315234829) (lf 98415686582284) (lf 7315234829) (lf 7315234829)) (node (lf 12765696389844770185298) (lf 5903624714399380570126) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 8389566565)) (node (node (lf 7822230220957885309060) (lf 13423345728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532083) (lf 96765009854512) (lf 1532083) (lf 1532083)) (node (lf 1144037465621446814) (lf 8560081965106489327636) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1153060609606910172)) (node (node (lf 88521223348365) (lf 1080962877084827676) (lf 88521223348365) (lf 88521223348365)) (node (lf 8388976669) (lf 8117197971152999383048) (lf 8388976669) (lf 8388976669)) (node (lf 131407277777063) (lf 8781713116566119088160) (lf 131407277777063) (lf 131407277777063)) (lf 3195149)) (node (node (lf 15369347235) (lf 9298167921729048674362) (lf 15369347235) (lf 15369347235)) (node (lf 15638012041) (lf 8707502790911056789516) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167116) (lf 1153049056546455632) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 9298276029010826690656) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 9445453618654073847820) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 8781650099156684619868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 13423149096) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 882803942785318926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839366271999406669852) (lf 8191147080333092323342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2023655)) (node (node (lf 88520954929301) (lf 16107962464) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 974928) (lf 1368215) (lf 1368215)) (node (lf 1153045214564941984) (lf 8707854076080038838292) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 14966579351) (lf 1117024659453181980) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 87970057289736) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899593) (lf 140749300564016) (lf 136904835899593) (lf 136904835899593)) (lf 3408169))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 666607515064238088) (lf 11342766217) (lf 11342766217)) (node (lf 981902380739747986) (lf 9395896332) (lf 981902380739747986) (lf 981902380739747986)) (lf 1153054011731837160)) (node (node (lf 10134659219) (lf 136350985551916) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 792714901700608020) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265136760400524181660) (lf 120955809267726) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8389615707)) (node (node (lf 12550643859) (lf 7084252369413516525592) (lf 12550643859) (lf 12550643859)) (node (lf 12953526425) (lf 14898937907) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418583777378) (lf 882793493264105504) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304358904001)) (node (node (lf 10625756967207516225564) (lf 8264952087519248678956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027620231119024) (lf 1152996279988125704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 909419) (lf 122058944790596) (lf 909419) (lf 909419)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 95667712540696) (lf 1543626759) (lf 1543626759)) (node (lf 3959808045) (lf 1112516660436992008) (lf 3959808045) (lf 3959808045)) (node (lf 1098999269653364884) (lf 8781641047976964751372) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023603)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 882803943993278496) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105785658228184424395685918) (lf 8781713106670514438158) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8658067565)) (node (node (lf 51129505521677) (lf 9297915703657241051164) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389091381) (lf 1044957171353976926) (lf 8389091381) (lf 8389091381)) (node (lf 134706081079493) (lf 140748226822176) (lf 134706081079493) (lf 134706081079493)) (lf 3162371)) (node (node (lf 1008911880453079196) (lf 1144046258425413678) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276696404100) (lf 9445777875628221857800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127639781) (lf 15570108496) (lf 139104127639781) (lf 139104127639781)) (lf 3244369))) (node (node (node (lf 110511187370119) (lf 123155772080156) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234829) (lf 16577036300) (lf 7315234829) (lf 7315234829)) (node (lf 1810651) (lf 8191020979543525720078) (lf 1810651) (lf 1810651)) (lf 16712114405)) (node (node (lf 10671562903) (lf 136352327729216) (lf 10671562903) (lf 10671562903)) (node (lf 3825639445) (lf 16577331248) (lf 3825639445) (lf 3825639445)) (node (lf 70925010329693) (lf 8117450179329202356244) (lf 70925010329693) (lf 70925010329693)) (lf 70927023825007)) (node (node (lf 990879889489035404) (lf 9297996768450533867548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 9445363544462503018504) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 8117450194722365145136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221)) (node (node (lf 15369347241) (lf 9298167925027583557696) (lf 15369347241) (lf 15369347241)) (node (lf 876623) (lf 7231790286609372577804) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 127558113624156) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1117024664285020260) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580942) (lf 8191147079233580695564) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144046262788341934) (lf 8707908159957497610334) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112161730035853) (lf 16107503656) (lf 112161730035853) (lf 112161730035853)) (node (lf 131404458762415) (lf 9530433550) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890978005) (lf 882783597659455502) (lf 123709890978005) (lf 123709890978005)) (lf 113643749955258445950943288)) (node (node (lf 101715631349909) (lf 126459138850916) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515577) (lf 120954265763920) (lf 1515577) (lf 1515577)) (node (lf 15504023779) (lf 8781650059574266019860) (lf 15504023779) (lf 15504023779)) (lf 70927023808609)) (node (node (lf 122606218043535) (lf 9372062967922403770396) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362477601) (lf 96766150443016) (lf 4362477601) (lf 4362477601)) (node (lf 136904835670185) (lf 8560289146082511536176) (lf 136904835670185) (lf 136904835670185)) (lf 3309867))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 882803942382665736) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 1062926485121794060) (lf 51132995510293) (lf 51132995510293)) (lf 1153054011597586608)) (node (node (lf 1728659) (lf 105564793733166) (lf 1728659) (lf 1728659)) (node (lf 1369129474381430828) (lf 81371847065620) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9298167940976408625308) (lf 130851414065166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114833147)) (node (node (lf 14698143891) (lf 7822194189957278826520) (lf 14698143891) (lf 14698143891)) (node (lf 16711622809) (lf 16577790056) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132963) (lf 8781532972581023940640) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686273)) (node (node (lf 106113677910173) (lf 8265006130714777223212) (lf 106113677910173) (lf 106113677910173)) (node (lf 565315) (lf 129751499767816) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 140750642741316) (lf 16040943843) (lf 16040943843)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965354530) (lf 1071931486091722760) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14967038163) (lf 8781650055176219508748) (lf 14967038163) (lf 14967038163)) (lf 1859795)) (node (node (lf 99516071190661) (lf 13423296570) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564880040) (lf 990879886938439712) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123710025162911) (lf 8117288049742616723476) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768221)) (node (node (lf 6241361941) (lf 900814493943431196) (lf 6241361941) (lf 6241361941)) (node (lf 4362510381) (lf 1153049056546578536) (lf 4362510381) (lf 4362510381)) (node (lf 9003074085041039229124) (lf 8781641058972081029152) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326211)) (node (node (lf 319523) (lf 8265006135112823734324) (lf 319523) (lf 319523)) (node (lf 15503908999) (lf 5903597691702104670220) (lf 15503908999) (lf 15503908999)) (node (lf 132507057823917) (lf 999920069864292432) (lf 132507057823917) (lf 132507057823917)) (lf 3375445))) (node (node (node (lf 756688309476966532) (lf 138548935098396) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218125) (lf 1112511163147206668) (lf 15906218125) (lf 15906218125)) (node (lf 1794259) (lf 6493974567954688507918) (lf 1794259) (lf 1794259)) (lf 16980549845)) (node (node (lf 14429642899) (lf 15436677222) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1044933531652653104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329633) (lf 9932767252) (lf 70925010329633) (lf 70925010329633)) (lf 141304358985967)) (node (node (lf 52229017165839) (lf 9298023790048298139676) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 78074452492296) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 8781532981377116962864) (lf 66527500754985) (lf 66527500754985)) (lf 3293455)) (node (node (lf 12148121733) (lf 1144046259633373248) (lf 12148121733) (lf 12148121733)) (node (lf 1925325) (lf 8191020978444014092300) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 127558247841886) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1144050660901109880) (lf 15503581351) (lf 15503581351)) (node (lf 22549364817) (lf 882782498147827724) (lf 22549364817) (lf 22549364817)) (node (lf 132507192107185) (lf 8781713156148537688168) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1216014782356905990) (lf 98967589650476) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 855780697969049742) (lf 1112511163281424398) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123709890928845) (lf 8781532962685419290638) (lf 123709890928845) (lf 123709890928845)) (lf 136905641238713)) (node (node (lf 720660063086346376) (lf 16108011622) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825541145) (lf 130853897093200) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 7231916398394055458848) (lf 15504007331) (lf 15504007331)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 1080958479843557416) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 8191237149027105013768) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052579047833768) (lf 13153992772) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 9127223304) (lf 12416524425) (lf 12416524425)) (node (lf 121510330785941) (lf 122055186694156) (lf 121510330785941) (lf 121510330785941)) (lf 111830139851395718072385586)) (node (node (lf 46732801155093) (lf 126455514972206) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 999897533499818004) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690001951) (lf 8781641049076476379150) (lf 53332690001951) (lf 53332690001951)) (lf 17114816747)) (node (node (lf 119859250970780) (lf 131954818351128) (lf 119859250970780) (lf 119859250970780)) (node (lf 16845889723) (lf 16577822828) (lf 16845889723) (lf 16845889723)) (node (lf 15906676963) (lf 1044923081460154400) (lf 15906676963) (lf 15906676963)) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 8412724198492798189612) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221259480481796) (lf 8560280116893024223240) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792478765) (lf 8707863109667572662340) (lf 68726792478765) (lf 68726792478765)) (lf 3342661))) (node (node (node (lf 1171591) (lf 94568469331996) (lf 1171591) (lf 1171591)) (node (lf 3288702989) (lf 806241099718197260) (lf 3288702989) (lf 3288702989)) (node (lf 1794139) (lf 9445777877827245113356) (lf 1794139) (lf 1794139)) (lf 2007157)) (node (node (lf 7822122132367603810436) (lf 16107651130) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 1071944680231256096) (lf 483379) (lf 483379)) (node (lf 140202699579551) (lf 7231916391796985692180) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 14832378013) (lf 9150359765465805717532) (lf 14832378013) (lf 14832378013)) (node (lf 8389140525) (lf 5903588682303826657288) (lf 8389140525) (lf 8389140525)) (node (lf 13208400238713586335782) (lf 8781650066171335786528) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3227913)) (node (node (lf 11611218083) (lf 9298167918430513791028) (lf 11611218083) (lf 11611218083)) (node (lf 126458200129670) (lf 78074720927756) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104127590605) (lf 1044957166320730192) (lf 139104127590605) (lf 139104127590605)) (lf 3195229))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 1112518859728715788) (lf 7449485359) (lf 7449485359)) (node (lf 68725987057755) (lf 8191075022739054264334) (lf 68725987057755) (lf 68725987057755)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 17047289982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 13154803780) (lf 1515671) (lf 1515671)) (node (lf 70925010214945) (lf 1153002877057892372) (lf 70925010214945) (lf 70925010214945)) (lf 140204578824415)) (node (node (lf 10805829775) (lf 9298113862040845713436) (lf 10805829775) (lf 10805829775)) (node (lf 12953575611) (lf 8781289765007005958152) (lf 12953575611) (lf 12953575611)) (node (lf 132506789404901) (lf 1044931877553176624) (lf 132506789404901) (lf 132506789404901)) (lf 3277077)) (node (node (lf 1026919682631073954) (lf 131956697792612) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 15906480325) (lf 9445399575458545303564) (lf 15906480325) (lf 15906480325)) (node (lf 132507192090855) (lf 129757942218856) (lf 132507192090855) (lf 132507192090855)) (lf 3309929))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1117024664016584800) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 8191075021639542636556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 140753461313646) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 147337511141389) (lf 98967321215016) (lf 147337511141389) (lf 147337511141389)) (node (lf 7449468943) (lf 806232303759261710) (lf 7449468943) (lf 7449468943)) (node (lf 68725987057693) (lf 792711605111881742) (lf 68725987057693) (lf 68725987057693)) (lf 974951)) (node (node (lf 18143619751945) (lf 139652339056726) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564839) (lf 1071964475467087940) (lf 1564839) (lf 1564839)) (node (lf 141302345474209) (lf 130851816718356) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099733975230)) (node (node (lf 122606352326799) (lf 9371954881531346681884) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 8707529810309797806088) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803301) (lf 127555160834096) (lf 136905372803301) (lf 136905372803301)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 806221308240166920) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698602707) (lf 8707745985290935238668) (lf 14698602707) (lf 14698602707)) (lf 132507057856689)) (node (node (lf 11678236815) (lf 123156845821996) (lf 11678236815) (lf 11678236815)) (node (lf 1071961176664227982) (lf 1062947927880466446) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053717661) (lf 1062927584633421838) (lf 139103053717661) (lf 139103053717661)) (lf 1121531563521933496)) (node (node (lf 10671595667) (lf 138555109113976) (lf 10671595667) (lf 10671595667)) (node (lf 12416622745) (lf 14764703795) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971973) (lf 8560081971703559094304) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002337)) (node (node (lf 53330676293657) (lf 1117024660258488360) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 990866690986868744) (lf 141300197695649) (lf 141300197695649)) (node (lf 893035) (lf 1071964470836330564) (lf 893035) (lf 893035)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 999873890375589896) (lf 128104984289417) (lf 128104984289417)) (node (lf 134704470204565) (lf 8191345237617185357836) (lf 134704470204565) (lf 134704470204565)) (lf 2007219)) (node (node (lf 83418980840616371454885892) (lf 105565196386356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 1071955127537877012) (lf 132503030833321) (lf 132503030833321)) (node (lf 105785658228184424664186958) (lf 8707908115977032499214) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9372081034554964132026)) (node (node (lf 2214830101) (lf 6862945485923151052828) (lf 2214830101) (lf 2214830101)) (node (lf 8389140539) (lf 17181335680) (lf 8389140539) (lf 8389140539)) (node (lf 134705812644037) (lf 127554087092256) (lf 134705812644037) (lf 134705812644037)) (lf 9482770506746634698944)) (node (node (lf 864779649745649816) (lf 1144046258291195948) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026937276964864197) (lf 8781650052977196253192) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1639378441399468076) (lf 9445804930211334963268) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342667))) (node (node (node (lf 1188972292462395396) (lf 13423050780) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288702989) (lf 9395658764) (lf 3288702989) (lf 3288702989)) (node (lf 14967087323) (lf 6493920524759159963662) (lf 14967087323) (lf 14967087323)) (lf 8389566549)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 11811577904) (lf 1466531) (lf 1466531)) (node (lf 1144036915530088606) (lf 8707655917696434176020) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1139548161054703836)) (node (node (lf 121506840682645) (lf 9297969746852769595420) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658630516849915559964) (lf 8190984947447971807240) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15638257831) (lf 9445804910420125663264) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 15369412771) (lf 9298194943326812946490) (lf 15369412771) (lf 15369412771)) (node (lf 128106595131529) (lf 8781289767206029213708) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 1153051255569743952) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 9372063005305799114848) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 7231916387398939181068) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374758) (lf 9445732885811436437596) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 94568470126724) (lf 123156577386536) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 98415820800014) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441861148) (lf 8560081961807954444302) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2023639)) (node (node (lf 84122774184073) (lf 136354475212896) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023591) (lf 2023504) (lf 2023591) (lf 2023591)) (node (lf 140752589668512) (lf 9445723839029763080212) (lf 140752589668512) (lf 140752589668512)) (lf 70927023841401)) (node (node (lf 12819095695) (lf 1135039057962696732) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 8191075019440519381000) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899561) (lf 8191345257408394657840) (lf 136904835899561) (lf 136904835899561)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 806225706286743560) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 990868890010124300) (lf 1744981) (lf 1744981)) (lf 1085498367919587504)) (node (node (lf 1220755) (lf 138550008840236) (lf 1220755) (lf 1220755)) (node (lf 35737416622121) (lf 792714906264010772) (lf 35737416622121) (lf 35737416622121)) (node (lf 9298167940976811344028) (lf 122055320911886) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8389615675)) (node (node (lf 14698127507) (lf 1080949682676662296) (lf 14698127507) (lf 14698127507)) (node (lf 16711688377) (lf 14899634270) (lf 16711688377) (lf 16711688377)) (node (lf 13134568226422340206660) (lf 107762877497376) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304358772929)) (node (node (lf 10625756967207516225560) (lf 9297969755648862617644) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1153027620231119008) (lf 120955406614536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 127556503011396) (lf 16040960235) (lf 16040960235)) (lf 3309885))) (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577880981538) (lf 1062947927477813256) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1098995421161226388) (lf 9445723834631716569100) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056419)) (node (node (lf 117110136283283) (lf 16107601972) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320616) (lf 10737836064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202833862875) (lf 9445804900524521013262) (lf 140202833862875) (lf 140202833862875)) (lf 8658067549)) (node (node (lf 6241394717) (lf 6641602571436743295004) (lf 6241394717) (lf 6241394717)) (node (lf 3959791645) (lf 1112516666208354398) (lf 3959791645) (lf 3959791645)) (node (lf 16443613413) (lf 8191345248612301635616) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 1008911880453079192) (lf 7084387492795500675124) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276964839556) (lf 8781713103371979554824) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104127639725) (lf 15838576720) (lf 139104127639725) (lf 139104127639725)) (lf 3260753))) (node (node (node (lf 110511187370117) (lf 125354795368476) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686285) (lf 990890333708189708) (lf 11879686285) (lf 11879686285)) (node (lf 14967070931) (lf 8559955861018387841038) (lf 14967070931) (lf 14967070931)) (lf 16712114389)) (node (node (lf 10268893319) (lf 138551351017536) (lf 10268893319) (lf 10268893319)) (node (lf 12416622741) (lf 990888681219186736) (lf 12416622741) (lf 12416622741)) (node (lf 53332690051105) (lf 8191237155624174780436) (lf 53332690051105) (lf 53332690051105)) (lf 70927023726687)) (node (node (lf 1302559) (lf 900825489059872796) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 5460875831733246869512) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 8191237171017337569328) (lf 1908841) (lf 1908841)) (lf 3162383)) (node (node (lf 12148088965) (lf 9371954901322555981888) (lf 12148088965) (lf 12148088965)) (node (lf 876635) (lf 666609716033650700) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 129757136912476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 1117024664419237990) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580942) (lf 8560081960708442816524) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696983726) (lf 8781713150650979549278) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 136350717116456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403519221903) (lf 16577052686) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 107761669537806) (lf 139103322218715) (lf 139103322218715)) (lf 13872528070710259515448)) (node (node (lf 101715094446217) (lf 16107995236) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 122057803939920) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 9445732846229017837588) (lf 15772459235) (lf 15772459235)) (lf 70927023808577)) (node (node (lf 122608365592719) (lf 1080990365010149406) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575985) (lf 8560081958509419560968) (lf 8657575985) (lf 8657575985)) (node (lf 9150666052579048063144) (lf 8707863098672456384560) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 12416589993) (lf 74772159815688) (lf 12416589993) (lf 12416589993)) (node (lf 64327135043605) (lf 1071933684510752780) (lf 64327135043605) (lf 64327135043605)) (lf 958563)) (node (node (lf 1220629) (lf 13423198254) (lf 1220629) (lf 1220629)) (node (lf 1369129474381414440) (lf 9932529684) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1826911) (lf 140747018862606) (lf 1826911) (lf 1826911)) (lf 16980599019)) (node (node (lf 14698373279) (lf 8412490000317058220056) (lf 14698373279) (lf 14698373279)) (node (lf 1531963) (lf 15838576691) (lf 1531963) (lf 1531963)) (node (lf 128108474425541) (lf 10738073632) (lf 128108474425541) (lf 128108474425541)) (lf 141304224555201)) (node (node (lf 123705863954589) (lf 9298023798844391161900) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 8191345268403510935620) (lf 16846282987) (lf 16846282987)) (lf 3227973))) (node (node (node (lf 1122439) (lf 16107372568) (lf 1122439) (lf 1122439)) (node (lf 1342130966965370914) (lf 806222408020246540) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134423) (lf 9445732841830971326476) (lf 14430134423) (lf 14430134423)) (lf 1859763)) (node (node (lf 117110136316053) (lf 116560715481146) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564863656) (lf 1112510064977739808) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 140202833862815) (lf 8560009907512451268628) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180253)) (node (node (lf 6241361933) (lf 7822194192156302082076) (lf 6241361933) (lf 6241361933)) (node (lf 4362510365) (lf 1153057310265835630) (lf 4362510365) (lf 4362510365)) (node (lf 1892455) (lf 9445723845626832846880) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 811043) (lf 1080969475765305396) (lf 811043) (lf 811043)) (node (lf 15436792008) (lf 6493893502061884063756) (lf 15436792008) (lf 15436792008)) (node (lf 139104396091597) (lf 1044956066809086032) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 900803497552822404) (lf 139648446742556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129754184654988) (lf 1044912086343639052) (lf 129754184654988) (lf 129754184654988)) (node (lf 2056411) (lf 7231844330904412749838) (lf 2056411) (lf 2056411)) (lf 16980549813)) (node (node (lf 10671546503) (lf 1966280) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1062946277069520944) (lf 1515699) (lf 1515699)) (node (lf 70925010313297) (lf 990873288056635412) (lf 70925010313297) (lf 70925010313297)) (lf 141304358887647)) (node (node (lf 52228882882575) (lf 9371810766343270563868) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 8117206978352254140424) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738601) (lf 11811815472) (lf 66527500738601) (lf 66527500738601)) (lf 3326223)) (node (node (lf 15369412781) (lf 1135023667752697940) (lf 15369412781) (lf 15369412781)) (node (lf 1925339) (lf 8559955859918876213260) (lf 1925339) (lf 1925339)) (node (lf 13503516619794991923246) (lf 129757271130206) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1144052859924365436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107603027) (lf 107761535320076) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363561) (lf 9445804950002544263272) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1216014783430647814) (lf 102266124582956) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1071961176731410598) (lf 1044913185855266830) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 9445615749340171108366) (lf 139103322218709) (lf 139103322218709)) (lf 141303956185273)) (node (node (lf 828750302635278484) (lf 136354877866086) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 135805658841168) (lf 8120639529) (lf 8120639529)) (node (lf 15772442787) (lf 792721500716531744) (lf 15772442787) (lf 15772442787)) (lf 70926889394241)) (node (node (lf 53328528793629) (lf 9297996775047603634216) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744817) (lf 8707745983091911983112) (lf 141300197744817) (lf 141300197744817)) (node (lf 9150666052578913616040) (lf 990899676335702084) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244337))) (node (node (node (lf 1220741) (lf 1966147) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 12013600776) (lf 15637881001) (lf 15637881001)) (node (lf 117112149942421) (lf 127552744914956) (lf 117112149942421) (lf 117112149942421)) (lf 2023669)) (node (node (lf 83417800140907063963435012) (lf 16107552814) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 1044916484390150164) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701855) (lf 9445723835731228196878) (lf 69825498701855) (lf 69825498701855)) (lf 17114816731)) (node (node (lf 119859250954386) (lf 9371954879332323426328) (lf 119859250954386) (lf 119859250954386)) (node (lf 137451705688242) (lf 15972810803) (lf 137451705688242) (lf 137451705688242)) (node (lf 15369789637) (lf 1071944679627030560) (lf 15369789637) (lf 15369789637)) (lf 141303419248833)) (node (node (lf 106113677893785) (lf 1080987067414741036) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 8707854069482969071624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 8781650085962545086532) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443))) (node (node (node (lf 1237127) (lf 95667980976156) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 792710508217499660) (lf 7315267629) (lf 7315267629)) (node (lf 6376104027) (lf 8781713105571002810380) (lf 6376104027) (lf 6376104027)) (lf 8121131109)) (node (node (lf 7822230220957885309074) (lf 136351925076026) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417827) (lf 882803945067020336) (lf 417827) (lf 417827)) (node (lf 1144037465621479638) (lf 96766955749396) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 139104664527069)) (node (node (lf 10537312397) (lf 8412499009715336232988) (lf 10537312397) (lf 10537312397)) (node (lf 8389140509) (lf 7231754255613330292744) (lf 8389140509) (lf 8389140509)) (node (lf 131407277777123) (lf 9445732852826087604256) (lf 131407277777123) (lf 131407277777123)) (lf 3260681)) (node (node (lf 12148088995) (lf 8265006138411358617658) (lf 12148088995) (lf 12148088995)) (node (lf 15436791942) (lf 8117206980551277395980) (lf 15436791942) (lf 15436791942)) (node (lf 139104127590573) (lf 1071978764487606352) (lf 139104127590573) (lf 139104127590573)) (lf 3277149))) (node (node (node (lf 900812294652502148) (lf 138549069316126) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637904994319) (lf 1071955127001006092) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725718605909) (lf 8560009904213916385294) (lf 68725718605909) (lf 68725718605909)) (lf 9298276040562678857908)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 990899682174271556) (lf 2023609) (lf 2023609)) (node (lf 12987084341976450695200) (lf 120956211920916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 140204578824383)) (node (node (lf 12819112095) (lf 8265105201110486532124) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 5903624711100845686792) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659657) (lf 1062946276331094064) (lf 128108608659657) (lf 128108608659657)) (lf 3326229)) (node (node (lf 1026915284316078212) (lf 131956832010342) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 13758931085) (lf 6493974566855176880140) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735787) (lf 130857453863016) (lf 140203907735787) (lf 140203907735787)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p34907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dde23386f70a02138a7bac6750dc13dce0a7848e9ee30e5c15a4f6f87fe00f42a583ca9edb02bc74e4f6b804a3d527b4c05101453d9e0a580869ecb02bc7b1c47302753d86201816901213d7e13485c29ebb00940424f5b883a3d6615b8f578f461f427aac3ed1e393d4e347868b09cd3cfe1f98f398d1e1a2c26f4f178606195c2b645798af20ef2597cf391e2e3cfc1fd8b2f09fa37ca597cf3f07f63c5c2068cad165e3cfc1fd8f1700ba3c7c6a14f3f9e2e10242068f5309fa36b479f805d192d3cfe6978f1f1e7d3d4e79c8db48d3b1a7432d4f179e72103427b84f908f232dc6a68f371e2d3d4601280669e9713e46f84f39965e102c20684e907e63d2c1fd8f3909f232b46f886f71e9f06442714f39965e102c20684e91e713d3602e80a29e97103464b8b2f081613a41f98f4b09c61bdc6d94f4b83222cba7a4c4f91a5d3d1e37b84e29e8b00dc03d4f4380ae0f8c1ed4f41853a185a79fccad07f6325a79ec3f50c3e3cee2b1860e9e730fcc79c86f709c606440c08c789e73352c65a8f3780ba3c7e0c380a29e3b3cb40424b2f9e3a2cbc78f4f358da209b40ab85c31c56021a799c5c3100e1f82798c3a1074e0c4a797c2e905ce0082796ce2b0b853cae11389a09e5309ac7324b2f87f610245978f279bd613e46a24b2f88120ffc61e8f271e5201747928df5014a028c13c8297053236145988b2f1bee3c341358e65176200dc1f1811900ed3ca6204840d195d3c9e204840b1bf1399601282271cc93c962b183e107b53c8e36485c29e431d2c30387449e3b3c8c78e83fd1e42186c47b4f2388020ff46d584f71b693c761fe84091e3a36b23d1c7e70f453c761fe83f51e3a3c8430d86f707a2183a790c40b1b653c7e2048dac9e3b10041fe840b081a13a41f984e109be1bdc6dc8c9d09f2061c69a4f1b830e138278cc7d30fc6105c1f5848c9db300b476c4f179be6374c2758dfa9e2b38a41ed4f1380820fec22183c89e2300ac0a280829e1f01e403b8331023d3c360c1818506253c2e27c841c9e1300ac0448e2b0b81201e3f388069e0f0ffc04b4f0580860f32781c33102453c061fb84e09dff03d422d4eaf8d160e2475747078d161c1a77ec2e505e600fc0f18efb815e008277cc2e301a20c9c1794ef780ca1dbe3b7882d0eb13bd628184b08f8f1f1c1f84ef38f6a1f2a778c02d1ddf0214776c4171dd71db43d887d28d4b1a243524ee987060eb2760c0850ece019c3aec81f0eb91aa634486a890673b044194ee78ee23b9641788009c8f1a247234ee3866a391a770c381075520d641a88329dbf1a2419986a29dbb070c1d847b5905e1ed276dce8507793b6604183bb1daf1db43d887bc9dab1f9441687c89da70e2c14e4ecf86fe3b3a768c30902353ab634483331d593b3e10882bf05393b36344858f0d453b2e3448eac9d930e343084ec786560e0c16583ac9c8308a417a8e410f153b1634586b50e051f5e41887d69d870b8c191867705e51e9e17a86990f4e3b0641a88208f1f20543c74ebf85f60a72412c82710493af633986e290531e3c40a88289d770b8c19182f29d7317541004eb78eca3ad641787849d6719dc3714eb18cee1ad437147fb902a1fea40bc6890ce20ca435147578eae205c31e4eaf8d821c1a3fac7570f4e0bd23c0c8350fe9042e08582f51c821e02756c66b0d453aae32983129d530a4418942a384ca169c2e142a185420c1c1514ea782ce0742752c0eb02413a8e07881209d43076410f477d901e1df274fc421089d3a76236813a9d3705fc0bd813f0dd30b9419f864906251b9637486410dc93a6634780f10842116a74bc6890cda39c2736c6891d2d147633a86e687671a2473642198d1a086428e856c824b1904328844c823b049417e811c87630ecc17c83b09d2f0ccc33786a6943727c450d871314393a560b3844309593a4e0b48e91807a0242747c33104953a360b28e8b80720242744c12303120c4a3fec3a5073e0c4a2bcc7bb0af21d4e3a987fc9d0f09d4202803b01253a1640187b7903e1eda741c32b04963a0618383ac9cff100c01c816b0121389619786a88f3300f4712428d851a0bd43cc88270f5539ee3448e7a9cfb00f41ff80929cf70ccc35445ff86560cc40e744518d1e17fc1fc842709b21afc22d83090e0d112e225864508a139e63208651089139de13780929ceb03c40914e7385d203cc7144e7186661a9a737c3350d5139b619a86a69cd7087428a856c9cd319b43504e6781f213741c7845b0ca21c1a732c0851cc70acc730c765105e1e7272fc0a3014a01e403b80f907160cc47144e5d905a1e4272dc3b50a4e00a41de4e598a4e170272bc7691cab203c3ef47958ea61e52729c5af07f139461de87518ea21eda727c6df0cb51e4e41787929c9b0a0404f4e2d9c5a1e4a725c47307f139262d6827d04a1391e33586a49c8b091c03c47518ea21d9c0424e438b4e1702720c8350f4d38fe11c80789c7b041c0d54e3b8f2220b43b14e39848201e271bc02d010938d61f682509c671d8c718c82d0edd38be08883129c5b20bc3b84e2b900e1f9c3b547eb8fda1faa714c68d042a0c4a713c1e103e60082712c3ff0795285e19681bf023d269e50b8573134d281610a856c9407280c2b88a049c4703c422d4233848a08cc1894e218a26156a0f5c1dd03d60082349c6830d25) (ReplayFast.packedGroup 6 0x18642f45033806a187411c82d1205e0b5c1488e2f206542c622f848c9c5f046471750af88b203f2856c76d010542ae33a86e2a15317b425383cea14f1bdc79e50a58072038a851c03b04de023a850c24100e942061f1805700ed3d1e30f8f470dee420284fc6f709bd4276189909b81e603dc01050999c62027284bc17f027e0cfc3d88651212b190422784b2a1271b242e250918ac60f5a847c0570041423636585c2a1173a641ec508984f6421c3b8809ea10f1e4c2d3827b0f7e004412847978f2e0942842d02d00e91e5e3cb87c69d230ffc7485083808e3932840c3f70c1d157e0ed855ea0ff1f9c3fb507d82b2415a83dc24705a941e6149833ea0ef017413c80a8a0eb07640105073887e196a838c15300560222837c041079d41b62e183ef091d41ae0ac9028a0d314fc2a9865aa0cf15ac750506588e63d1a831c435077d418637b8746a0bf0444118503f807e40fa82ec03700ae0f8c03c505b8f5220da82cc035047201d282bc0af027541560128082a0a7162416b4ff182263fc2828c3fb0082110c1e7504f852e0292826c3e11e25412e2b18610a093011c04e5033a06601d2823c26b1eb9411608681150625157e29c855f0a41410e023809ea05302bc06e502188d211ac29f865aa0030214000809e9f97169c7cdc27b04a53a262718e5f8d820e2419f4e518b460a042fc4e218a063de241cc56307b520c602e8f24846308c41218312905f027c0058250905b0fec7714827804a40a22bcc3b50af1207e0768e88903b014472f481b805a394240cc3b51f9520561358f6a90171a1c710455d8d0e15722acc6870ab1156e343855a87770ed41dd43bf876a0efa1dcc3b507710ef61da83bc8d2f1a0c34b46958d061a5234cc6830d311bce34286f28de31a1437847f38ae228023f6c15920011ec61728f9a8f53209c3d440138f62004a3cbc7b10f2d1dfe3d8877e8eef1ec43bb47bf905e1efa232c7ed08c91fc640a87f28fcf20c440c47e590621fc23ecc7e710711ebe3f387ae8e9f207c3a747ab905a1eaa3a6c82d0e991f16416880a8f8720b43f2463d903a18f23e0c81b0c7911963ec846487e31f0c1f847bf8f820fc23d6c7c507e11eae3df83f085eb1eb417a47a98f560bd23aac7a905e9004e3aa80128e9f1d3c009474d8e9a004a78bc3b50a4e00a48104eff82b602441f9813a9dc700dc1e54ecd8d123b8a214c4291dfd3b1e1998ecc9d2f1cb47634e678d16399a737c6891cdd39a63448e689c4b1a247124e718d1239c2735c68d1cd51c0e34587028e171a2c38547058d161c12353c6890d4d1a8e34486a28d431a2435047098d161c22179c2e305e528163468a048adb1a342b64e238d1e388a22dc68f08b519363268f168b1f163c74b5041885e12b210fc56b043d40fe189811505de036a81ec04307f6110481dc553079d403e235900ea0730a3c7505037851e0c4a408c7e71021151e29b85470cb53c262d382651e1140d637785f89e37119c2818f1aa047044c8115033874640b2818c03f03fd40b6029902ca05f0e7414a82d4a05b01541895023a0460372815c5a30bf140a67a88065204f0c7472050258a46171a811c01b00e940861de901f9d0a170280ec40302d23e6280dc02d20351d863d88760a03701fc20c4e9387f63a4a03fc7cb0eca020a03ec07d002a01fa80cc6730dc1405e1f590158da2123a102c23f062507f6102801903f9404e02d8299014940460c58312a01f11a432d500d9f66183a124c24906253ad63688dce8fbb06c475a87dca0171a6c3a55009844e01a2803c75b0ecb20bc3b2480f80860f2a3efc7df101e1ee2802c43518d1400e3668f6aa00305f47b64fff8d7e1c1a7fec6d10b853fee13b8ff49ff3009411380851cc20ada7fbc2f9053d3fd613488aa9fe701447f8c03300e93f9e1c08fe703313f167e2811a9f530e547d44fef84d2201275fc37f1d7e0eaa402c3ed07d61b444024fed8d9e37ba7f5c8f111ce1c544764fe989f6123a7f3c2fd075532fe36686d1197d3f9617d829e9fc70e5415a4fe18da237c27efc017003e07fa3d2c7b10f493f760e681c9065a0eb27d5c5231f553f6e210865a9fb308f408b80749faf1a7c1894805900a170a40cc8190c793f5601c815f015e038a7e9c01d03fd3f4600e81fa9f9f09e47e6c16f014d3f2e01685271ca13f260768f0e9f8f12347dfcf810f952006400882f0f951de61fd8fbe80d720bc3bc406980d600040344fc586120eaa76dce590a4e3b6a7dfcfbf09553f0e220843b1f653f063b4878703613efe220843b1f693ef6063877b903e1dea3f4c8250fd13eee108829e867f0b9419f4fb9866a0c4a77ac4671de93ede028803100f11e263d887889f6b0fe47d9c5b70b6a196a7d8c1871e8d3ebe1ca81ac9f5b3cc4189869f0e953eae13b81fe9f5309dc4504fa785de0c4a7d2c22700cd3e8e07f80dc9e8f14147a34fa18e02138a7cfc6f70c253e7624d83f89d2b0fec74a4f9b8d760cfa7ccc03101213e5e19683aa9f2b13b42474f939cba1ffa7c8c11706253e3e08980769f1b09e41c882b49f1709dc4554f89807602427c3c05101491db63d8876c9f0b13f420e4787901e1e1a7c1c79d05691e463c8882d0f353e0641787dc8ff31fe441388369eff3d8400a80a29efb20044178f7b8f961072402c8051caa123a7bcc46709c5)) (q (ReplayFast.packedGroup 6 0x4362938c6d1092149be1dd926d8fbe1232935c17d1ed1425e84b813aa4d300940239043013a3d44032837701ce0aac1048826a4cf169c12a52658056054c04152639de60eea930c02d010546163c787c087e3117c1f845ef880a46122cac5951ce1179e2f383f50bdd497e302925d843a15b292dc473027949660108f2f042e0c4a92bc6b70d720fe292ac33502450f0e2e9858907861552378c3790de1494e00a801d0405494614d8185014d493e13e825290730f9402b8838a49b0fec1fc524b880605a425652498e921d1c3358e7090370ed440d524780ba0292922c6410c8a134c22d83090e0d490e33b8ef8a483396c78b87b707da1f3420c523f881a48f620c91ed013d48ee2d785eaa4731ad43834f9588be3e5291bc46707f148d630e8610a467102c20c52318dee1852917c26f012d48b60a6807f23cd48ae27b84149e031b242554e77807639da26fcf0109be0e3c382420d83aa0834128522983ae0754296521f8eba46c28c4d18920ad14b6114921f0a59489e894813aa44b0fdc2f4522382ba488623684aca43f1f943c6521d87ee12b284fc501213d486e01c816b012d445e0139116a0e7111c839521988e6485e0af9056a42b05bc909c33f028148469078eeb23cd483e012920d829a020a905d1e5082d4826236813ea40f42643ac519d8f261d942d382650f7e021422e8005233a04fa1f8c3f11caa122a902c1590302415a870c54521c1480e3448596a1ff17bc2f486b721fd480676181fc8e9f1d3c3b351ff8dba141c25891fd87ee17928fdc6550b7147e62d985b1088247de21d865aa3eb38cc85e51f387520b5a8f8d0990f9147be20691e9082d47b63bb87d2a3d71eac3e451e98f9238c482451e789f2105a8f2c7610fa5401e0129006a3c71b7425551478aa2451a8f0c7b10281477e40387d1083147767158084a3b73bac04251d9805602128ebce310f35475628a83daa3a709ec7188e5d1c9a474600591a2a39f14041d851cd864e047a76dc3b51db5472e00d807aa39311cc0cc51c783ee037a8e2c25f008e3f2c13d87950eea026a8e1c7b5077547062d786129ecb06447b251af807a46ba8dfc23d045a07ac8dec0ad062546ee1f08f6ea3730cfc36183f8a36f00840668202a36b097c8ba51b38ec2019a0cac195014514ee238846f0a7546c601483bb00ca3e8e2178fa2a35f3f540fb8f06a35b169c3df51ab8dee183a8d4cf6907163e1a8d3c1971ed1469614080a0a347169c12f8250a34309ec8cfc5a704a1467619b8254a33704fc893813aa327464c1dd481d80ae0f6c40e83d8a333003c1284e4d882639328cbc40302c602428cac435219e464e3ef90b086330c6434a5191861a0a7a8c7c7b90f7a1df43b0918ba31603028c6c4b1095a19d435b865aa31700240325189870e04fa867c02f219d461e0c88f68a30b09cc049518382de06aa8c0c421089914ee29d854d0cb53f267e48076a2ff152c100517d87c63c4a8bcc051206e08c48bc517b862645e608b8ff28493168c2e04235846a09228bbc7651e2145d62d38e58a2e7103c3d5516180a245848b35037814640dc0525171864e0bca881d103011145be1c2833ea2db074c724516b85320a6c1895169887a44028b3c05120b145960ca9163832e0c4a8b0c0a3014a045c0879037871640da8afc03500a238fa858c4ef2161457613c80a4a2b705848acc0af027d455e1fc813f0d860cfa8aac75b0eca41528a9c0b122a31154216514f81fe06aa8a6c1e70041401e0a29007222d452e02c805b062544961fe9124a293010c1f9847708ea41a41e75011831e40428a3c27103f9451688083f8a28716841fc5141822e40b289fc01d040144f62d3826504aa38ec043513b82ea06aa814c161205144e60878312a26f01841895135882205d404e5133870e0cfa898c11d10a144be04e8e33010544b620086df088a12ca895c5af1c9544a6259813f224f0e1c3d851258aa242d2891c55120a144861328818a23f0f8c020844301ba038c076911d864e048a88dc04700c944668818082a22f041c0325115880a09d404a5113880a09cc04a51119dae418a876c67121d9428601a90a0a21f02bc06d910d83be0082885c0db0cfa0372884c1871ed1441e28384b0a20b155c1ef51039dae0ef2880c5b321ff16c432d40c583f607fc2a782f28157007c05581fb05d603123e3c25d0b5a3d743b687c69c9f10041fc84b10b66393a87ed00f0cb616cc1fc50fb8b5a1eaa87cc5ad0f7d43de29183bca1eb0ff41fc50f38ada195422d503187fa40c2878c5af0c32412a877c1db0ac21482876c3290d4943ae058842ca063154440740e5a0620bca06fc0e5002e037a874c4750cb5439e3fb87e50a59439620085e50dbe403c1fc50e382fa41f2870c271047600fc0ff801f01b9437e1c287b0a00f401c04150b58b5e09c485a50dd82a610d476c50db8ece1d740325081806e420286cc23100e9435e36c865aa1ab100436e85e4905f1dac3b187951c6220ba869c3fd07c6154477150d19c763922867c435077543361389032a1970c94864c67d05e5431e0218551079d43163a587490d6a1c2a861c3890d821c2a860c5150ad91fc629687f10f8142fe71a9042a17b104c3fdc28720850bd63fd82f4a177028c02c8312a173108422d50b78b5e42d630e85e8a107104c84150b38b5e) (q (ReplayFast.packedGroup 6 0x41c05f4f6d82c23db29e5c3e31dc546560a49194a0bf4f2c03b905f00f14f2e02a80531c5e08c403e528f88be4a3a7c7c0331f1d4f2608990589c7f00d471f53c79dae41c29e2c3350d494f0e8f38eeb26ed391601b83e71c894f06817902ca77f00cc81151d18f9238c43e5879304f6474499f53bd8196008224bc49707f14eee11982d6a75b10249d64fa7a72e3e9a9dcc04722694ede22f848ea76b09ac40c51b3844e46cc72d5129880605ac057846d2252485a8d8c15f015e46c29d9c3eb082d1dfe27c8029086a041c0a48f190ec21dfc8c553b182be3d92902c66f0d41125621d84951f691f3e2399204891b12342048e550f9d431e1fe90c6a75f00dc1f183c8a3d310348f491e6a443100c91053ad89e6105a9d5c13d27530504057816ca74f10348f353a5882202729d1c27b1c6a4cfa8d9d1b30f794e8622f9172a73f0144827539d83724b8a9cdc405012d405627592950fb640529ccc0af02714e5e0309074a72b03c408f460b8c160fe206bc67d01ae45c234ac65f0aee0c7c34a53938e620cbc723539181a2047a9c7c23903fd4e361c687088de71aac379538b870a184a84cc40d213241528bbd1770f954e2635986f2a2ab0094023915500cd26c630e89b0a70f148c88c46a78ce21a9a3d4c04d009e1ea29c2c381075d42fe3b18e310ed61e5485f432986520bca353c3290d4d4e0e13c82d4a1b7011c86d8084a7030994044537f8b4e3cb2774c32f0e563ba27e2c32d037e3f1277fc17d1dfe49f600d80a29f930e2c03b807924fa3f2408b821106254df615a8e6101114dee37d818909c54de6184845aa3af02848eb82b4a6ef0534043431b85660c6c15a4c2784ce309a9bac163012d4b7e1338157010d33c67888cf08a5714ac96f8694a6e701dc2c98074a6e31034023822726994dbe117936d8ace3a829b5c05d00414da60af8e8aa6cf4cfc963ce31258d4d9699f91d705654d8e7d99236a6c3063c05791569c7b052471e524f8b5a493a99bc05d0fa24cdc40883ef0be94d7e02b8078a6bb3efc2474dc59b8a4d6e14b9246a3d747ac20a4171809a05c404e5207a40e01929acc261184d4d5e057907d08ea3a749aad10b089203727e9c0151fa54d4e00e821907b54d4602b83daa69f1034023841923ca019a9a6c41923ca3d429a5c17f038d4d2620181631f314d1e059817b02754d160a78faea68708b40ec81faa68302b408780e0a67f09ec04f533d84720b5a99dc54f0a7a196a99cceed24c94cde3e887c910221f0c26584c702de114c05483df04f2155c2fd41b7836e3d3299ac4eb0812106a999c419165e1072998c40b081236fa912c3f324494cbe01b83cca65b1b442d18f2ca657102c8678ef324554ca619380d702414c9e10593258a261572991c40b08354c862d38f16a63f0974042531d8b4616ac3f8531b8b5e100491b8fff07f120de41b86f2a55b4ab495f5319872a0ada98bc14f09de405622f9014a62b052c044531384be169c20d88010b814c4601483baa61f00b41dd530d88020fdc2e584b2a617097413d8e64a61309ac042504182864102983c26b1ea94c1607c845aa60715142f353018afa39aa97fc3d901e23c3a856c48f215a1f8a97ec47308aa02d421652fb8cea113297cc27904ad4bde11b82d6a3c7119c28091e2a51b4a34043480f87c2203a97ac025241544de02f9136a5e70ffc1e4522182c64882978c047081a1d8c3b38e310eba027c04e8067259e039c1bb8209063a042a977c03d079d482e023840d24160192976c01f00320382414c8290d314bae19f813e8f9f1f3c20b52e99dda020a3d3c57704461e9a973c047081a41243b792cea5cb01741ec52e3865a0eba970c30905f2048a96fc7e5104544fe00a913e9da30cb476883aea5bb0fec1e75133827e44cc09d52db807e038496cc01f04014b5e1a188c6a5ab103420b523b82a2020a805c40302d202524dbc6610d2d26ae834894e92a7233c475834111b9253e02183ce86c30d6c1b0834f139d0d5e1ab8345129e0d044a9434586ae0d141a589aa936309c491d49a98ac6184414e805d12a3116c1ef435792a226a41ab89b093671b6c80549afa5aa26dc4d7834113654b5696a89b1069a26aa96ac34706b226a2969c0ef01d60082968cef3082d4b3e0148064a59b103404f52cb881a3bde0238ef7013d429617182e921492a9e5538a8f1452490454652c9828612ba963c7c908314b1601792bea5871d94960c7cb08314afe29383bca57b14d480752bb8f6a396a88cc02d22314ae607a8020a56f15a41ef52b581e60082959c04701354ac620680a0a55f103420c52ad9de61062955c02f07754aa620c802f24c5198e1fb83f30c36179218cc66306314a9e016875107754a961fb92a38d1a1a2c30752a1808e019a94fc05f07b54a76023923ea53700fc06d5299991e2f5c40c8c84a52f26844fe857714014a562d1840b0f55426602390990ec54a4e0b7845309994a4613585c289c305bc270528f82a64994946ce5709194a2e8f392898f961ed4867528780ae0f62942c45f08121efa941ceeb24c14a061e88616896b1d9c3b287b70f960eec20b842f09d212be25783f3096949fe1c5829ea4fb03dc0768076a41b00b4906527b9caa124a93cc0310bdd3cb67968088a4ef057474e527588e606042705273806e0f8c40e50d99c5e) (ReplayFast.packedGroup 6 0x31027ecc03500a23f64808543b8b5a50eaa2ed45d0f761f44a34883928d551a661f92bf000a51a2a35d233188551a68da87ff1cba4f7c8d154678832517e2048c3ca8bb50c401a8051100e1e54a2f945d07ca090403d946707b203c41ed85670b4e097c72185c30a461b24a34811f0626065c05382792346074c01080cb040151a617c8335065a0a7c2cf80a70c62135426e8744a8cf0144a2e83e5006a517c3ca83d9085200840e9825f1c92310aa32cfcf0569518e00f81faa8c3065c14d80a6a8bf20e4a2e4fa782c23db405780e30316063c7d3545d900e46d461f545b84d23ff293ec19124fa0502a2cc6cd0b85515e21480209c87097c7215447a88e171aa2ac0af00760fcc010921703b24042a29c0ed01663a729bac40326e9514614d81970151513e94a87c8840b08bc102544d81660502a25c163289311b425945658aca3a82a23d445056d3cce98b86d11e655116772879ca88702bc0af80dca883058ca1fc46d02794f8e23993e2a87b46341fc527f9e9a49fc923543b84fa17da7e4c05100623da47e48f86a873100c4d854378f8a1e6aa1ac14b03592a462368a90a2b711b48ad5433873206b2a18c051006a3cbaa17c293014e0e04169514d83f24532a16c1fd1d860b5aa15c2e305ce080aa14c23705de07f2a13c05d1e9a491c1fc8e6b09b60f7aa12c14b02ae34e272bce570111065602c8194a8470644054801b02815086345868f030e139aa0fc3f307ee17aa81bc05b206d507602e8f4d030640daa0dc68d0d1e01741ef541982fa04f2a05c2710c4e151411d920303fa0b8ca05530d8802179c98685ec99ab055c0a88cd4a82f055c6aa526d886a49b486754158842112284ac17d0fda11b40ae8e9d027a006c05a9411067e1ec484a541381123b5c1dd5411852606140544e0d88161024706540f89d613dc5e4540ba8160a3c14990bb281b0e8c12282d6a817029405382d100b206141195409965210d455c53e582263fca91ac29727ca49442d7861d0c2648d4169865307521c1a9e3d3c7219d476e0169179a3b610626b3cd6709e235726a8c4eb09ee357a40ecd5102a6335a121c071248e0a4c1478f4d00a200cc9ab8ff31e5e045c8bc939d04631a341ef4071a48e0a4c7a6939f00a2091c121823100e20f6c1ec864d01f238a2118c243048e491c149828f1e9a4e7c0288f2f103a4e741ef868d043208c287ec40121f942c60a690b0a80f10042f283f709550b060fe9253058202928b9c45f0b5a45caa02c107222e002405f54038c4e4c0a9d9d3b3091d500617482e5027d4ffe2058d0681e703cc076929aa7fb13cc27e8e0ea7f7028c0c59036a7f3064405153f782ba05f493e8e9ca7eb08f403a50e988ee43a29f9c40b23cd4fc61dd93ef9de610729f6c3f327d70fdc2f653e99dd64c7a9b0c7cb26692a467b6816126c10b6e0bf9397207d093e16d824f15214f9e1f483daa7cb061c05353e3815e05028bbd17708394f869ce83dea1773c3485d424f849e4f7e13c9246a46b0a5c2d79235209e184c16882d3014e03dc1c7832b1c514f362d08256a73b1a3c07c8312a4071a3490153898ffa0b3a95ac7c50f9140d6207903484630144118807125694dee1d182d6a6af043c7f94e3b8dde2492127c2dd05be00b413080851c76093a9a1c4e908394d0628481cca65b0ef4993cef3266928b6076811e8be70fb42f940f581ea28b2990c15926ad447e136932ca21f00fc8875087a23e3c4a800c25f210d0d862069000868b0d841a251ff880247fa8d7d1af125548ae205922aa62b009c9e652f38a0a4dea91dc02f24754bbe0129314a4ab097c9905235852e48d2857c05f215d43761da90dc9f97097c7e55063805e418a28fc51f1461486e1c0939ca0cb00cc9a05033806a4d0a1bac3752711407e2b993269d8f03c492a4e3983024192588d01f0779290e201921a944b00f4979492b87fe4bba2afc5b50abd10a634784288cdb19b4763492985ba0b7c478c5ad04a91d3e49488f10e3a24aa1b3c36708310b6e51282da85c300d471c40e581ca07f216dc2db0e9e00b45778267010a1d943e592af16210b6e16d82e1144b10040168261010a1dac3ca93d90b4226c216dc27105b526c623683f885b70b6c20082d9144a2cfc2d7861d136242dc95186df0a7a403c7294a25805a0b7416f82610b5a021471d825486cf3bcc1de42db8e9e289401682d905ba0b7c16d823904c202143b587950f5e4f6412785ad04f22cfc30e9033059e2b4c1c8814b06cd0b863a7802d076a0b8416f8a43008e1d343b193dd84c202129edd0ed0b2d4f6616e82df04c209529ebc46d02ba12c29eac39b05694d561bf82a49f7b19143524ed9877a3bcc9194ed588fe16fa264c45f09912b3e02b8f8e948f11d422d4a318d8616e22f9c45f09d617cc99a8ed5099528b6078845726a91d3e0ab83b5159e1d3c9308fbd008e1d9451b8a2d0f96103499a91e7148e1f3c5184acf959e48343b287cb274e2c22567c3b51db23ef42178ab7159e4e3e019811320d51d3e17082df005a1d3c9304ec99d92183a2c0c035271d145628a858114093ef601682e105b6499421a8fbca22300b48889264a7a7152c7824fbd82a63ef43b35041a61e410493053d1876a3b62009c40d076a0b8416f80470052106400987d2a79f0ffc73b4f07807a3c1a9e6c2e105b6)))) (q (q (ReplayFast.packedGroup 6 0x170a046d46100ba00ec797941b085e351c2b183df08b208148b194b119a60bbc96d820103fa3b1c00f80e3011a029405184db293952c621a8d42a25308347eb87cb22523b947af93198da2350a894cfaf1fae083420187cb0f6a4c442178ee51ebe44a420486c91a8a1b3423394b11a9944a62018ee5076a46b47af845d0d92058c2594fd79a920836a0d820c9ceb10a407180dd064e39d27e6ca43295a3c8e12c8f22841b3ebc8948fcd1fae08327f0c2692631083610692331e1637c2106c0290b4e097c58885250a521f2c3e887cd0f4620443ae8fe1081608327f0c7cb1dca3f847af4fd7a2523ebc7eb9485883a13a4a4254bd83b61482a42c40302c611b49109423896210bc36493111d0a3d7a7ebcfcd22523f5c7d752c9820e01a4110803b012e07f40a182eb28093f5e01487cb0f6a0ef429293110cd210bc3e987890f9a1d743e888110f461e4c7728f5f0d923f5c7728f5f0d921ed4988842f076a4b24a5e94ad081610242338df8a593341c9ff820c9faf041c88b80690016468c13c82af2592029a7e6d1291f5e00a47e68fd7275a106420e8f0b1bd60fb427e8b2928c237cc02e825f24aa1bdc5888ded0a46158c30f83df0c2a116414c820529820c4a7ebc0290f961ed41de85231cb61f443d18ee51f9a00ec7af805d1e5e1b4402e8ded0d9a3f8ca4285631be609e411083df0c3e029c2b286150b2e03e437c8fd69f9b3f349d6841d09d2508aa60c69f0b2d508e20194c128462a4468054238806119ca3092370b6e0cfc910842f26221eec3d18fe304f2508aa60c107028e52cc014918f26213f363e587d10fa61ed43d18789262210bc7f18279072a3b947af86c908da100c25981431f9952f677285a71ebe1efc364845d29593d7e2d38f5ea59305bc0d781a909d24b22894d129297952fe2ab83daa97b52f49198e02a97b1f443d18e03268b0e54a515129a2524d14a32cf0b1bdd4d163e887d30f461e241ca8def04b613e4a329344a2533ebc89493ad083a52ee27e8df7202e3812894c7cb0f6a4c44a5d842f22523412a5dc0290f961ed41de85230fa61e243e6875d0fa21e8c0358107222e01a40228221072a051c0d4940502de0bac05481fd04f2096415a4faf9f5e2e32a5cc4eb171d52962b183de9f5f3ebca529233176d52de13486d1296b168c2e154a58fa21e8c1ca94a3176d3ebe7d793ad083a3c2c27e94a5175d52ce2179220a94b2ec45dc901783223dda7d7cbb51f5e52927e7c14f202d3ebe20483ed0fa21e8c3e58ee504be46d42e18faf1fc61b443668279177a2eec5e185630c3e48c27d7c3ed0f963b9412f85c308121ed43c98fcf085e0eec002926708da3eba7e7c6c91f9d52c628084aa9f9f11e47e7846717615296a528005005e52c2836c2690da2053c83654b18f961e4c1da85a704be468c93387bf04f20cdc22e8faf21ce11745c1928528462e127d7c25f0f963b942d385c30d920cdc3e9878906a6100ca20816302de12c42748faea95b100c0b584b2a94b1f2c1da85a70f7e1ed41dd8ee504be170c23f86c908ba10bc7e7c7d30f121f443d18baf080612cc255814309d20e547f18fcf03593f3620184ab09d23f340d654a384fa523e12d82b4a2b318341ef474d803e080a05cc0b90e99439e0af91588ab7144c873855a9fcb3f94609546789aa143aa2ac7a31fef168c12f827d249e170c357c347056908362d187b526221e4c77283b504be09f449491a304a650ec3df85c306360ad4106800b0d5e0dbc343841f259e1f9c08287549fcb300c620924704f23d34a47819128cd3f263c088210d313e4e108927e99f3506c7e48d771f92528ca528cf9295a3e1c8c8805121423fdca2a811e99f352b467c8d3f1a7a09f47c94cf9a30e52b47c3827919f246a47f29454a95f33d48678dc899f333e47c98ddd232a4d246eb54ad9f0e09e441c94ac99f33e4c67c54ad9f263732a55c6eb0c2d52a613c8fe2a8fb045ca3e54a783b20802a52cfc91859458e8b580a90aca458aa51cfc91b9d515602891a9053e057c18194551f3146461849190a943169c7218b11293f1ffc0028e5d234552761fc86090c02165aa4dc27d117d405622f90149fef0bec7fb549983a6467aa4bc793233d52560598020a927076414f549185c60b9c100548f8fa252363d18fe29b1f13e46c7548b805e4ab27abc4191eae0acaa44c2e305ce191c32b85550401521e019810f015a0372a42c25b2631520e11e822d062552062918e42a8ff03b4189547d85de4a6a7f1c2691fc551ee3e58ee528d151e608780ad01f951de96883b89f27149c2d3825f1f2600145885475902250eaa35cfb30c2d51762d18b109f935174a358d8928d63da47e49431006a51d27e4d4311f920f948c38d211b0e361466f93ad005e51c63e587b5257d51ae8c3946b1ed250c47e483e528ee39fca3894738a1651cc6a454779a9237dc6829195269237baa35d18728d53e4e8da8f93234551ae7b4816f28623f241f2803528d651d605793971fb151cea37890ca8e350c431790131fb151be2798f26a8d751ac96287bb100e46d46a3546d900246d2962cd47258a334aa35d46b0f761edc40387cd275a46d46fa546ba8d63404681840909e6149c989546b805e433c95f8ded1bea100c27993ad1f321f4c0a187891f5d5176a2e8c12a8d3098c72c545da8ba) (ReplayFast.packedGroup 6 0x1daaa67c1db00411a6619086988b570b8c07044638b56118c3d5498b8aee262aa66c46d0281398e7319308a997102c9b154c98816476a98ec02d255916a62d4931ca98f0c8c18954c58b0a18baa61d2c323b1385e2048e16a94301741ed875fa48e087493f400980123bfc3af549d8016467a3afc75f18591a7605884488c0f140c2338fa08abf158c2af850308ce116422a84e30dfa181c32d85490d3952160c380a89f5708847d553cd8c0e18342cb53638b4617da8b1c40922c51d7e0048eff0ebd438e1da90e29dff00ec77f52d190021052964c40924ab0ed48b1c45f25764cd2496d01324a224b2871d2bb082924b6717892c9f9b1a3c34584e48b8f09a436885c699f307a406f475f98261d7c2058c4319f21d7c004840918823f3461e8c3b030e495461f92c90ac6201c7a387d1188a3fde27b841c9f9b1d7c2058c43001233e43af84091882018c1db805d1f5e506c61e818728c2140c233845508b2029c27182790532181c30686fd07b6097ca5083e90a46458a3afcc4108321f2c3e88ee50f261e8c7fb8fcd19f2018c00483b725a201747d784b7076e1d7c01f815921c603d452352d19f9a33e40148c4108321f2c77292ad00124b2661e8c3f1876061c2b18f47188a464e3658f5e9f9b002467c8c411f9a464c20c87cb0fa21e8c3c98ee51fef3fdc621519380ba12dc03183b71f5e463e2148fa29f9b310420c87cb0fa220443d187931dca002402e918f1f9a061c2818467014e138c13c86eb2056310a8c7ccf9083200a43e587b5077a148c61e83b700c63ebca0d8009030e140c233946108aa116405384e305321bf4303860d07b6458c1f4469d8626081434e516394d20c4c102855f0d3b1a742cb4fcd9fee315267cccf916c53e8e0be92768ebf2fc461e8c3b0ebe433a786c0510fba3c340dd81b31e4609dc8194f2381ae0bcc33b84ae99f329b45348009125a044402887dd006a44240c2d2471e9a06147869259043a24ee21483de925b01443ee803500ea506c7a6822d28623c323eec03502324fd23afc4eb25a11d6640085c6898b0dfc1d64049a7ca08b411e8f0d1e99002667c8009009213146bb45c5877a3a142e244c59a6e458c5d28dcf0eb2372c2628395005200e46e4814f0fba02bc0af8fa323251d6673f84c59e4604746e583951fae00a41da8403125a1d6c3ac875f0f6a1e1c1dd842f08da058c91084b309d2143c3938737035e24ec2d384c509821eaa496c4031f9a002c022846d02c60e547eb83b7231e33d46e881471f5e24b4214813f06fa455a93dc16f1ed9473e2108e2301b51f762779317029e1f728c7c2691c921e44a5151639a6e2e949d8811d1e4600a42018467072a458c21783bb0f761ef43ca87611f9a002c0228191288202a41fc833704f24f328b1cfd719ea051c0b19221239e24b2852c57f07bd3c8e6e48f2319e93f9613c919e9faf041c67a4fcda22e33d2791c029020e433c21a8149231d364e39f83b095d70e0c384463d80ca019c07f822125b5023601f8fa6809330b4004ccf91fca02340248009062b102c6c54009811a3f5c0248b95076a002418a8d251a56168c31e8d2309d6105494287ca8c7b00ec20c87cb1dca1ed4988842f0c790c560468fd70092002401d8b95076a10643e587c915d63e043da9311085e364c18a8f23015e057c7ea90a505de4a5422e9217027e063c19f8649272e4042791cce122e6338a6c9cd93262e3662575cfd7011a01245ca803b0f963b943da9311085e362c2d1863d8806058c23680971e4612ca004c0090c7a348c20c87cb0f6a433ca42463d95d62e52004cd21172a106423384030f961f34772806b0f261ed43ae9311085e0fe42d080091f991196232863c801300a41de85230806041c88b92c91b16002c0048259028e23c405f834d0b853f366c58cdf0b463f32024c08d0092348212ac029255901260468fd724f6012402e803b04aa458c9b154598f963c2a9b1c3b7076a51bc7d784170b4e1f2c18a87b5262210bc6c2928519c2057c73a52bba35a1f2a8b1c4091b09095601d927b011a3f5c024805d076e3ebc214802103a6458c01487cb0f9a1f4c03587930f6a1d743c49311085e4aec6c284f319be169c1318107028e501412a834103614aee0b58e74a2c74eb46c24fcf8b4e098ca2c4ae78b4e5162146c6db26c5012693d8fd7011a348402e83b71f5e1164146804915ce107402e803b1e5e5184a0d80290f961e4c3da8fcf077a0c54102852322c600ec66f82ef03fa080412c81d327be467a024c45508b2017401d8f2f2836100c2338fb50092107420192370b6a119c02e803b1e5e506c2748163231901263e592bb00910a361468aeb862a4ec466f4ae789f2360a18ac77f1b050a3601492ad08aa116402e803b1e5e506c20184671f6a1064024c0290f961ed498883bd085e148c0248cdf007605ac17880e301be007c7818200809300a43e587b5077a148c3e6875d0f2601ac20185f10132041c88b92c900d22b9c5758d870016012402582590442467c933916306720c541464fcf9f021ed472d8d9109f23f3aa42d3b119a149ee0468b94a253433c21a814924f61ee27ebc08d1b113ebe1ec8ec787be158c1f4420d8ad60f7a046cfd7041a3ebc89492331a961064204841d290a3c9c1f6802904be49545888523011a4c443dd88072632)) (q (ReplayFast.packedGroup 6 0x53862d38edaa9bb1db47d554af903200b47868cc8a90b0fa447b54619b9210d467a545d88265156143882f905e02129afd0e90281498e206878f810a1dac3b187951c621e3a2e2c23b0c560ea42e2825905ad41fe358907ea2d7498c20c45c58b8a41ee11d8035223d1e3ea4e809e8b8b1e3c83d85c4a23f0f949af507b974a26ce01688cd881a45e22e2c265119a45ac65085070c560ea44d9823b0f1e00b488f803520f63a9c13c85c505f20e2c17981cd028602243b587670f2a1edc1de85232783526410045c5875218ac2838ea720f600d44d9823b054e0c3c18182fb03b2417c17982010a4616343a586c90b4e17128b5c8cd0a0e08ec3c7862b07522dd454b8a9320f640bc1488e2f02ba0742753c1131d4d42867179084919b099446690a0a23f3c345be50a1805a32b465a8a9582ae447a466c78f0c5608ec40d92a70a4610bc9018cad21ba31a45ba8a93022600fc96d807505de4f023c7c8cd0f1e0994023802d1eba1d9c3ae806501fe1d943e587b7254e10bc95794af0f8300fc835478f84ca42844668ca1055215bc01680850ece1d743b587951036149429492a70c56169c3e0827904a20b7c3c747c1805a02143b287cb195a4cd4657856324611e3e12882530016075419d806500ce0c74114878f195a10c454a87c0a143099485080470ade0aa40168f5d0ec61d9c718875d00ca019c474840d1e1a45aa850c265214115262a4867703f94e0e7868cb4919b099446651c3885e470a466c8cd075218ac283802d010a1d8c71887670eba011c03280ff00ce08840e782d502de09e4959518f81ce0ddc1448826a2d702748218b3f01ce0ddc1048b43104d23a685e8dd0919b428431583a9055208ec16a82791036148c2f8802d010a1d9c3ae876b0f2a141c4d9856f0ac6165c34f85a704a2094c00581d500ca019c07f831d03a208a40b3878b05e61e0440588cd068223a2850c02d010a1d943e58ca1208348cc65a4fe98eca1ed48204f51808e1d6c3b88f51208608849c14fab84ca02127d1c14d0d963fa25e0c02d095612c421781432825183634286870be9157e5c48435178101260b09448801301246c4800904ca0024024860d19be42846bb802d278e360c7d18b9524823c346c38fab1b162bb4574855f1e353e8e02480090c1a337c9e38d8321422bb4574802d010224b46c585a328ba3b6c2918d8704823e8c13b8fdea14300b46bb8d211e221d9c3db92bf1b0e1dac3ca90a1172a401c005804522d542867868fe59072362a7d5cd851e7b10248ed460d809200240168d77010a1d9c3db92bf1b0e1dac3ca8f0d1b16017441c8b95014a18347f240ab802e02aa786c40b22f1183601680850ece1d7478640498c1a373c004826b00923cf430683b71f562c3c5858ba51eba20643b38dcd0f6e4284a57805d1f5e463c2afc05d030e51842af9484a14309ac5d28f5d0ed61e5440c8dcd254e10bc40d852316162c3c1db803f00ba3ebc85084290042074c8b5cfe50149428602e946108b252148b5820505de045496d455f8532157a7d5c009009218345d28dd104d63d743b588070f2a5152786c00b03a63eaa024c60d1b9e3cf43068009005a09ac0248b0b161e24b4a2e8dd08093183479e8b0b161e002413580810a4e37340248cf5278e37247b480511e1a42820c2c0510fba00d4884941b2862061279ec0090c1a3cf46e78dd1005a34dc984876b29b71e8c9a253b789de4edaa60c33722b53cf6004860d1b9e09ac40d85231032373401693090ed61e8c5858b0f076e3cf480994db0c3e01742b18f4d248e3ebc14d939d01f20814a6054db9a6e374c9ef93d49e7b18340048dcf005a4c243b587a300a234dc8ae8fe2967b0144170460d8c1a3cf40048b3d04ba00b40429179254e1d94205842f0f96380c20e930709d2120c3648df11e8f05742574b3d805a0edc59e826b261245e4953876b0eca102498387a30f961074241883900ba3ebc7a384291f4637aa7a3c56309d2061c7e69461014e3d1c13c8299056a1c7c5a3855f1be52cf601683b716722cf4496805d1f5e536c2b1805d167a2ce40c39461290a3d1c14c8e050abe4c7c6f7876509ee3dea306c60d001200b4a6e826b29bf20648bc840b1bfd53763068009005a380c962c40b2975183679e8009005a0edc962826b261220648bc92a70eca102498387cb1bea017420e9109030e5214274848307d237b41ed84670c1a138a962c02d1bfa4b14a6dcdf7081252ee12e9178a58b44240c38bb5014e09e480bc25d1cc93cf600494bb005a09ac8bc93070d924a9c98487650f96107424184e9085e1024919876b0f46405c1db92c51a8635146a5805d1072119c2558faf1e9a491c26e82791e7a0ad438f8d4ca953429c25552c5801200b4a5d93090ed61e8ca549246a02f0024a5d802d26121d9c3db92bf0eca1f2c1359179254e48cc20e9307085e120c80b8d03166a2ccc0468deca02f102401692bf016e4b146ff8df51bda13f480b8e00a9b305847b254bb8012097400494bb005a021495387650f9610bc6828d4900ba00fc797941b1f4e5192a6bc22105d607f2a5dc25d21ba00b404287651a9237bc3e59233275a1074a5d8e02a87f0574a1f5271886a117c93854d586fa1ec2a69c15d08da50627d5c03f0102206c7d58f50a9a3054c3658f2c817302e40325475a8ea) (q (ReplayFast.packedGroup 6 0x103495641018202042419c875484a7094c5d282d50aca09941298f4d047600b404287691caa1e1c3b3877b0eba4a9c217881b0a4615bc0b7819105da1884901833b1b964c5c67a803f29223e9c6e442ed82de00b404287691caa1e1c3b3877b0eba1dac3ca8763254e10bc40d85250a52169c9ec833b05da2c7c58e8ddf19f64c5c0468dd885db10bc154802d076a372c98b82ed162a1a04511808d15690bb60a5840f27421eac23184610fce1d5c3c687d50872041c803940500d2012c17682288acb094c05c8d36886309948ed425384a6542416a433b828a041ca0294e303510b7e02d856484a7099440d852305aa0edca0d805d04a608ec16f936d014e0cec31085631f5e18542cb80f9071e1374733869f08b61964189433b85be029c01680850eca1f2c9d68f0d032237e216fc02d010a0174a0d87670eba1dac3ca92a7085e206c2918f0d04f20a3c14b8293233e002c0e990071a0e00fc31e8f2f00420bbc8de425385aa0174a0d82651036148c2b783b70476094c9b680a705be18842b18faf0c2a165c07c84dd1cce116c34f865920210b7e0168f0d0172352a129c02d010a1d9c3ae876b0f2a206c2928529254e3c3405c82a904f20a5c56d8add0b4e467c129800b03aa0cdc03392cf063a08a43c5833b0eae10cc2188cdb22b6355216ac80b174a202c05c82df1942099401680471eba1d9c3ae806704421d8c718881b0a4623a4310856305aa18542cb86ed07060cbc1d74b8b8f6a43da405c02d1016209e13288cc833b10343e587c90f9a1d94718875d20aa41240ce911a90170b7c01682651036148c786823b1d4218ac16a8cb50ddb158c30a872b0b2d0dae3b28faa820b0e641b540658b4e467c129800b03aa01940828339104d0b7e3768ba50dda09e42b7802d1942011c13290db1eba1dac3b187670f2a38c43ae904325660fb407382790552467c12982df03aa0dcc58688268ddb1bb44058b8b005a09e49314b8b817218ac0168b71145628a411d826d1e1a206c0428b7d0a461d9414a82910ac61f2c2cb869f275a0c4c8118b7890171bb413c862b0ade0aa401682651e1a206c042876b0ece1e543ae8b8b0ac6467c00581d500ca3b0418e82290f161e04405891c971700b4786929d19691bb605c86ed1fd640bc5d68b8b29f20aec1cc88e4a05f3fac376902f057a53e613288a29fd753e413c802d1fd5498e1329262a9f309e494e8ea184ca53e2376c6ed1d422e94817c23b04f202e401682651942436c7ae80ff0ec638c482184131ba2158c81795109d4309e40168ea11fd709949318b749d4308ec3768feb0ac6099440d85230b2e43b40fe82bb29f210347504feb84ca28de01688cd29f91bb613c856f055200b431082bd058616447f58a37195609943764a37805a28dc5b98bab0b4e104c132882e946f099451b88a10e3a22b2a88cfd71a6d3fae13c8feb17724a7465b4feb805a09948ed88a1115a1c747aa4e718dd63fac38b8719121d1c2e86292491ce21904385550f8b463b6a51dc15914755426a84935b176d54360888184aa171b34a5a5509805a541e1328f0caa0b532c40887d1246502e605c950382fa3d32a80ce8527b553ee27884149daf41c476b9062a95f10443d5544f8d9652d29bfce0110722ee28b8c67b22e1171672a849086d3015c1ee410380360f6205cc265103209941b480b90b8a00b4a7a8ccb020631ba526d4af1951292e5268a4b0625408e89b845907bd200e07f80c886d302e42e2826506d2206440189b31bc9200e366802d26fe00b401f944f176608e4811842f0776200c3dd544f805a436c95380ff29fd4dfe0a1937ea7b7168c2df52db82ae342a903c047240d40fe34586148917117c2454f51a89e48ca796c01f0032038a687c15102ae343a754c3ef09153a867ae87651ea12c8e3668922947702bc81f4465952a372205cd07b01710dbe177913686d3099475442db8f260942081c6cd02a24dfa05cc2650b8a00b4a7d8ea90172119407f810d21b628e451d82db0c42040a16dca3b14720434750810397562a5416d8ba68173374c5d28f5d0ece00b43ae911b0ed61ebc3ca8763254e011c366856f05520ed42d393d9161a33d40a880b9020602f41b481d506d60dbc41344658ade0aa401684650c421bb43668a37175628e42d38a3b152a3cb45d38143164311b49a382da946f3d743b58803900e0a8a376cbad16422c8c6f4918f1eb9119611d82a9005a0ed496d86cd27b6155c2b18dd10b46104c54a85c316221ffc40188090a5214943e287ab0f6e1db430685f507763d7437686ef083e28dc23253db847640be40d92a70a4610bc81752db8ade00b45d68b2116463d748c7881b254e37a4291842f0ac640be9ed92da9d5353ec65042db82ce00fc236907d015e0b6a750c10d022a08ec81785631d52411489b8ea0a9ff10bc83554fb805a2334a7d54fda99232d2a7dc5c529f300b465b91db0d9a3d52a7bc0571c7d53b6344868b0e9153867978e2e8b8b1714a768265005a5384a7ac02d119a3732a79c7bd0eda09947ae518f8826011c3b187671c621d7404e809f231e01928eec02d23b953c6a7881d0a0cf0a448334ea9a05e3aa2a78c0ed039953b613294eca9df168c78b54ed8b8a206465854eba72e0c4aa74c3591139539e3b294e58f964abaa71c151017a0d04032800b2279) (ReplayFast.packedGroup 6 0x459c03890a3158a06cc7b44071a73e4d5c0388fb7aa1a459a038c071158b091c02893f91ed20144018826f21464e7c0938021299e08648b380ed047246141db8051142e28b41ef82d7064e388c16086450aa9091e1238fb70062014403a90a31ed203b45168a17064e09bc82981fc8e8b39dc2018dee80e301c4616807117e201c48c2930d1f0e09e483d8ac5032a00bc205939f187e459c11c92bf0a4e543c08f87bb0f6e096419a832d100e20443e682d727b640ac20a862d0d921bac2748744958b00bc61e8c03187e51c49d64ac3958a2b0c189535780e2310a986d18500e231028c2d26b0b9145ee01a87d4a2832fc48678c3a8b9309c42e450e18816102462a4071a4d601c24a8d1730f91137632c864d12a101be03794e080e3090c130916701fe08e401a80711f0e0a4c147915f0c7a00b4028939f21c20214a0d8f4d07ca1d9c3b4943102de03b43db878706260ef41968335064e148c0fe8201237a0af410c81ab03520e641ef84e91c0a431426e8748a1c301c48a04a47a6ae45ea038c07104b217267c382390486438401a87d522ce0a4c1478051273e506c7a680ed0626293419381fd1cd6174c2e483df27b2509c5234957805a1d943da8083077a0eec0a1918480e3461c11c80351f0e090c8b3807104e20a3c040938702da052c42e407184c201c4138930d048602041db8cd502da112c4ab530d8486100413891671f0e0a4c9d9819508ce4c3497182d727b3047c19383f90b9207f29d9c03522ce3e1c147938784e2506c7a680ed149a18a4236850f270d255e9b68956a61b119c200850126194e1e20083f90b962f029b6d4b119a54c3636e8bc0a5fb135422d4ed789f24ff26eac4fb1ba93aae3248eaa94033b5c55949ff887a02c406e49a1940227fc2ba89a0a59f086407252b3808e445a931c3e910cd2c860b38b20a453472409f51fd886a37ba401c2391fa607f482c82eb100546f60a8814b19b1450631e8d48a24f0bec09050b7846e08ac1894b158296055c6a94115962a449c08a8d0321ba37b258acb152282449c200826104e200b404287670f6e0ef429190b7101637fa8c2c523085e4c328a0d12719612c5658a9127969a0454890c27121c1113e05a844ea23f496410d8312a1c3189c11d8545285a500a86dc2cf217f0bec85f4b4f8802179ca0f8b4f096134fe31e82611a7d3fae05d83ba822b3fac08a826129e93fae7f582470066447a766cecd2726074285fc2f9054d3fae5a6811504c23fac85f8ba482170c740239043013a082408550bf805a436c9538f5d0ece1d743db83bd25420c7431e86691eba1d8c7188627055242f46e885af209609e491490bea07302bc0ac813ea05f503c5dd84f117853a6e74d813a9fd709844d981149f2b00cca4380e305d20c4a72bc30f054d045608a8cb08acb00b40ab8e571f2904561308b4d0aca328408a8cad005a02143b387b7077a148c3b287cb0ed239543138c7909f20534760d3b30d923b022b2c2610aca2d327cac6cf1f29159608a8ca1005a021465687650f964cd43e78cae857310048ad8f6d070e159208ac115005a02143b287cb0572328463c93ad195d0ae6953842f08ce31e40a5816105713b0613885e685731004259885d0b9e0fe208ac02d010a1d9c3db83bd0a461d943e592a7085e189c2008ca1022a48cc15c8cb49d4306341894565867e1ec42d985e4857316bc85b85630c220ae42cb41158c4e059c8ff840121c2045476691fd0ac9377e1fb84b29aab102c6624b4d84c22d3431e8d3f9366373a405c5ad1015042e0738377021534f636784929a2310449034b4f82864e1a5a6c63d19652c7e057815901b52c5631e8dfc95bb1edc3e692ae95b70f941ec4ab5822600cc02b807495474fbc1de4a23a9ce020a0d1c40d005a067420b819f833e068c903464b8c961122474c27904420b3a31eca2300ca02e401682650c7a4e7c5518ab511d12a8e032863d273e0994511802d29bd18f61328a23005a18f45518ab5829602243b387b7077a149c6e64aa384ca288c0168819153f2334658407d806601e48a0807c8c7b0994511863c949b1f5416882d706fe1ff49714a23a0f601923abc3830c250a4614887568b570ba42d548e99a7a543c69f481b8d1a1a242ce480b805a51723eac2e305ce07ea3abc29506251d569d38eeb24191bb609f8681816a196a119c23305a1159672386a50cde12ca19dcf6d22b6449c02442d585c6531a129d18504510196890806504a63732146c10705a90196129806504ca20645d9406584a600b41328819254e02143b387690eca1d743bd87870f960194146863d275a029c0b7856506761a022b2c63d014e00fc01680850eca1f2c9d687691caa2064953842f029615940c88b4f169a3e9c70446818322344231ec8190172351a19cc05d045615ac81c428d80ca094c132802d010a1d943e587691caa532440c92a7085e0ce47c293ad0342332c6608a4d15422a9431186f70c260fd41fb814b25fa159465d8501051a2f022b2c4f908c31b449d94339805a02143b287cb103202e49578c7e80cb094c132802d1032532405c8279253a019414b8dfe80cb02143b3875d0ed61e541548a9f1546019463f41a1810a1d943e587631c62103486d904903424b52176c02d028a041c78891190ece148c3ae877b05ab01a4a6b94048213))))) (q (q (q (ReplayFast.packedGroup 6 0x20eea2b8e871f02117c561883b007a519a561c45f06060c0417b8305076a46548d68ac290772ac45828107107646b2a33c30306020bdc1828f2f008a445c98b8ac2a1632ba493e8b29266a1f2c7c0876500e2519ca388a4f2162289ca64c0390bdd42c690690b1146a531e21790c6a8e33e0498b546795d249f4594840924220b9c174805d004200e4534545780e228fa97ccf11241e28ba93ec07105ca0ba48ad846d0a8205040b1816f14d22ae40a184f30056020c3b487870356041c51f515f80564ba2847c2e705d2423a8a7c1630a81424e17382e90066423a83cc47324f9416e02893b2a02311cc0a0497592ea0d344b44e2b87e60502518c8d911960d0447349f98246036a2a0c46d2801147e06e832701c5119620090ff0dbe179a1d7c54121f9094e71582488097404428f8465009628c41d7804104a64c8c3e5879300ba168c057819127c60084053833703a64be21d7c05d009611944fc851f14620104797941b0816168c2dd85f1088641441fd846722a6148c92684190a2e1f2c8af8ee50c5a16fc12486c904b212ac1d783df28ce3d321d7ce6b0a2a430416782fb060e0eba808d05b08c9147e4fc804b08ca424c83c85f1298e4c8c3e9878900820174057802126a608641ef805d008202bc0108f2f283616eca679011087e111c1e0865b08b611dc07c83f90a3e0502808c05d00824042849d0791a5a17c403894c90f961d94020805d015e008410c83df2126050c02080711cea10fc98a50798be201c401f8fa780ba0fa4972935328ad27e6a58804b08ca3e9c82d83e11e2651c402e83e107b6155c9728f1300824c8c3e88811299609e405380f90a16116c21f83cd0afa27e27d3c04b1f4e28c62dd85f129b2101c0c893e31462029c32790789f4f119482d807116c6012c232905b24663e9c8a78c1ea9af003494a514fa8e21f4c3c487cb0f6a4c44217805d007e4046797941b015e4e5c7a680af007e05bc80882ef01c603840a1914e9f4f48cc60f87cb0f6a0174a0d9311085e00fc7978fa6a12709b404345c98a46424c255446588ca1722a69c7632419458602e941b045608dc8b053c18a4610bc1e6446588ca30b21e1c14f078545868b280a288cb012c012916127820094232515f88ce140425586db22bd4f069e094dd1011458631e8d9c946311cc0c893e314620fe237dc74b0e8e1a7c37d8312a26300fc010436b86d64eb2025d13100e2012c8b08b62a3f747ec92654c9a75a2ec2025d131009634b45f845f587c248aa1b5c36b0f95012ea58804a84a713e461d404ba2624c34a638253029230ec898804b261a531c7a693230f9a1d743e485f5222e4934006845d252917d602e85bb0be217d41ef80f923f7116c32891fa8beb531c99187cd0eba1f4c3c487c9222e003494a87d11022155c2fa8c3c84a74c8c3e98789020e094aa63c4f3187951c627c84f3188d44c667a85c9226251c4a58c1911e9951c60838071023a142c42a8bed97da372a898d1311859517685c84b2a89f146c2b651319e9a012c89881910be2041c0a28f110ed21e1c3b3877b0eba1dac403805d2836009c8c5842f289e0f7c32682530b4613a4780544f9e9a16ec2f880f908b6194432a84270b724932a02c04300414c5622d80f91e9944c60388ba519ea012c1f0810700e244c26f0cddb09de3782915c54b24552fb62778dc884a750b40d5406585fa4fea025c071289e012c0328b9b00e2094c31e8b5a84a7102c038802f255a2eca032d44f00ca094c5f68d2d804a541a129c06504a6513a2fac4f3020e102c2d185f509821ab60a381aa80cb513c025840b00e200a4032828da55a30fa025c07100962e6c31e8d2c8097513c0258ceb04a74c3460f404b80e201945f88029081610643e587b5077a149429493110f920ed42d184330f561f343ae85230f9601ac0258259028e0a32025c5a30fa2204430687cd0eba1f2c0358ee50ade0aa42e186ad028e445c025810700d2501498a8252926b112c49a544f985a36740388064a85b05bc7a65427804a45e2a07c0251e194ff60af90a2a7b30ff45da53c1a0a2148c1368248a76f05348f3939f8f964e1e3b2936184c2021a95ec54125794a1610c81fe9e474a149b04317864e3c8a129c31704a54e060c880a8a457010c1fd83ca904b18a47db4783904a1e0a8b3c7cd24653c061fd903d00864b74291853f0b7e403c780516180e24c345c0515fa4ae196a815d22b1002513a7dbc6dd0bcd34b60388b6299e3150c1e345c980e22e92249c31f04510f0e3688492848f45cc3ed93b680e3457c1f193d928363edc03883e322bd090e7438db080e301c401a8239048617248b08071006a08e412185c922ce457c028939f2056428c73b826f048e3e1c05191a9051e03b41898a17064e0b5c0fd81fd03b608641e193f907be191471145c98faa09bc5314243a2be0f8c0388d2f1a5a01c482d824324661f2c3b285c919e1416e9198f678f961d941328f669a5b457c1f18239006a459c0388afb1a5a3d349238243145a09e49c385c9064e00ac0a28da527020994784876b0a461e549e043938726416a9f7c33729a54f6e0af8e90a7b301c49cf8db2a76700dc797495192a24cd29c3d27319d14d5e27e841aa61b3c4495fceeb2465461603a82fb1459414e32886e0a057307c038c24300e12b16400824880e3) (ReplayFast.packedGroup 6 0x48dc5244e35a166289c52e8227269e295c02e80a504f2096c566c2b30f3a1e7c3d187930eba1f440338419001638d23fdcb29159a0c0c93f8a3f0ff62aa48d58af88ff7102c91987c91c621fec549528ba46647b4841526f84ba202a8e4c30324fd2b365948b39159a2bd67438a6895432bd455091ab881a011c9b350b3805200bc5174acd8b5e194c32391ab04b247242a28619159a42cc2f384010dc5472612e8af4a35700b404287670f6e28fc98891ab0c322cca8d5cb330b5e0c042b18acd0c1e4c6ca044b0585ce0ba49b5454182ba15022d5c1130b552b660388008954f2364465834d12212a1e0ad8f9894e72ce402190d320620f84423c30305ee29cc423827104951e461fe8790908f0b9c171855104011e462a183e107950ab60c08140834f392413e879105650696275928e8347068c1548a87055a00240d28b05034e010c79741a780ba0ab20d2c2ad2862068c553826b05ee0c1417182e9034a1f2c3b2808723b23d740428143145e008c4fc41a583460aa45538a87055a0024919841d08324ccc204826b0cb201749238f4d1e5e09e401180850ed61e8c15a91ab24de0f7c8e4860107f2136c56c8e23034e06940958846a3930b9417191c8a4df0b941718605239323741a088cea357010c58342ad9526068c13d82ac94f71f2c3e487651c620d82156ca87055a068c8d5825f04ba29ea8d5c2ad03460aa4543830306020a7413b889aa2ff10348e8841a95a309f4568509984f622fa25ac02d223202140a184b4959b0c0c1808659060a2b32568c27b15512a1e0d18ad1072a0aa4543830105ee0eac80885d911d52d46023933e959b158c8d589a8950f068c5688a8705520c0417b83ab072a2282543ca87154f0ab453443eb89f200bc945843507d649ba543c25d03450ab655882ac916b00c404942ad83460aa418082f707562d4432986471d0e0ab4566839521310ab674381a305520c0c1808009053a3a1c0d182a906020bdc1d5803b16a2195c32382e705c622d410181fb0aaa162c45f88ab055a23aa45ace8716a209640d182a900120c0417b83ab0cae194c32388b5239209ec2dc8aa7150e2a841ca901122fe23aa45ac2e505c622c4459834111694726154830105ee0eac329864704f609f45538a8715522a841ca9011209645fe30f86e0a29f096473e4b5183462b441ca8b5105520c0417b83ab0ca6191c84cd14f0dce404617282e3118f231c469834d11dd2d4601e827514e521061f7849085db195c32382e705c609bc01d93cf149e155410141a395d20bb456881a310812d2601e8f2e908321045494a4f84de00ec8bf419f881a00940ce94e7082e067c82a4841965221048e48143149e1d8c3b28e310f9628fc2068047213244d40b78b5123ce2d22527c14320aa021c1368a4e96a30b9417494cc965300d4847484194d22104561c26f226121065948e31202210344208a45008e5014824484194d240448e48b29081a194c32382f705ce0c14174815f02361b9c42080451585210671882e505d2027489a816f028211742398a4916a22af42d386d1020e21043d54b29a0221f249d38b28a023453c5344ab18062423a0d1cab115d22b44176901103464ecc8e4c301060a0b941748139239250029d9c0b702d9404657482ed15a22ac40d182e505d211b40a0816f1446404293ec261105d40465348f110ec638c4549840d01420a1c5a04a6f84c2202a511c46d28ad068e17281a322b6100417282e914b22a14206854108da050c0a0816f04c2021c3b18e3101420a1c7298ac68347068c93e8a2314de2ca420693a7029a1f2c3e487651c62020c04380010046096404e901114e70b9c1718551040529be20682e5144e29645378a63274e4ecc3e480451c6229ca93eca2324fa289c8498a5894e744d404e8a73273705bc9f1527d8eaa2914903c2712261288e51490931509068e51182710345288e5118b29081a0b948f49211240d288e5468a9914ae0ff4908840b08122aa48958a9a83470b9c17181a3150a2a6452b814d2232148c01f8202834700a493e8a6f0346288a93ec2e50eaa47a4903ca5902de05d49f18a7295630bb45688ae904e649e45589467273609cc93c9467229e1dfc083802915321034023927d240e501689a816f16914e6ea6e803b280a4e6aa6ec2e505d253749cd8039150a47a40b78138a9bb0b94174815f150a47a40b78175028211cc55e54679452103457f8a45251628bca2cc03902be4e6a57fc16322292ac693c827328b22a3451a840d008e404482491e90ee62bfc3ae8a43222e2ac2808c2e505d205bc0ba901116015166a2c840d081644945545459a4f228fc549803d1e5e01141398f0728b2412489a816f28ce1d743e693a702c62d2617282e920222d22a33c03d1e5e01141398f07222e057c55c5459807a3cbc02287731c621d743e49117274e5016594816b157149f620692c6a2ff08ec3ea517b85ce0b8c8bf5131847245ea176cad105da33c617382e900ba501241dc3fd07c233c2176ce3d10762ba48988071296229245808abd14e649f4176827116a1515e2008e52a5f31d94a2c513185ce0ba402e9130a4fb18f453950b1880639da71ec2e705d20174561c03b004120ee279840915d201c417b830524fa2ca499a87cb0f9a1f4c3b2875d0f1242c408d92f928ae20ec52c942d1c79)) (q (ReplayFast.packedGroup 6 0x48724d2c447125519564ee834113d9190e32a86430891268e50989a30ae22692509c5770aea284aa91c42907aa00828d9c33f015e11dc8ab5145805246ca29dc53b228946e6239921721ce064c8dc5521887e111c87f521f8f6a487aa8fc3fd275d54760208790aa370004956551987020eb279ecfb31e791e0e14d80a888471094211813e82f30824155822881d303a40bc87830d2d3fb61718325062515fe2bf90c093a71b347f649cf86c60d444e7434386860d741aa89d2aa2f0bec1868122a3db44d48f693acaa2b00dc1f1805700f5519e38b9466a20f10048834a4b8086292a423c043108d0b7e11782de9dc306d4770546f833651ba6a8c4f91aa15076a0d941ca35f057c8d74e5188263942a7ec50329f9467629e919c8b0f0cbc2c35189815e46228bdc04322f50bb674382ec8b5700cc2d5515388de454a939d05b24e5181e0c48606a8f3014ca3c5513802a465aa01c66f28292c6e13894028f4f02f458d449d8d061e9a24ac49d09293c5689b8f14a66f103c99b518b804e462a8dbc03f236d46361fb918ca113097c844550f8d7a0fe2a86c79b05655426057918913213ade75b9260aa0f19e4226506b88da01042218f6d1d2a06ec83554fd88ce492aa7cc0af02be11cc0b7813aa4a3104471887ab001a44d285dd01324a242eaa7bc5a3081e17da7bdc7651ef54e8e14a839d0599422e000800527453d161f180570482152c7a2908b265d0b8602b82e0a9eb0f9c7b745359d0e2b621d7c535075d46760ed85692339539e36e941f220d479620c91e5223550be0b290a2846709ac4664059a09e016414b8621285e08ca0d0c0250341538e764829ca9c3183c7648ffea523168c94854df8caa190c22651a588264692980c605260151561329454a9bb4a7c85c54cd839207341968120a92f10349568001247d287e86e8d0492d3005c00d80788c97192c4b4948294371d3c50d94970e2e287aa4bc70f13e5287e38e8a1ea8cf1c3c38a89eca8af35ac6c1843519bd1966182865908b50afe15f832b098951162028a86a863182410e944ea10f02bc84351078dba441aa04c523125549c60aa9270a80b24ac78385df09651e3e135827b0f1d4f769d4925aa7ab47e492653b380ae0f6c28a8078a74b1e8c15a518f8ec638c4841918e90930474424536b802a0f22830c50520c14d9e7e18f3ca0db13e48f387cb1f023b948364fa384d64ddc3b58769100e395484683ef1f454bae12f827b211a51149ea515989b245628f1c0250111460620091e2a0eb19bc8c045878e76161c3514991889602bca3e864b12d200d48168991021e41d41894991889602bc73c910b0892108c975464b8c7e192a4b4c6590c8e11221abc991131a1c544c1434586ae0d144b489610686258a4b4c355069225a298dc4f1239103be07680ef014548be9178df309d6374a978c70f11dd4a3e7388912a45f13b42788dc8a39337ec6e584f71bd546762d88520a24f0c3489350b5a92e1dc2859c26510153cf61fd92369d1b02941c580a2903b3a3440e8c089d1b3a3462481451a153a360a4814d17ed38d62a8804303fd2e2e01a81ff064a520c8169494969705947cc4b39807648ba594c04727491a9633786a495f309749bb4acd83462bea54dc3f507e60e0c1be86c695330f8ca7b4a89951202f40d18541055a2a6454d8ac7a66a1f2c7728abd8da20a8a550c043047645ea544d2af0f9602f41748765081a09947d58087000e050c8ce4a8580ba0f6a539c3ff1d19292e17187fb108d02f653980bd15f92916323865905c60ba422480e2945f48cc3e591790f2628860028e488bab103482140bd9672175405e802d1496291486e8a8904c202140d1819b05b20b9c171920704e2080c01f8a2f14424bc45424a899672175452580bd148a43740d182e705c609c41019235007e2b1c52cc261005a102c1da8085254e3bc43b1847b21f5291652c8b390baa292c05e8261017a291401681a30c8e0bdc17380850ece1d943ae87cb151248cc5a5827101ca48d411092a115312a262a081a2948b00b45228261080202143b287cb246642d45294a599672481c2ea4a4b9672175429180bd005a0ef43de876d27b90ab623982e505d20ab205ec2e705c6481c1388e87144e00a45258a7f24663b643e587cd0a461ed43ae81fd04064c44110803f269e01a452c8a57017a0b044674a4b83463a1c1719207144e00a4138923514ae10349a7841904421f2c5c581fc8ff709c411d854503f917565948b390ff62a242ea830306020bdc182803f0a8a292c5828aa095130c0c17b82e705c600fc52482030442092c12c8275151228cc513802d010a1dac3d182b304f209f48788a52951300a49a7830306022c1414e8a8921e22b445664a5d8d4a165a2eac30305ee15bc12585d514930b9c171803f0401175618182f70ade092c17382e505c600fc0fd85d50bbe233c46e834d12451fee5948b3906060bdc3fd856f0496292417382e3007609d40fd4a49a166292455e8a2714ba089c9a791c914ad2af652490b306060bdc2b7824b157a09748bc88cd2392102c5544abd85c62be42058ed922f2148c12c81fc949338d45748a3f1492068c9b8928f150a029c12e81871e7a2af2947c5af21ba491c54c825d080248dc79e8a9a949316bc859827915d2405c51790dd04ba29148bc84010812) (q (ReplayFast.packedGroup 6 0x315c68b93c71b81006600c8945064e0b8c0a182bb00b6161c24982f304260d3c40e863f0cf60e7485b89588927050c4a280cb2732456c09f81b907e6124a2c3c1432145016e15d814300fa251411d805b0b1218ac90d8958869f0c9c18b81c5023d048e0ec81fe80b708ec0a1807d128a0c9c1a7867b03ce16342a282f30b0e1924345805b02461b9c3a0869682470c9c11d834f03ce19ec179858700b619240658545028601f406b84af0dc20ea4091914c8b0f0c9c11d834f0cf60bcc0f382bb05a20dfc4c0434f85760c9c1719203069e165c33880e521da07643fe434f90360aee4a2801905760b241a7839d03720ea412c814301ae50fc09e939924b60fcc1fb8fff014e428c30981f704e2253c2c3859d02aa31346238e3b189d16765f989fd17f9161e08a8a70869f050c4a28327069e0fcc09f80cb023d048e0368122869f0d3c0a180d72892124e193811f0286251419382e301963a2c4cb897f10ce0b521a7c143128a19dc76182710196456c09f84770dcd016e03e832700b64ef203ec0190552251406b807d05920b0c165859d1df2124c88e83a921da0d3a249c2cb05860b241548e3f1fa6161c1a7c829120a22cc4568493114a0d3c46b48ad915a0d3c46f48b391660d3c44d490591060d3c444482990b621a442f887309270824249831f0cc220a246dc4130b4651522cec07d0cf60bc42ce4867a73206e481b80d48b3b0b2c16483271fa638fc090411b87ea377a03ec07d0c7e19c417882e3064e167408d801910ce0e7485b88db12d2048246dc945003201f433882f10236167443381b9142e04e2446c1f50041219e50b90a3103a219a08dc945064e285c18b81c5023601c411c896901aa3a7203ec32700fa20d617989451df206e49cc459d8476167c2ce81f71035130e4898905098621f240dc95d05a11ace344868b0e8101f603e86b28e7f15142cf46b3928a3be49718327132e0bca03ec32700fa08e4091407d803201f440d8b34873f01c4091407d864e0b8c1cf82f300fa447200cc56f0d4e006206ac381134d00664a28327003219ec1798ef901aa1a5e90d939881ab006433d8ef907520e7c19382f3019625140918071134d016e0368946803325144e089e70592223402d80190ade035c1718fd31fbe285406a80d105e207fca6781d91432246c34b81c50e7e4b8c90d896b1c7e4b8234bc90911b61c542b786b3149a25244af897b063e15d433086971312208410c88350be21bc2526c2c9069e22a250cc68b07060b52109c32705e618fc171921b03721ff40ec8212942b0c9c090832705e618fc4f382c90b02076416a839d023d280e38d8e0e93cf270402d82d1003207dc48b49c1911a016c161895d112a15d448e495d86fe1a3410e82d4911b22341618920911b251446f888d12ba22b24cbc3812731257612688c0928f0714091488d803207dc1648a148fe706fc068811a80b707c416589170033251406b832705c6148c00c82cb058a08e4115805b038a0e740dc81bf075238a47f68eab1f9a1c1c3f9863f111a15c45018997143212fc598488d8ade0fa44ae90c70dc1016e00c82392239006644685230032078c16489a300b60f4c9de405b80b6473200cc05b128e006401f8212928f148c7ef8fd3111a016c2b780d7064e0b8ca678947023e0bc44e0873f25c60e0c90d896a938307fc0ec89a30d1a29324b5c2c30e7e4b8c288850f0616403c8a990fd09ce18b41e8946a928f148c0ff81d9128a251c90d896b01a2285a4b5c52312b33f7c09c494780b6148c4a280d705c61ff4346863f13463be439a90a3095e25fc4a3895880b725140dc81bf00b60fcc09e405b873a148c193805b0592279c4e0495d924e0d441a988de86a325741a8896a911b23e42bb888c93cf3f4c06a81ff03b20b54118c68f04612706179863f05aa07642c0812080b7148c4d1839d0d1a0b5410e82d104e209640dc805b252e035c4a781bf21460ea40e2856f064e27042b582f31d860c5c320870507a249d44f3894106ae370470c8e0f12fa345a4f3c9e714b62d34538c15702a233b252dc9fd1896149c61049fd82aa2fec5f7902b17f1279e6878bfd189e31844be8c2a9383044c1f4499f93fa1fce3f988f492b325742b88958929b15dc4e04947929a0d441b289470aee25aa4a6c99f069e25342bb8992933f279c2b9899e934f48a409c49a39346269c50a4981864e0b8c89b93bc890f122424388fe928b0c9c1be833f1d5626044a281330c820bcc06a9396930354ac77c497f92fe296c0a78a7092ff055c0a58ad6928b54b41be952720ad250e1be833e928325044a1897f0986261a4a1c4bf097a26024a0c943128212ec4a2405b80b60a3c054552d864e0df4179952b8c820cfaa94c87512061214488552580562a52613c269184d25f63688155086a25f2a56d4ad04ce09b46cb54ad982a09a46294213864e0bcc08d867b0b01083e109820f277b03549de540584265492993d327219d0676012819ca03316dc1fc4ac5958a48ca256c467080605ac8288443280a12b4a56850124ae4062a93c3f3236534460ba8d109c6738cc89a51eb813a38c43e493a68f6700dc1f3854b07991eb63d691eb0f56201c3d985bf09060ee2a92c20f0041146628c80208d7b1af4381521d8802119c36e9181096210bc0a193d0a2e70ed48b94a1387ea) (ReplayFast.packedGroup 6 0x1f2c3e887651dca1e8c8ec94b50cc2295a2c3c7c92465130605e85bb0012161a1b8c40b0b461ffc3e2860d10121e9471882811ca2393405082b506360dc4a6b84c10f521ac441b46618816168c3068e310502394472680a1056a0c6c355837129ae13043d48836892700d4a484489873e2c2c33d8ae9092612245298a290d261ffc3b1866123b2289a330c0bd0cc20922349d1d3017912262448aa9008e2b4491f4489817a503c91987cb0f923b9471882492106148c2448a568a63144c3fb87e50a61124e1cf8b0b017a16ec317867b017a16ec004917b160e38f405e85bb001228d401380991e1a124a33dcb0b073e068c05e85bb0c5e150433d8ab88d07169c79a467b8cf605640d1467ba2f600fc52246618a461222249ca570012298a1cfc4931d0e1e9c1cf82ed09250e7e3308493073e0c0c17b824b0cf61a0c58c467b85ee0c0c330839f0496124c33d8a390d07068c01d8667291119ee2498661073e19ec31a82f70606092c17282e3044e221c4448341069a222c39a88988cf728cc57181a324822b7c333c15b1d21198655884928cbb38b49664657881a509a249ca69092616de5448b0a8b3b010ca484493892616749ad800919e22b7a2cec5bb0c3a13fe05e8ae289270e7c27f85bb017a2c64532859d092601742dd80bd14ca4574732459d8b7602f4028905b15f600b498f876b0f4616748ae82b28b3b0b9c1718221006a3ae40fd44ff85520e7c00484ff0b0f416c9358acc89ff195c32384ff19e2155227fc4ff05ee0c0c154824b001252440218a63146a14ee9ef8e6489ff0aa40048cf11605136612594888987225c4498571112112fe56c905b15f5124e05e8a38891300eca484485881a474420c439f8c32187c31086530c8e1b8417b8301075a2ba41cf8b46877f23441a088e0873f0e5c80843779e4a00541f0909107ea16dc1e483cb0842151a0bcc029008e103420c923f02ee4d3c3e48209063a38c40bc809d0f160dd61bb80e70fe90dce2a6853a86db13647ff431f921e2444387891285bb34941ba8d22859300b43a883be8577217c2c3885c80b7260c02d898c81d300d4074420f80e64ca2103c5a725d507e6206948a82ef10348f24121801235ca074c22d024503561fe83ce81970d449f584e280330c9c06a8019041e08b40904019864e006406a894501963b0c18382bb0755032e06583270032035418383ad128a03a439d817706a623720bbc3270032035418380e9075a1cec49140e9928a03a40bb88e1128a237c065894511120c9c00c80d5060e0eac0e2894511b2251400c832701aa0c1c1d683ab033606e424488790e1a124c41587eb09fe12fc193801901aa0c1c1d6894511c61cb446e417781960d4c193801901aa0c1c1d581c512220c9c00c80d5060e0eac0dc887f019603a416e83731132251400c832701aa0c1c1d581b9037e4e644a28019064e035418383ab037206fc0e280d7095e066c1d6820705e6197433d84850e1a04e409e801700360fcc05180911232249c2bb86950d060db418f88210fea05dc1cf8bde81d3035c48180cb128a035c1a988d681970c9c00c80d5060e0eac0df80d710d20c9c00c80d5060e0eac0df81c5059207e406583ad03722514074872d10e10db634987e909fd03a643688730d92130c07442c983f2032c00c80d5128a0c9c18383ab03720eb40df81c501ae21d4394886d06da16720fcc3270032035418383ad075606fc39d8870819715bc35380cb064e006406a8307075606fc16440cb864e035433d81f905e6032c9cb463f87a6533a1b6c8690cc221ca074c36d01d2218a2cec86306da21cc074c0e910ed16361fe906e81d31c5407445878556216a261c6610cce264a249c31f136d0b2643788730aee216a06ac2c90702251419380d507ee124a06ac2c90702251419380d507e6124e249813c8977096c60c40d5864e0354249c1bf27210dd627784eb1a3d035600c849301aa0c5e0e28d9281ab251416483810272496c18b8a1901aa10a44a0436d90da216425f887681ab25141648381027a04e49cc846d002e496c21480d481d31a4c419837481ab0c9c179867b0ce219744a28ec3062e0b241c0836d1432006406b811f0336035407481e90bd903a6439886d10d6216443a885b0e360c7c07440d5870207141d0809110d221b443a827701a9124e4a282c9070204e4193939905e619ec05a80171d86496c18b8a190032179408f81c5012209dc7118941295a217218bc2c9070225141938143062e07149cc811e890f51bc6a1434f89e645fa18bc14305920e0450c894501ae0c9c1a782f31d860c5c3228487027204f492d801707e6024471182d5188e054468444878286121ca94439f82a231aa1a7c94505920e041a74357a4ae3aca1a8c3f309c50b5626182d5110212ec43d434f82864e6216ac4bd097e241a164c32700320eac16a863f10690aee0dc81bf2731086e051829c84270dfc10d82d4841b48bc8e440d589ca25041a88483140501f6030820c80b71c6c4c7401980fa251400c805b00e6428c77c80d10cf609bc73b82131fbe38aa02dc01921460c9c3f94019928a0c9c00c80cb01a24e640dc839f01a90066193811f064e0bcc33d86710c82191431f8019128a035c17181c5073a06e40df83a9287e42dc92d813d0e0e2564711914904b20b244a083571c1e)))) (q (q (ReplayFast.packedGroup 6 0xf6c1208a051c7e264a174c30b05d2496c05a833d20d1145e1748113006e289c77183c9143211042128467249a3ce428b815d0a8d289e00d8113006e0fcc1fd8a2703123e841ed807927660f34a6f82411409289e79f82e90036044401b948300f12886174801b0222046401b80791c524d4250cc0371dc60f2433c84250899285e3229052942b060492d4a11940644ca34ec0df0d3a036a507c0292659282637f91c094070ba405a933a93fb0bec179903282f705eca2648f78a8a154447b803507d1279e20494fa9307260c0a5814f028e2fca398c7310ca52706a308d9c936f35d413d8c9c91ef174447b49978432430410049958822117c844448984d6122414080011cc5264e92286350c25263e7198f1093130f8484849879a82056c61c4985894e42aa4c1ccd517d205546024981890a31fa4bfc2f905f60bdc17f82fd21b125ee029949492ef11cc7a749739b1232cc0388bb48b6f0cb41bf85b7062603c427349718d763db4759432b81f24bf2162c32b058a0eb24b5c32b058a0eaa258c467096125a6961808692bf44dc1ef40a9a29602a24aec32307590436086801892b3183c10e861292930ff42a885e892831b2c27b89408f1f16bc30c860e89f713ec69e4637887a11147da45338c4a3eda128c26b04f61e3c2d3800500020944716933e8a5f14bc31b8532928f414474a903d204125162068eee92834c1c482491b940e282438e89e891c7441c31288e292331034a5d491387f64ebc21d84412796015c1f1803708d6148484791d50cb524261359178920f39a490292dc920b3bb498448e3a57a47fa164c42f0591238640690348f5738c42d187ab001a393246bc43b0a8f403ca1e45218d1e1a341eb43c787f611a42358547078e11041fb900f0ac2148400e83da91a31f2c12c8956916f283c508871d13dd22ce2b494bc915b403c21d8fb32499225e17e82f9033117362e685dd07f1224e191832b040122463dc8e550f76201c0aa86d1092216fe1f785be910319dc179487fa4ae3dd243dc30705f2092a04bc403012d21e62d3825f1db521de26d930490d710348f54869800247c23d6c3b50f591236275845f091919762d1840d04ca0a1c4178005000219748cf476d84d609243ff88091c621db4726800126110b6685e8775102216b4143841305b217da433c7cb0eca2be242fcf7b26ed21662759338906f015c1f2807a906b1034a614833805a20ae13088cc905305147844821806e4eca40ec15f2229206e11087f79fbe49da3fac0af02be00e490f42a584220a9412547f3844e4d3a3f5c45507bd1fa63f4897312ee1c544b847e98fd2265438c89848fd31c5c39089868f530fdc89691688edf140490e4751808e4512152c2f9054915ae030856b07b51cf67e384148e7711f4948472da8ea4c7a392c52321a91b8602392a10ede39321b8c2810ffe202440383710f8a1e943e88e51056a1c6499146ab868e2352352d2d3023d1a5e1f3922a8d27169c1318ffc8933128424c84a70ef11256220849486e70974510931e81ab0ff402080d522a60dca33dce9907bd128e2d7850b0a22186c7cf44978946125a338c725247119860dc8a2c8ca70cbc351464d865e1cf4352464787063ffa316c38b213916de1c5947e865319c419440fb81f64ae22c5d2d30031162635e8ec50bd5161e217940889bb10342058be685db0bb41728afc8593148c16442ed89fe2c2c176866115d10bb61768ae885cf137417344ff817a2c2a26ecae900e2481c17687a709ba2a2453444dd85ca2ba457d80b914c913665588a64858f2c2c0388a89058d0b9657482e515422cca1cfc45f09d642b2172cae905ca16dc16342e595d215bc02e82e51e3e0b9e0d18b0a85cb0c1402e904f09b90b1e9e78a68857b0c0c17b84d880470af4163825d05ca008c2dd84fe858f2bd41724023857a096417382e3058e18843158627149e2a8411d87a703f607f40118523073e29fc5318a81077a1b34a80439f8c7a0e7a163c2e50c3a193416342e585ca1e9a1cfc26514c50b9613182bc858f0af412c91310b76187452580bd07d20b1a16cc029217a1dc43b987b50eba161c1de42c7963a0c0c1808a85151e0a9c14388b6858701749f342bd873e0b1c16c86530c8e0b94171924705860af44d783450f4e18a42e585d71f3a1b8a260c503030e3de21cfc2d9058e0e7c171823b248e0af40fe93010b122a121cfc5bb05b20b1c03884c1073e18b433d858b05da168c349863d144e3c5c53c469394c6503c51a458b85b20b1c038858b15f519ee67882c7858e2c2a2c5c4c105b218a451c8b1929de1e9a163c2d905da0b642c582c7098202f40d1867b0172289c52b859d808e0a1c91f42c7898202f416c82c70a462b12163c0430b3a0b1ca15458b85b22a642c582d915fa02f4330c661034519ee5448a628cc302e4534458b95860b622c3c5732541094e1298f5c89830e7c5a044898502104c9b242d996160b64110839f017a16ec31794c50b16164c1208a85017a16ec26084890b0e3dbc02182772855161e56f8b07151a102c140804726c913065298a3314520a04349950c891300a4244804507b51226033934f0eba459c55442d9873e2ba433d8b0b017a16ec318870d09120b64260800920b62c1a260c0bd1552103420c91d115510b6626080bd05b2161c3e28ab12466) (q (ReplayFast.packedGroup 6 0x6247d04437a4ae41ca219c433086e1f9a922c3f30bc948c62768c38a45f04546d1522b9cbe470286cd0d9267d48a685590c6a44f1ad439386e2a43b1c9c91c4a4782da216c0f488608c23538c30848b587fe22d47c391a90532291a90dcafb1b61485e01f80af01c1221e44c8887069a2222903c43517e1480e12d8d688fab0bdc181824b0fa9072e28481ca8e771cec9914b8382ae2e0a8ffc5a31e6947f69d68bc486a70094a5d433b87f60cea151c353054547de01591f690db142c4364d719ae2002464751f784ca45e28f8c251195947ae0158908a3cb09ac3b28085000a1e4c7728f5f06a70d4c933496984d625a28efd38729c947561309178945f097451751d382a24b6a8e6c27b14f5219e43391e6a39700ac98f516984ba3bc2222c44522d10cee221833aa3931c3428751c788ee41ca526c61d0b5e4a8c52651a7a07a010c96e94bd23ed2f965ee8a6d14d224b45b14a7d97ca2da453e892c891713ac24551a38876431a8cfc46727a9465600b92d89fff16cc7ff518f8b6252f24a8c9511885452e8a58caca31b49248f9517b9632313a4a8c9511875459e284890ca29701c45d7497380c625ca8a4ce31021544ce1ac88c8a26337c42758df8a25b00b4a5d43738eca1e4c1b94841829a4ba233ec6d110823cd2226c67d0899447699a8cac9dd73bac99a510b804a2422881cf61002e100c84bc46d212d3b9e7738f5ea1df3b947af50d98eea09ec9d250d582c63e262018f88a19b056c851509f8c020fe284ec0b50281424622f84eb26ba4cd282dce5f027904860908c90a0a7089c7f0504f82d2445265dd45722d52ef665d8071177940fe21a916aa06f1f2c772902b8b4e51a267cc11319f24efa76ac52707723b9476a5027890a32ea811d46d08313b562d38ed5235940862758caea03300246445011a68e28ea754c6d11d52516a7ffc47107f13ff691987cb1fb73b94a5b4fcd890a32f27e3c62324611a2e34580af1f6f397c9af4f9f8a220ec435288e69f3b0e3c8e04f7980e22f727bac3f51cbe183a7b9c7cb1f023b942df858707853d662468bb09e9f13e440093228dd7536c3e845bf8da216fc74a44cd82de1bac2664f4189fa13cc62b4f3f820e31a231bc4671e72100c91b816b0c6e284a78bc00919651a961ca83991b19085e01891a71cfe01447c3829f1f760bec10b86a500e93c2620192369dfb1c4c4924ef789fa13cc70d4eaf9d5e0fcc9b44eb99002479a757c15f015e466c43a4e2d89f238b420d4ea3a42e3a7622e91ac9d2b1b447b94e8ba54a3ce2688c1071a213a0613e91a29cc7005c8e544fb829e13ea71fc14301b938f67bd80869c770fec13890c70aa210ec8fc85ed0dae2d3a719c7cb1dca390a716c45f25751bfe37f86c69c573b948d68e431ebe117429186c925ba12543bc4e198dee142a400c8010d25355e6a88d569c1f48948cd473d88be1cf26efc40d1ae9364e2018163016a489a6bad1df0d2534f6140923e9a47096c3e587c90f2638c4724800b1c991d6629387590831291e02891bf148d345e22f84eb091d235e31290d4885710ac99d43cba07a0fec1e583c90a7e126424a88d699e31a3481f4059a09e0054310805901260fd49514ced98fa13c46414cd5880a39da630c5a7189b098c2e04c4b88ce427a610c34724cd290e521844302d6471c8284c058aa2179a142c6d10b86201496842839fee0e5c7ac409d808e10343e487cd1c621d7404f809d2542446c142828301ce409a5e0c10f00312d3e0ff81fd03b619f432d4725815e010401044b58dba10045a78259178212d41fb872497f716c487a864297e711dc7da4bed8cf23f6a5f4c16b148611b40764b9f9ade03de0048c8c81db02bc01c90e7027646240cc889701da03dc8858efd01b503266098c4122fe2f72061c7130e2e249a001c0c90006030a5c5c401067501fe03f8a4e968f4e6483e847712850d2e46e88710696233a5a0ca3526a926864d08e6b252d2cd67ff950f0e0d2cce48b857712411cee39d92949643168c1b885c0946705345194177805205da434c41910d245aa58cd335160f45cc3e44b038422184257dd1fd1a092be66a481071a092bd62778c3a95c70bfc18583ac95bf3b3c3094adb9a8e13cc6e64ad784da34a2568c2691a912b363538200958700b48814ab997222efc5e28b9f232a2e1a554c27d050e321a52dc2fd061a092a26fc3f709bd0c161828a5a939f0d744e74aa18e1a4c6a547c02d077914e629c90ee901f152c4074a8d866a3a8a330c32d0cc12a2601c944285bf0a6416f4a7f80c24dba398c66b0e6121de213887694f30b8c5c546fb804a463a24ed4ed0df501be112849c80db01b40374a638056534252dc2fd2045295e1fa918c94a71004a7343eb82920faa527c40b26ad012e0cd804a8a8315045904463881e118a526d2072199292e1be895c8eaf0dfc3ab44d789ae3aba522c26326b126de4db828704fa321251cc0bd15f528d617d8e80946705d48974a27804a3bda510c68d06160c3c3458f40943310d495445558ce615524c9c471203125d6019815f011d22360f1888c92db51bc5f6454780ae2b6a28bc28725610e2601b83f308de3b8ca8383c8870b25d41a0835912d90ba608980370036145c28181c10376141450c807914420fcc1fa83fd05d20f3421294df089a496c1c4838509ce) (ReplayFast.packedGroup 6 0x87c06c82f105de43a489b914d0bce47843c2939d21d6196c369850d185a34dc4b68261137d087e2118143003a449410f85231386367210fc42302da00fc057939705a6187415482ed04e24494a1481fd043e4782451cc2f246230c2211c8a3084609c430e89d91c1e179a4ecc8811d864bda4e7d0e90275270e88c8c2c9147108c4514449816604fa211c2d30b5e187495182a905da09c48ce9409007e09c415482ed0b5e187495181fb01c6270c2a791251cf211249c58422938709c415482ed0b5e187495181fb1a2d26d6a0a80fc935f500c793498d8bba495c75e498b807e0aa417681fb01b60fa42b590448e931bdc282874892df2fdc6288c4925a6309246ac67528291b1e5058a070e2e27a214ac61d052a470437c8eb08b9b252c4c5898c8523183c1e884e6843f3e7411c83e883f700fc00d801f015a42dc0fd82ef06260a4410f42d384e20b4a00ec5af0c3a4a8c15482ed04e246742e6912b08e600743e78e39030203842a785dd02f602cc50183291d761bf450d860f0d8e139c09683d112de0dbe6878bfd02aa313a0bdc18108e64a8c09d935f1cbe4e2c1a8833d038626b416b40e18b5e18749519065138605ea00ec01d02da260c30e8870803b173446a85af0c3a4a8c15482ed007e02bc9cb878506de0aa417685af0c3a4a8c2e688d5015e00fc9cb8785135a4674892827108e626d42a781fb003a03842dbcc0701a601d21a1c343135e273c4ec834913c5038605782a905da0b5c16885b725c603841f4941507b116de23986f70ffa16dc0c690ae936b02bc01f9409142239e40714785815e09c4a14878491ab187414a819324e91e1675091e08b9b0aa41768785149a23542e689c3136925e64bc91191b8236ec679840910b1276e62e81151b8525e662b8c2b189e283c5b6496f92f225541ae896e938709c430e82f91e3222044dcc1f10bcd26d62d7861d2546383c0bdc2710bce4894761817b05ad17363c285af0c3a4a8c15482ed233a02cc832854f21d2282415482ed0f0a419405985af0c3a4a8c2e689ad846e44dc71345cd8b5e467415482ed0c3a4a8c3c290650a9e43a42e680b31f222934138912523e60b5c0e183e9041a26e21b1c9ad06c627741aa89ec86c70d8c1ae89d4935b26b44e18359136926e64ed89b906c627ea832c0b30b5e187495182710bce48940fe817b14130a540bf92b882f742dc3d8817a816716bc30e92a304e2005c00f80b3016a07ec101933b046e42dc1488a089f231e142d7861d25460aa41768271233a345c2a790e914224d1c09f8e5f067a256475590b726f523562d7861d25460aa41768271224a46740578159287a345c14a817f0a9e1a2c8e047858c3a1e140b688d51c1e09c42f38d17110208dc7ef4e0f84e2153c0f88ebb05ad345e70785e691ab1e140b688a3930609c442e82d310c20d8c1a488750f62218a3c2d35b0b5e187495182a905da09c4892919d007e02bc9cb88d51146015c11c84871e321e1417882ef281245348748313028603642f391e10d9205bc07c90eb0cb61ad430982791f22102420b87cb0f923e047188d172562452a7c8cc3d1bd632bc6a287551b591e1613882391e32015c99f803f015e4e5c2d7861d25460aa41768785180d3c6630e829528651e168928239233a0aa417685af0c3a4a8c13881fd0a9e43a4a2181430b9a148c0578784980f4bb48328f908f0b121c951842f1cf24e2c9af816f06861e14204848d082e1f2c3e987b50f120ee40d68d308f0b301c3c281ac86870e441a189ae8f0b1e143c487b51e320ee46db4c07980e44646995443815e00fca8480e2914700fc05793970b5e187495182a905da09c489288a291ab00fc05793970b5e187495182a905da09c4892806311470b4c45182ef226e45348f083e91f39228e1f488a29193232c4538363069224443d888d89147228c4648363069223ec3d888d4a87b02bc01f82a905da09c4a0480e301b60fa474c83d9003a017c85b81faa86747041c182ce86df0dbc8a642d38c3a0a548e0838305a53e762d7861d254650ac14a8f9ca8574e7489b83d8a81302bc17882ef21d246248cd9137229a179a76bd14d1102179a6abced71aad1b16362833ea7d70e542798f5aa7cf009c3f9448b89164cd29dfc04723d94ef6285848711e54e2e72f938b067d4eae6c684f71b0506260c4870109c93c9e1f483d8890f3c9c2758486a4db055493653a58c220c3422d807ca72313e4a5c538fa1d2394a44ec89d113e0d0445053878ad2183a97ec60525f910de1fe84370bc94e1643b90f4a4cf05d40a59266a6df186c2845365881a011c0128a3309d6437420b92f522931f248a4934e898f114c26353598a1a223a9abc4f918054d5627c8caca67f00cc77d532d88e60d4472f93dca653225c9c251cd84f64ac26bdc25d239915966c68d790aca35ea98dcdd71bca15946ee530582a64b4a1cfc6cf073d4c060ab92e8a5fb21dc1ef52eb881a2f72970c2fd08b54b6e5019096a5b30a541ce82d2a5a713b422f926c89171f2c7c0848aa12f10040ae9096a5a3178c1ab51e18bce48948f046818802057423686810bc94af601a8113271e0564990817f13214ae69158140a54b15bc04c8114a4eb11cc8e08e5f2755499e27a9432a0df1bd43a046818dbe1b5c340919a859310042f282c9095510de21b906e8fcf))) (q (ReplayFast.packedGroup 6 0x46742d780d9015a0be40cc85110d52036c05782bb03d60e3c72f813107f2138c2eb820d06c50e3e28883b127c6234a15dc057004600fc8ce81fd00ea176c2ec80d31ca60ac633f90e881b714441d880af2732087c7b180db01c6397c33a820d1d3223547cf82d51abd0666056801d0166186c1c383b10326143446940ad8b5e007401f80d9019a015c86980b30c360ec401180ad015e4cfc9cb8c0701a60664463850d056207aca4189b51cf219d419f93ed27510ac686981fd1cf208342ec833f0ca906660598023019a16bc00e80d9015a015c30d83b1025204ac1fc85db118a07f206cd41b144103360598023003a46742d7819905e20bbc066805d00c2092c7e98a210bb64e3a066c0b30c36066440b82f1003a0ec4011919d05760c2c43d82b1043e033406c868b26be223419e89710cb6454c23b42b1803a0aec43d830b0166186c0cc881705e20ec4011919d0b5e0e3c1c384c5025603340c983f9111a14342eb82b0898b02bc874813e8577066401f82bb03be3bea15dc0b30c36066440b82ef05e200741d88023007e46742d782bb1e9a288443180cd01a21a2c9cb935f111a0c4c3d890af08ef1444158c20d11aa0ac46c642bb8c36205c177801d004600fc2d782bb0256033487a9397273a3c9a15dc2ef03f6186c011919d0b5e288417782f1076200fc05790e9272e22348cd813f053a0c4c72f818d0a1a23546c682bb0562355ca1288a2856314349ac88e70562229a0fdc023248e404c30293e083330074059861b076207ec0cc801b24a601842ed8e8f1ca6485c94d8511225611dc09884c4833300740fd887b0166186c2d78199015e07ac46383458a1a0d1246ace710e9d231e288932d1c95218e463939886830d0443148c7867e190410fc0af139d066600e81fb14b621ec01f80b30c360ec42d7821f033202bc72593970bae3a3c887830182520efa10fc5af248e18141ef9385058507ee01f801d0166186c1d881fd040244fc2ed85d9003e076472981fb11aa0be4184821e83f7394c30d81fb060200741d888c711ab04c41df48c7a3664e62180c137025603cc4d341fb81464bf492340b3918e16bc0fd80b306020a5400e919d015e1aac32082f127164ea49f183f30a16179436c83b111a7083451848c99c0213dc6f644c5841a261432a41fb83f6015c059803f098a192e06680d1221a01d22d5c03f25461e1402b8ff11f1e08b430883d128f2520c32585aa898b1314463c159016523168df889d913a23141a492d6918b23141aa88d28f0b2c1449644c5807e07ec02b80b30b5e4a8c057933f21264e5c603878509891956463865513c9231e4638359069a277a463c9d1068e2752262d093015e434c2d792a3233a39e49c584c48f0b02cc0fd90930b5e4a8c057803f272e015c99f8c0701a610bc8698143003a04a403a823d290646fc770818d0a162324243889d24064f446188af518011cde243890c8d570a54951935f0c3b0cf49c544c5a6be4ea433a92448437086c30942f7911a179a0fdc01d05ee07eca4244499666225217bc30305ed10de4ac829d0c25108e619931b1b450efe46383bf068e0d6446243858e961bd486b42f785ee092c52442e391ca1aac47d40e18392071c39b9227084502ce07085af052a02cc17892a3233a02bc17189ce85a70fa42b540fd94b603f412540e1816616bc951919d05de0b8c89b803f1df6078ca0440b381c20074059830103f60e1402b82d3221e01cc1ec80af007e038c46a81eb0bcd0e1601f887b070903862d792a301c202b68698437045a08f47ca864b00ae00fc0564437807e5244100801f03b2036ca3e913881c302cc01f80e1292207ec01f838583fa44fc10082591e5a0fa421789af252e30cc9538da2816716bc00e85bb017a07ec05982f9052a0e14a428113038e0e0e1d084c507064702211c4c50c250e1605982f9060e0c2400e85bb017a07ec01f821f05a60e142f38203003e3cb406d88d500e64a1a1c2c01d0b7602f40fd80b306120c1c17c821f00ae0b4c0ee933e85a716bc14a803f04023cb473c938b27310a561c7838b0c25087e01f824b0402007c4fc41fb8b5e4a8c8ce8436821f4a8c16283a71e6203f67148b0281eb0e144b18967068e2582059c5bb017a16bc951919d086e16ec05e85af254600fc05980e100ae520c056c0ad01ea043c07980fc81c300fc00e80af01b64e5c74740b38b5e00fc89f8201003e3cb473c938b2732264409f83e910ee0f6200ec61d04e202cc070801d1e320a544dc40e18166087c30e82a905da383c070417b9872376c67e91111b5104ce0998c2f02aa2fba099c15702a233da00ec0b3043e293400e85af0c3a4a8c15482ed04e207ec177913702f6453415482ed0b5e187495182ef226e44941389235236e077c1f486a7252e04ca0bdc2a905da16bc30e92a3016609c48ce9408826748bc61940b3843e187413892d9043e09c42d7861d25460aa4176919d05a6153c09980b321d226b4729817b05ae47cc0e18345841a2322099c2a905da04cc1a2842282670d14138861d0b5e507c22492a31cbe04cc4ac89ad26f63a6a1a2c2710f6226341d48344884709c430e941f016604ea169c2d3043e0aa417680e085a7087c52682710b5e1874951912502b2262a10fc01d0b5e187495182a905da09c48ce82d3084605b4057803f272e) (q (ReplayFast.packedGroup 6 0x7448a805b01ea3f140dc81c5065a0e0c7ee40f580b6086c07a924303fa178c729813112a503d602d801d015a038448a821b03663d342d785e50bce0fcc1fe83e901ea0c9c0fa8ea50e9d0b8e9c586c1067a2564755421b80b602b40708e6f021f1124463887080b7007405680e1122a043c02d8143036a086c761913f29aa1bb210dca350b5e17941f9821b12ba0c8c1c1421ba32a44fc0a0938b0d820df410d405b821e007405680e11c4a016c76181fd0bc6112446388fd24c5016e2d785e50bce0fcc1fe825900b60a4609d813d1496465202dc915052a06f41d6832f0aca0a4402d410f803a02b407089150b5e4a8c8ce810f02fa073c46982e303fa178c181ce4b0a110b8e33b8eb325a243a435d8fdf028105f62d78295030205f491c89591da6184a087c0ad003a038448a85af0bca179c1f983fd04b20fa407a8329252e02cc50d8e5f05c503d62b585af232a44fc1ec80f51e9a195207ac17d1da6399c8e040f19b1a2e5c6c88d7d182e33946ca8027073d038605685af0c364a8c07080f5006a015c0878331045a01cc1ec80f1272a0c0c8478f30860703d407080ad0c36043c198807300ae0f649ca80f126a216bc18186d90da60ecc3a4938b0852116c32c84271c520a540a043038c36179c830842903d5043e07a803501c216bc30d92a3015a124c48a8111021e3cc400c94a6821f02b430d80e101ea24542d792a3060607040d9810f0db21b4c46f430381ea186c00e80ad01c22454249919d0c96015c24985af0c364a8c331906106060ca417b874308521be403e8e2e860716bc01a92a30f0a124c30e40f581c2186c00e85af01ea3a3c198887b060603f207ac01d015a186c07089150b5e4a8c07a81b907420e9c7a688d3226e10b43948436885b186c48a83a103723f14331842d05ee03ac00c442d8bce16bc46985cc81eb02b430d80e1122a16bc951919d01ea07040d988d3021e1b6492190e903fa178c1fc410f8c36198c3a5874706521be437a9195242503d6056861b233a03d4469864a81eb02b430d80e1122a16bc95186630bca41841fe9401021e03d41f4801b08520f62087c74b29e223b4546807c81eb06ec09d40e18b5e186c95180ad003a03d436c86d30946434c01a805700ea01dc11e822d0896043c3c2861107a210b407085951da61ca48e0442d847a220402b80350b5e4a8c8ce812f211e4894101865b003e10b22cac6d90c3616bc07081d11da61c9c8e044a381ea02b436c85af0c364a8c8ce88d321d243d4a4242918892231a087c61b015a245207ac5af0c364a8c056801d0cc6179c493803500ae01d403b823d045a423c0f581dd03d203d43c286110522128c0e783a112f6043a251c5af0c3608f411686110522128c0e3812d077d0d364f089d7069a27ca251c72f15bd0a4614a8e7281eb07a40ee8035211e08b411e861b0b5e260c0b6829109461654320938b01ea25ac395837f0c25128e3a587410df225aa148c5af0c364a8c251850b0c5a1bdc148492d87d215aca1549278c3616bc2f283fd290924564c1816d10e123f692b922891db1d1c3a586f91f711d3600b874c825f16bc2f1812f03d51bb605688d30b5e4a8c8ce86ed0cee4b447ef935e8ddb02b446985af254646740fe919504b2178c9af81412256495c33594e124523c9c1e89297041a1bb246fd19d0b5e124c874865b27164272469c5bb108e02f451c8a651566437458948c7a3a62fdc0aa8c488397007443d87b11d0650640be84730395231601690ac8ddb02cc2118e3d12dd192e2d792a30db21b4c874938b0dd90666056844b0c3608c400e888b116e4fb47ef81411cbe032c106819906da192c05948b78b5e176c446812f825e0fe2445c023233a16bc0fe867f0bb643a41fc488989ee13c46238cb9136636da431c17f28551e0ea4183d91f4210a23a7d3970cab050472f938b0c260cf414e461d80ae08c401a85af268e19548ca9483052a187409e4655827604fc9cb8ed3245517369a3813b021e46522b2c36f0b9a02ca10fc5651ad103464c38da91bb64f1c67e40b39a32370c62e93c71c2502b60598023015a034417886551df2043406b8113218e0fa42b58521208a467410f817f0399087e0dd821e8cab02b40ac8654863f083418f8dfa8aeb130c2bb857512291c4e444834711151a2e46f8927068e23b2061c74f01864bc44764655803a02cc30d80ad01a20bbc33a87cf0ca919d60e4951903a119569b780b28c97266c4a689bc8a2302bc74d44e380ae180c73383de898b115423783df0c06139a180c61b06023a5c0da80cb08ed06261be861707a2062423bc20d154d0c0618081ce871f194422d436d84b636321b1c02d2825034601f80ad01a2044c58f40d1815a0564068418f8c060db41ef40d1815a02cc30d80d1031d0aee47d88f90e1e23f20c7c7cf168e4d02068c0b3003a034443d8387070207f4079c5d9077d034607985af003a036405680b30046033601f80af272e28ea056c03f019a015c056864b01a1036e0c7878281a303440598023019a015c11880ad05e2467410f805704620bc41c384c481a302cc01180cd00ae08c405682ef007e036c068933f03be42120ccc8b728ce283438989ea81b7033405980ad21a6008c00e85af05de00fc057939701b20c4c4c89486815b033402b801d0166186c1d88023007e) (ReplayFast.packedGroup 6 0xd44bd948305c60a5409e405b80b6015c118803501c202b400e85af01a2035c1948103110203ac074816d01ea077c0108a79025a049c07e80c3037e0afc76e80770c2e032c1e882908187030c1b688a1115e0d1c44f40fd8c061c0449d40f580b600d4056801d01c2034406b80eb01d205b402b810311020ca48698075037e06cc0e0819881d303a40ef8057020622049f68329046229e407e80f514960e0409e40fd89c6416a074c057020622049f680e9006a01d47ef8e9b145a04ea075c057020600d42d785db03d2078c4468e5300ea162c0758135116e392c9a0811e81af02b4068805b21a6038400e85af01ae07f473d80fd02da112c08785d71ca6392c0988509041a229c46c83491195043e01a8203003e07f411e85af0bda19fc087812f037e0eb454d8edd12860c02097c0c3027d043e0118057046246742718fb681fb00d4101801f03fa08f409785d7021e03f41d694d5070204e207ec0fd22561424106928e825f00d4101801f01d207f49f6823d025e3a6c1d8412f81ea397c44e40d781c2016c06880ad0bb6394c2ec802300ae08c4869919d01ae39ec22582b081eb030c07a410f80ae180c22883de81af03442ec805b006a015c11890d301c202b403a844b1cde222a068c05b00ae00d407080ad0b5e0344194810311020bcc2f3864103d2035c9c58075089205b40e081bf1c02246c345871b1245040e01a823d064e01d206bc32903d2043a068c05b00ae08c401a80e1015a00742d780d10bce4894101801f1a2e05b43c2817d0e9d034602d803500ae0384056801d0b5e034411e81dd0206035c097897b05c60efa081c3b107060b1206bc1dd047a088401a8057046216bc4bd908f29060b8c14a925b2682260c523834110c9034602d803500ae08c407080ad003a01d403c820103b239bc48a806d08920464700838301e2397c4a9405b81c2034400e80d70bae495c7598e530bb2016c741810302622272081c0ad01c2007402d8e8301a2035c2ec85d724ae3acc07e887b1ca6494c0c786e30c8a39ec2d78e4b020604dc0e38e8f1c4601f209bc9830a1a1fa2081c137113903f61b7886510c20d5442e40d780b616bc00e80ad11a621ec07e82fb01a2038406b816d02fa3d3408185fe81e303c447541b986aa233a081c29d2382487435a84cf09a648a490983e9020503c649087171249035e02d85af003a02b4469887b01fa0c9406880d707e6178c3a6919a81af016c2d7801d015a234c43d80fd06620bec06880e11c962cd443886131306072c14e40d181a20074070805b1cf63a0c2d780f101ae04c472f812d07f2030c2ed813f064a07bca02824a827f0db445094e9115d035e05680f1003a038402d887b1d06296c46985af01b2035c2f693ed07fa04fc0a08017003e080c1698fec827f049c1df832503be07bc89b802081e30074070805b1cf63a0c05688d301ea030c72f80f081eb0dbc07a886510ea07a41ac886081e33a0c078813d01ae4fb207ac36f06ad03c643d85af01b203c42f693ed07fa04fc00b801f04060c9449640f19d06035e0f483be81a316bc02d801d015a234c43d80fd064a0ccc17d80e11d060efc72f861314360a741b7805d014604a443840b39246248438e88ea80b7007405680e100b607d406880f501663f140dc83171fba0c241be8019232a04e2059c0ad01c20344737801d00b607d40cd85af01e207040d980d70bda4fb47ef83fd0282397c06580c306da229c059888281af02b4078805b0bb6394c09885af1c96007412c80d101c207d40e0819b077e035c863868b065e0cf40de87210e3623ba0dec8d911ce0d1c48840f181a2007405680e100b607d407893ed03fa3f7c1948357027604fc0dd8e5f11aa0dba078c05b0bb6007405680e103ea16bc725934100b6176c72985af003a036406880ad01c207d4469817f026e04d40788327226e2232078c01d015a038402d81f501a206ec10d40d180b602b407880d10bb24802068c0f10722007405680e100b607d40cd85af037a06d476e8f4d042609642ed81c91ca6392c19486530cde04c48638aa7110e02cc44484231146087c7fc8ba909da2e9a059cd8d0166089c81780d084274fb40fe8fdf149605020e4c01d015a038402d81f501e206f40da8edd0b5e176c06c8e531c9604c432381c9116e017c109861707aa0a4616a831e8393038423b41bd81e2007405680e100b607d40de81c9052211cc28441bd803a02b4070805b03ea0e040de83ad064607f42ed8e53026e086e0c0847681e3007405680e100b616bc10d80f501e20c0c2f693ed03fa3f7c7e983fd02820ca472f80c31b1a0fa41ed860506da228444182af11350c0e00e80ad01c2016c0fa821b01e2073c2d785db06050cf60a180b301a215dc4bc432f8e262262078c0e100b602b407a8143003a07d42d781290256060487a83f90bb607f4194868b065e030c301833d0aea03c4133896e867b228438e88ae865f0db445488830aee02ca10dc0e100b603d400e80ad01c2016c0fa81d1038e0cbc194821b27da3f7c1ab813f09ae0cf21abc86510ea0d7442e421b8436016a19ec0c306dd0cbe00e80ad01c2016c0fa81d1038e07f410dc5db01c2394c268850883eb0ec44c1816d10ca216c43786a501ea21d41ac8861065221cc38e85771ac503d62ec85d706ae07f202dc0e1015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10042f285b307ee4c0c00e82a104ea096453f806101c204bc217949b18c64a9c6e340e187ee01ec11f81e9077e0cfc0ae817f1d36144475281c68167007400c8545015a10042f286bd07ee03840978923124a1c3c38889210c9a243203dc89511d60abc45f406187ca015c2a38035048201ec39f81191f7a388a00cc0ad209e02b4200801d0032154486381f3087640f42f385e5220209c435e8ae3143636345558a83164a2d5c2068a2e80330184059801d15d602b471281c304b2006415d82dc803328d42008057006a1f741d6830903ba01d40df81c5003212bc4cb867a83bb07b40ee85e50042513c49d42bb87d20aea0e1ca35003a10042f3941f0bd614f486085b3025e07bc1ef8057290904be25581c3096503ee16c8bac816709c403085e70a7a0e741d1801d01660fa4061c39d00ae4164118812e8167148489b80fb05a9018616280b305ee02b400e8303003a030c12c806103ee07a42248c5d1c3e332c5aa8b53179a1bec7ae40c38802179c2c485eb0602030a181c30304b20b7616e8d8d061e32dc4d98c44861f371c6159331145d0c0e02b84010bce17ac118854f060244041a1914d085202c41ec83df13fa15fa059c0b3058b0074162881700c10c062d98551067e0e1c1858f6d25b50bde056840104e2179c2a8801d0b12507c99e812d14360fa417b82cf045e276a17bc51507ae4a7c0ae945c85c73f443ee41e18472078216fc50905290b766f48cab1872202c6d442d587b6497416842d38d8a0fe2162ce691cf6205c01a80570402086435086a907be191497042b1850222fa155c7090e060be432086a283e74814863406187d20182074c36f01d10786097908481f7078411b8a05216e07cc07d895e853b1a944f44295921a248438a8924852305445c1424b82b6440a117c56f1341087e2348d928437119c1c442139dee359a0fdc14b282d04b6734812c83eb12dc4b641ef8d1e2fb20f3c46f22a1078e29e918e83bf1acc7d641798a4e05e2037c65f00dd0236a0d808c83970f841e341c9878a20820ccc30f06160a74678418fa1da391c11f81fc8313193c759417d85fe0c3c125417b80524d3a056c509015904fe01a88171d9644fc19a8074827b1024896413ba27e1f7209bc23d205a46fa067d195019e1132077c05101463a3401a82fd062203bc84d81dd210904d61cb834c80c323ec89988e4803b16ec00e806109fe158c3c786b50c3216bc76492a30a8a467409a83050dee08142cb90ed0cd644fc3f5865a826b18642d785631d921e3c951854521e2467491c921d0ce21ca49e68385047e081422b895e80c316ec27f801d0c3216bc2a285e507e6158c3c78e5f1d924a8c03083050dee08142cb90ed232a44fc1ef8e670281018600e86190b5e151498185630f1e397c58d8ec92546467409a86f5026e1844117806100fa165c2148ee905ee0efa09bc56300ba0b7c1ef842903d6165c34f869b0626115c32d41358ac63b2438386510c824e942b18ec900ba0b7c1ef89a908520bf40f58a5c803b288c00e40fd9e82300a065c05d019503d63ab843681b303f406c80f51baa34ea098c057046215ac717807a825f044400c90331c5d04b640b8e7b03f9040e014802f005a2d6a07ecd571bc2350207ac4f509da34e206cc4fd1aa213c46a740d7985636ec67988591b81034640b8edf03f902b6106890c80e7225445582ab117d016e16e84f31b1d0076743919d00b6153c068803501fa016c2a780d101ea015c11885510a4600742d780731d761d5c08187dd075a035c08881c5015a04bca4140ad806a153c056805700f2015c118806d026a40ca06bc057006a08c42a8852300ea0784097897b290501ce02d80d101ea00740398136815b0ecc02b858f00e901ce02b8231006a153c8ce85af0f0a1f74179812d022202b40d981c101b2423c1f985e1026201cc3c18e26815b154429180d7025e02b206bc12d0a9e015c3ee82f304621544291919d0b5e04ec819812f01ae1aac717413b806a153c8ce85e101b104b602b87dd006a08c42a785510a4646742d78075045a0784097813b01b225ec8748e270bba0c4c501812d0dfd04ee01a81c7052a426ca41413781ea2452056c1e100ae08c42a7919d0b5e43a4056413583ca17842ef906f00ae08c401a908f004210ac729413181ae1d3a097c5bb017a0b9c26c8a391626096c500410f80ae08c401a807b07b2078407d948281eb034402b803500b603d40878bc103e201d2087c0d101ea015c118803500b6153c2a8801d0b5e043c30d85d10762044c3c28ff10fba3e3c34e8ecf1d2e0eb476e8188821f015c01a854f0aa216bc3ab810302261f7434e8ee10b55040e01a83ab1f2e4fd207ac0d100ae00d402d80f503ce3bea07ac0d1006a016c2a7919d01ea03f62e980d881eb034402b80f50b5e467402d854f01fa40cc02b8231006a4cfc057908f03c21aac2db40fd806a040a07ac0d100ae08c402d854f233a03d402d855101a2015c01a80fd02062634a0f94428207079477d40fd81a200d402d854f0aa2467434e83b3022603f42ee80d881fb1d2c70c874281b3015c118908f271d034602d854f003a46742d780d10046174c06c938e81eb174c011938e81d723ac46e8347124503a64bc817a81c323ac77e892281af005ca3140d180b61544a4240cb81463a340fd40ad847a) (ReplayFast.packedGroup 6 0x3c4044801d01a206246fc81670286052c0a38bf5015e0ae47b6816f0a46102c1cc84fd149e1f4c3c481af01fe070c5b3805703b9070e014836682cf0224068801d01e206240b38df883130e6427e8c231b7e052c527807f0fa600ac3c48cef24f650d20b3cc3d025f00b403f40f181621c3406cc0d90a1a2432068c0b11a8a02260e18aff01a202240e1840103e613d40b380b10e1a007405686ef07621a940c4812f01e23042097c70d13ea430c35e812e81e3096438686a5076211b48e4801d01e10626200870d003a16244fa40f193de1af476282c88113070c2008e7703e6059c05881c301a20e6420084f50e1a00740c486ef01e201c40e2808916c207c4117408984b200b40a580890ed21e1ca169434838b070c058816703e6034400e81c5031108be5488bef020e143c4f78ed1127d0716200870d0dde13d4287801d047d03c600e816703e6070c06880b103121bbc1cc870d04e2100400e858901e207140ba826117b506261cc84f5186e052c0c48ca900e22eac93087690f0e50d40d8816f020e3db467d40d18e1a02c4287816703e61c3427a801d1b4e1bbc1cc80d0838707cc27a80b10e1a14340e18cd5045e07cc0b38dc9049a0ed40a786cf048d093627a801d1bb230dc22f814f0d9e2312117c1f302ce0e64058870d0a1a13d400e822f1b4d08fe2c48a0a845f1bbc06841f7a2e6534a0f9c0b102ce34da0f8c6bd0e061afc1fc41e18f520fe20eed14d2535059e058870d0a1e059a0e2c999265227d20e1c3b1053906e602e86ef081213c43e4810d266e1f0c13c8557014e4a4c1ef418f87ca0b820c4d26702963ada0b3c4f1121904fe2058a2e8163540c058413b881604d613091da825f3b1409a81f70bc904661f294a0821b0174278840f0dde1f443e4933710221f0c2ab903507be0fbc26340fb8b5a09f41b988e081e316244e340e986ca0d6c39140e58e1a459a059c01d1b1502c607280b10e1a2c5c00c40b181ca02cc07480b10dde2aa4386801d072e03c49c68b4113e903c64e68aeb139102c638680b081d30394386801d163a0062072c70d0b7602f400c40e1854222fa06bc01d196903465058aeb13d102ce38682a901630bb400c40ad803a3742039c04700c30a1c96640199d0e018400c836d00e6007486982dc803301cc01a8061003a006476280ad0162044c05986d70dbe059c4ff80d10cb64cec0ed846519f2127c75388930ce9034657180f0816300640598073015a007476280b11d86535406840b3803201cc056801d023102c600e80191d8a01cc07880ad815a02c41208e4721da04ea058cead027d02b601a85450bbe19b4765881705c501ee363807b0e421c6450e407b8d8e27d438a89f080e7018400e80ad00e6448c03d836d05b901ee0568073007e059c00c86df0dae018400e82a11d8a01ec059854501ae53540588ae32202196c0ed88930696125c086867481af03a407840b3a246521203dc0ad00e600fc00c86df0dae018403d80b301622b8c88085390cb502ce00c8061015a01cc03d8545003a3b1407880e5031d01ee01f86df0dae0074762807b0e6202c45718e83267611246c3407b8d4203c2039c0730a8a00640568061003a02cc1b6807b15c622ac2e780e080f736342a282a100f608fc44080d70b9e14e44a987b106161a02059c019015a007476280b31d8653549c980d0816702cc072807281d301ec11f8e4681cb007400c8ec501e21a242e78545015a038629c8680816701cc2a28019015a007476280b31d8653540c780d1852a12941a54073803202b436b8061003a0a8476294850086154486381f30876129c24f82951b1a01cc2e780d11d8628d45718e83132e469a068c07b03a2030e8938e8e80e701cc23240b3831e03c2039c17d00e502c60b389ff016210f408680e280c3006403082710476151491287fb003a02cc16790bf21be40e444040b3847615241d1839d01ca076415382d080c309c400c80610372062405980c304e210042f485b10dbe03440dc801d267a276c07d8a05025d02ce00c88f700c206e4138801d01c2006403080e903720624138801d0166276c0e181f11139070e138933d0372007416783e9045d06e61388551218e10ec828846505fe08c44409252831309c40c480c381865212070d485073a08e40708e5705a1040e081916a83130064138801d1d8a02cc078412f87d2267a07dd33d059e42fc07283e926a503a636b87b102ba11b41858a1080c309c400c8061218e252435b90aa81af22ac0dc88ea80c3018400c80d701d2035c39883a329aa09c400e89db01f60afc45f88ab049a237207dc1fd134619dc96740e984e223dc75e864901d203861ce83a303c1035e138801d267a02cc07d89db01d248940e280e10442070c91987cb0f921d94097903908160dbc06b40e183fa062407041c58d761ec4759838703fa41f4110836f0386102c91987cb0f921d9409780d7a0aa035c8bd8c5681d3148c75e80e90d761ae481c41c398c6333c6e38bd1005a4d3a07dcde91bca32ac07d8da8825f2f0c5d191731791018600c8061003a1cc408ccec505bd0386167925d1345018600c801d1d8a09c403080b39d5a436c7654061841a142436340198032151458d80ad080217942d98061218e414481e91f905fe0c2c57182f3067e0efa030c019163602cc6c68545015a)) (q (ReplayFast.packedGroup 6 0x25920d3d03d07fe125449585230a7e17048079142801b00f420484f305ea2b6c113826908321f2c3e6875d00d203fc5218cd3004e019c005800d1c56069c6a542d580aa082c162ceff049b093416282d500a90b8e7b393ac858b03ac02a824d24e60b1406482c509d6311407a8c3a858b09ac20482c505c503d628380f4858b49cc20484e909d647c407a8251196d03d601b83e307f60f2421d882d0a7e40f48be8f4524e6015c13b89fd211e03d486083690852388c17b424d80aa03ac162831116c61024194841b0fa21e8c601820b049a0f848298c3e849b3c4c08e824d17e10ca62798c02864b421c7b642f589e62e32162c2c5188a015416280eb064a2ee20efd2910d92077a162c2c500aa0bd407543258812442a17ac54b0bea0f840548f05034220fc17a8c3b1886168c79142f5881209ac17a831b05c7106c3e5876505c50c7e8c49010863713ac5d742f58812411c0128765120a44c43e582bb22390b1602a80eb058a0bd45b182f50a0e102420c87cd0eba1f443d18a6d14d230fc1348947044e2fc4159802704f24a849238bdc85eb10248858507147e29044a391eb17010b1602a80eb08120b14274841b05ea0c6c5b28c49044e1f443d1825f23a20acc9ef8bde86371024274841b0f96117c18bc83f23590bd6204841b0f961d9413582e3a3ca021a162c05501d610241628c3b09d6117c99a884525750b1616284eb12190b16204910b175d0afe210928680ab373c02a86671ff503d60cc865b1f661bd492b80f50e8d038e21491cf01c507d61178c2c80ab34dc02a81f5057e39fc08e82d910ad07d6187805580aa03ac17a8c2d05c607d422182c485c709ac455804303ea40f41fd92dd05c614fc0f288950636373411383168637506c02e80a5160a0084807842907f250c41ef42f5859e0afa171c1ed129d0afe07581f58a1607d448642a788be0534277928c80ab46ec61683e101d60a9c02a83fb06360bd482387631c621dac40887a300990156823876307c20c6c17182bf00a90b8e71882e32106328a18dd0470ed620441f08a851062155c6e8805d22ba53da153c2a717490c5e1178b7285eb3c940d0936a85c7168c41f93a085b33f5c5d242c5823a215ca888ba4854f53d41534055845e32a2029c05500a63cc2153c0eb185a0f9c59e82a6809b2c245868ca1009a3742153cca1045f104412841f583ea34da0c2c4351122433a08cc40d263903ae6c281191b960614075822f1c2a36f417a8bc4845f0a9c075cdf71b960b6417182c5007a0ffc7498e911e9a04a40da822f01d50b8e6e582e3062212145f0431184d63e2a171cc3d1b960b640c282e300862c14a0d826b06360c5c5e4831f0a0e251c188431784d6010c582941b044e009482382e11ff23994484876b09d20e4413c83ed102a201c3a980a70d923c046fd8183062e1d2a18fcbc90a0e169c13b8947170a47640a8876b12b6201c24c8f00863709ac1db8bb1044e009482382e11ff23994484876b09d22cbc1c8827907da20544038753014e1b242e081830a46253c18b874b04190c5e02e86910af642e4882431184d60c44a078df886232f1c5c2802b1e190c0621d82dd915a0abe7d988b2830b372c16c81851bee09a455880ef058906161808dcb030a314c16e8dbc830b0c046e582d9023237d4157826b276a2c0418880ef830a03bc455431185be326a180c301061f39f41ff905d03da4f2a180cdcb060237da181cd7b255d0b6e00582da860349cc657840d04a230f216cc2d91bed0bd600480290fe6330a16cc2d9054f372c15382c485b3372c16c82e305ea351217fd19704150bd617a82ff090e2ec411390530f3e1d7403480ff020e290c68042ff883a1f443d1905317610bde713951485eb0ffc0d193af279649cc33c852305ea121c1348913195e10ec5968b3116423ed46fc42f5a4e645fc65742e3823237d216ec009005a246466142d99bee0b646e58119055e37d49da8dac855f121415742d99b960b6408c82dc85c33dec82342dd987a0b7465782df881a094216ed24704f209ac5d88e651be90b666e582d584160b3e01b805707c642048be92fe823304646c242c984d6476a08ccdf70232372c162c485195d0aae0008d3c82330a9c8dd811883430f842b194dd131104666fb8dcb0232068461e826b1762009415541a1854e372c0d080a907c232bc61e82bb1bf20afe2b189890ad6148432c83770c2102a61f0883125ca506c32c854b1e0a108422d82fd0612060c8c880a8823337dc6e58119057e32ba15dc48904420aea15fc83907ca09046fc8c3d05770a04135876d0a4616642ab94cb101a204c3b2877706c1046641c8118855f308c0048be0852b057c057921e83430a5486a81a0853b0a04a6541a19b0a37dc6e5829d054e063c61e826b034200b4155c8cd195d06866998c9b03422e72153c0091b590a762fa82959b96082e2858736809b09ac2d1828108261db42448e4d1ca2469418d85f70416407c026837b05e909360838856848f4d4ca91423f8f2a1e8c13585a703ba09ec3578f9a845f495c0f9c6e70a3a40ea0eec26b0b4e3d7c13d949f1e3907161388c04835f0aa41728271207a0ff42a891a321fd06260e593d51075059e1fe93cb0392547a097c50f0e1a282c5758ec50556246a078c27d04ba0dcc7c140d1829604ba044c0891b96) (q (ReplayFast.packedGroup 6 0xe660758399073d0eae25a83a7881a35521cfccaf1bf610341c9439981d610242dd80bd00320e4e28384b4842308446b58d8321ba0e2695e8cde842303ac00e8211195e0d0c6fc421181c6084495e840919d621646d542118422038a1c1c34319590846204813481c749ac1c140df80a200cc0898ff31e5e506c9238f4d1d1a08440c18fed1e621c2c0db80df01c6190c50283de870703ac1c18d7686870a0420985ad04ba0dcc417877106850e0e650801d1ba249bc6ce4379950200620d6d283246506665cc8d7f09d610240908d73082e00a43e5920b00761ed407f90cf262253fc673411f9afe13cc1c1812081d703ac0068d8881eb079449540eb833206b407a811f001a03ac9398e7f023a34840b18385125e051c66f436d823a24f2075c199001a03ac1b68d2106f2360a1bdc3ff007a057c05791af299e471c8ab43798812479c1add4710f9506b607a811f035a06f601e9196835b003464481990a1603ac00680f5023e06b4690805b02ea3a4443e88971dc24f6c0948a31110206f20d6c199001a03ac5728ae11a3e35e40b88c86823f00346b580eb001a03d40cc81ad1aee34841bd80091b0632240ba811f23de2e5208fcd8d0682361c41c8031023e0d320d6c0eb001a0e646bb4171882213bc22f931702e21f6c2d1925082e305d422f9317029e1f6c3f18e310f8649443c4913502e2028426585a5035a013c37883790725066607a800d05da36340758d7706b60e7c77f83890332360c2838d8b191205a4783825907fe488423693d708764d1c364845b296a1ffc4038e310fa22ca499184bd0972210c94a41999b06066419e439f81d600341cf43a3a66a1f2c7728f8109d6117c247848b028610bc783892b04b240921cfcd7710024cd21c4c30f17290d6e075800d1b1a03d41c48d6b1aee0e645ca8d770012102420c840900524ab41da87cb0f6a4c44217839f0a0e0d6a1cfcaf115de02746454399a59235aa1c4c0eb001a03d46bb901d031e360c6b5845f0812361c29385a70f590e1e9df8bd6870705d48f74381a63a361a1bdc4f31a41069e0a684f308124f0c97490910b7a069a1b7c26507010b8e7f28d8681eb00346c680eb06de0dec6bb80f505c60e0a1c2cd21172a041c66f42e3859e303c1718d1c81eb03d46bb8383982609942048381a84e2e5207ac37b01ea35aa1bec68d07b90dee6098d77158e360a1a0c40906810dbe00680eb06da304c204843086db00346bb4055820e33aa006c00d21aa015216dc2db0f950da6236840302c6544c06d915708523b1c972436582d23e221b0d17f192d0d7e1288c96869700d40cc8131a90604c209ed47d29d50036006813d184e3e2a164cc97106a33aa0fac4f31a5d04f61648f1700aa43541af813d03ea0b24075834b17222da4279840922d10d2e02391ed1a9104f61648e0500aa04f4006834a827b03ac0fa82c9027a31021afc2c9001232cc075805503ea0b241af832f0812106c3e48e311a9205d48e6435f881240741aed12d18810b2602a90d505910d6e74e924a865b00245ba411fa03a058c5f49453023e0be444b869f065a510486187b10e850d6629384190f963b946304357a36a2f8a164c35703ea03ac0048bdd08120b221abc48503e90d5615d8e0686a705bc43443478eb230fa18bc02d046507d66e7831700aa435412f80eb00aa0d1c0fa835500120d4c7f38fa886ab0d4c0ba8f6d05b221221a9c41104a230020fac0eb00aa0c5c9a481f4869b090441b43479ba600246508055001a0d1c1a5c1690806141c236922127ae1b6c8cd80af089d0d1e0fa80ea80a7141c75380531fe10cce80e8c2c862330b49da8dcc80ab003402a8db100aa37bc199831100aa51ca1a1c0011c990cce0758311001201540068333068632cc01d84eb266a1f2c3da8bb5005247bc988920b02de2bec07f9320868700240758cb3176a310459d8b3726c90cce075831100aa0034275845f24da4af468243119b9e015600683331b5603ac22f831108120152199c33300120c442428cac8683546c8f6433386224b240754311801a36741888dc8862f002465043118012328407583b50822117c2d3825f04f61e5c005899485ef49c43ef90ce80ab4cd418b87ca801b0bdc18783110bea0bdc188800d00aa03ac749832f06650cf6a1c85b507fe11b481e8fb5115a087a199c41d1cfe1f343ae8bb51bfa2be4804431185ee46ec006805528e6015400680eb05ee093477f841d0f9238c4204831117962d4466343119dfe29cc5da8d0527ce32ca17bc2f70622003416780f51c090cc602e927f0ebe24ec9cb432f89e63522188c00d1882015400680eb08120d4c5da42ff89d613cc6a942f780aa00340758c411bde13ac20482d588361f2c3b292de858b0974620424d89d637ba006c00d061e09320d3c0071e450036126803d00aa0bfc1268e93049a003402a80eb034e102420d87cb1dca3e048bf8cad03d3171c2c38ea8834f13ac18d91ab1959003612682c505aa00f4582941b07fe203c0758055081200340f4825f0812106c3e887a30fa61e24989852320a21f2c772803d160a506c48681a7072a3f8c9a28279014e05bc0d681471a0d07a620d87d110221f2c772803d160a506c1ff880f15a224340d393131ebe148c49584a11e0e07a46a38573044e50ec5c941e99eb60d7c1ac894b03d2) (ReplayFast.packedGroup 6 0x325460e8d9f009a369436581dc84230ecc11f40df8106013438680b101be03c438691090a12083422589c111fd03c6028803302264dca06fcc2d01be0134078825d1c6e39847b840f1803a2aa413d8ca881bf020c026870d016220e431840b18c6a0074319404d809a3672056c01d0759013604180ad009a037c004404d985a097404180ad0162013406fc6251ba5013671b87631c621dac40887a3009a373a058c61f1ba502b60568c2d04ba02c44e092a68163002400e93e51f26491a056cc2d015a37449378ca0815b00741888dce8107037c86980ad01be007404180b1221203c480e8d6b1826362c5378c8881e3037c74380ad1826020c06f80b1221202b438680f12756360c644840d26720e22078cd77015b02b486980de815b037ca228083015a037c0589109003a084415080f105622f72078c0ad01be007404180b101e208468848cb5188620cc6d940ad80ae037c04180b10462007438680ad0802140c2338fff07f216c426f8455006a423c0ae8e4e815b020c05680df0162442400e8211080a2d2c1508aa9089627044e5421181be020c0589109015a30b41a18ca0815b02b406f41ed84ce00ac0a8937c81e30e5c07840df83da36240f687a701be020c187927307c60844164917d188232cc20682d51dda472c68242d580ae13c46fb83d908b20d0c701860706950b2606f830f03da49cc6598c410422103404181ed04220b2416a8dee859313dc6f742119b9e07b606f821103da2ba41fd93af27960f8c02b908120ba072411683d90d1e3a643038e2e83db037c10883fb20ba4f2c0f68ff4850b32b416f8c3a842308440414119850a20141f7935d082903be206840917c1037e04180df203a1c3437289d3124503864db80e081bf03bc6c480ef1ad603bc6098ad901be046464442ab8a4e2a8a08cc11921660b8a077c0ef1b6203bc06f8c4115b20b22077c2ab183e09ac15580ef05be037a155c2ab15b22f7424280de8557063c06f93b515b20f9a077cafd01de325a14ec40d068d08fe0a986cb20e2298c3b483ef0b89037e6bb80df203a08fc22589c1120108fe06f901d2579084638686e51645037e6e780df1b3a2b6465040df985a020c36681dc8107020c06f8e87203a37cc3728e050da2248a06fc083077e037a0efc7b52556337a041c0df03be020c622801d221232dc6c683431c0d020e0ef801d02ce020c10881df003a037c8848c13047e119c3b79107190a050c8ef423f9b1648cc3e587650f6a1f3ca2b930f19ba49946b6408383be00740b380df0422077c00e910901061f3c60f84dd188648cc3e587b5047e4aac8b582ab17a508fe21791812281020e06f81df042200741eb9109053a08fc95787cb0eca36cc1408d3d14f6000412c80830286294c538429da21200b415d92c5196908fe09f8cb483bf077c6c481df07ae084406f8c131b1a44246448ae900ae08c414e823f05d10a768848c89053a0ba632e8d8a853b44242f88c8919be35ac0fc82e283bf0f5c06f81df053a1e9c70283e300ae0f6422c8f43043608c411f92f3046a4d4c01b802129060ba4731429d8422077c06f8317188a0d5414e837918750a768848bdd06aa3d0c2ab8c43053a3f6c406435580ae08c4534823e862f084406f910905be32dc06f821107ae077c16f910906aa3d0c2ab8c69062e32d21aac05704624424549823e862f102c015872c846b159c11a8e2f2a29077e10880df03be0f12164ccb30577103489641df87ae084406f910903be311413582bb19e620d464f42bb862e32da0efc0df04220b241eb81df183e442461d846725e62f74206805704622fc4534948b187e0f942a383db08b2159c11a8e2f006a20da0efc21101be0b240ef82bb2212325a15dc40d22120d7a0efc26b22124ed471b876b100e0aec23392f305be015c2829109152632c41f2854710720f6c22c8cb50ace077a15dc3d507ca20e465682bb1be10b261eb82c91b62287c62042c98422037c88482c9188a36d403193b508464dfc1f28355196d108e9da83e785be32c2164c0df08f20f5c108840722120b2471c8e4b09ba168420c87cb07bb3b94a2d42c9a21209ac71c82c904d60ed471b876b0ec61da43b288071caa1f2c39d8d0702a610d433e43d78f9e037a1e2cc412212099c1e28db087ab4ed46f643c798820f164d98cb284230844743821101be0f1418787cf203a379c3728cfd203a376c6d4815b089625f21e2c0df04220efe282815b150e060492d8e5f06a10ece67a84351b390eb61a18da6842308446bb439987f6172496e423f8a0a0f8c11f856b022638bc10d87e6842308446164379806e0f8c9d9882c847f20e437b80570a0a0f8ca8a83d90ad6492422c8f308423374c06f9109194208441a18dd0842338e406f41b5847e1daa071cf77246e06d4254906081bf03ac74380eb003a059c06f80e301d608441bc85bb017a057453688e318890de60718c1f01c630f407180eb042200741da895081bf038c60980e3183e084407180eb003a0de406f8401188a141c36e93d681bf30f46228c3b01be4cd49448bf086f3038c075837907320eae36e84010a0e4f5a1ccc0eb01c6084400e90e117ba30ec6218d3d000245ac95e9206842330b4071d26b01d6038c10883991b1a141c6b5801d0756102425a439981c603ac108801d0732325c1cfc3431b65)))) (q (q (ReplayFast.packedGroup 6 0xc3e21f9152836b06d4174c59d17b90aee2bb934c845b1f247188072834b01640d282e90576540c1168d4a85d34d6c0d242d58d96424215dd3cf1885071620484eb0991069602c93cf05aa0aec1748b3f18860724621819b05da380c863842f04e215441fe8025008e103423c8b43168a0c3c703862905be07149128d0725f6055c0d2915f084244bc6fc84e909c10ba617482d5062e00740cd8333003a38e4012840d1bee13ac1308eee86672cdc59d830f1c090c5e0e482e8861f009420684f71fee4bd499c914885d300749e78ddf18810aee02c93cf05762f7410d82e387da3cd216ad3cf05c60aec16a840d061e13e420682e906230074620430fa422310a174c02510810b8e6ef93cf0d062f7216fd0c70aa2548216acd4b059300746a442bb996a090e00e8cb2847f0f843cc8537144a0ffc4c481a1132607ba108c4f91ee63c2a02ccb9b0422433402c8211048608fc7a790a300ba1b440a193f9212234ca11fc40b047e3ae463b423f808e0a1c20592cd1c621f248f38d2e8123117c928401782b618840c08f6324b6005c72f809107ea3cea02cc059047e36ca02cc2ed042201646ef8c96856311cc8dc8f7521cd08fe00e8db080b309bc11f82b100b236ca158c26f00764d6c92391610586086473581fe847f3a1c6e2935b266235d211ec2791f8d084660f8b9b045a08fc11e81570422415211ec23d047f08b411f829d88160984a13423f847e00745228f5d0ed6201c00e8abd1b8908fea818d34836b055c0da423d82ae41543b287cb0ec638c43b588071fee08f400e8271193a34d46e385d522aa0ea431488e8847b1a4c6d842358812509a116d2f9241d086e132942684231d8c71890bd192d07261328656836b4afc82a4125803a36ca06cc0b101b10446a5b828101f720243d28fe281bf1c3430f80ea815b11cc9ee408382aa531c275873c8067072401980ad21a600cc1f180370106008c3178631036a54540888f430d1a15f411a93cb079a0fcc2a392f31d3102b60198083004620e405880df01f6417411e83e300ae0f6421482310ad600dc4318e2727960f341f982bf024a116c1849212810f055c13380870ed61da44038e550159072601983e307f620b49d781c900660fec9d7843b0882244c02b80830046077e1188fb4836b16147a140fb87c6015c1ec845904364bcc07d40df87c62b3a056c1570b8e4f0433e4075806a520c03a4033a4d6063c019407784ca23346444033806635ac03b8e870066037c609407780ee037c01980ad203a29845eb8c1718321034a45854117d502b601980830c5e17c41718d89010600cc06f8077182602c401181b519162bcc2068057291602b467041b58a4e01dc041803301be304c0588023030a015c11881b5257a319a0dac40d015a1064a2b81df0f95037e06f80331ad503c6132812081bf037c019802d01e206d400e81eb84c207764669179038f102c64941b584c200b44668819024103c606f8033005a20ac64740df806635f46438261101638dc6c0876b003a201c8ba8d7e80ef35dc019d26b031e037c03b8033203a307a06fc033010602c428380f101be01dc00e8db10227325c206835e81bf00cc80e8077183a32541d68077192a020c03b801d1b6200cc80e8c1d016209442088e391b4101de935818f0066020c05885070226037c03b80f181e218ba03bc057010640740118063003a08c403b81b514fa2f8c2d38edb005e15045e941b5a03a1034242835c8227037c199803281bf49ac0c7811301be00cc04180b10c5e0974016876f1e1a45e40b2c4091bf104de20483a6826309f466441139072037c019901d003a01dc0988083022602c2098c2bb01bd044e01691790812044c71c8cc282274ed465840fb80ae08c401a813081e31b7420093d681bf037c019818f010618bc1d580b081bf007441c825d01be329c65291dd2369037e019801d203a01dc6e781b51c6d013681a92b513cd00ce93580331d0e013464b804d195a013465992bd00f9013606f8db1090a013206fc18f0106008c026803300ae02c411880ad081a10643e587c90f2638c4242921b04b6422c8b540ad881a00c408981651fe2023c09b8cf9074210bc1a981c680fb31a403cd0cf1d0a1a4a019d26b006501b6206933508be1eac3e440338066307c0198c9700da00cc1cf406d8066325c019801d009a0b7c6d84033806630ec036803300f101b641c803300da01e61c18df080db00cc00e8ded276a37ba019c033009a01b403c801d09ba28645f8407980da00cc0268bdd081a28642428bf880db0134019883321ba31a2019c033003a01340368bdd09ba10646918c4280db0134019801d04c228da019c06d022600cc1a6406d809a01b46f783d5090a2f7a036c077010618bc0268063078e1b44036829d17c901b60ab806c80ef097c13084ba80db1b44036829d17b901b6016930712d101360269445031e013404180b10c5e4af46e4844b1382056c75a802300ee3e641f98057046200c471c934700f201f40368f3102fe0734399890280fb01f4214939680f33e641f99347006201d411694831e624d2a03bc057046200c42b583d900ee01e471780311f32023c1f981eb25e610a2026c04d01be367c60e80ad22123684078801d01f6369a078c0830e1a02c40788ce91b4a09ac10840ad81be307464a80ad01be) (ReplayFast.packedGroup 6 0x6c05a81de853b11b4a1f927705a602d41858fb480e701cc60f829d1b650abe200846707f250c40c880a683970fa40e5423780ba0ebc22a90a525c9072ea0e8a8525ca0bf417d90f280ff141c1d4862b00ba3cdca0e94110d3e431200cc0190dba2c6a039c073000e0bb415782f900fe072c11b82f3035f506c0d742f386560b0411684170f961d9482a8143237a0174020844320a239d484383df1cd6029a160c40b1c2d08de176941b188206be81e9123035e09c42a8823705e60b0211bc043046e38ea0e5c07f05fe072c701832f29b24c34682432f804a3cdc6b2840b23a90bfe0e58c408313119c0c441cb87f6119c926941b23f216c4233941b00ba491c7a6943107be062622a84d521fa1b7c255407fa8360f840e58189150a4b94926856105fe506c0e5924d07c22a142b0856725ca0624177904d07f611642dc925718820c5c70180251a923414702814500fd0c5e31585010ffa127217cc2af05da16ec2fa82f9004a52c41958d2d062e0dac6fc43179aba08d6132823485f30c5c62185bb05f20cae02e941d248e3d3417e832b07be50c4236924c865721dc8fd431798863cdc17c42ff8b72194498a42f98096300a177c3e1150a1584a0d81cb249a4b9479b941d05fa0e3c2dc42af85da0abc61d82f91c1a540c17f8487082e1f2c3b2905505de260a17fce0d004a020c58a92e885f3506c02e916105fe37bc02183fd1ffe0be217fcdef00ba547418b80a285f309c486385511c6a2d3c10c87ea855f37c46968c3a80e701cc00382ed055e0be46568467196640f48d18a972202493217cc00700e60abc17682cb08ce167470190c7168a4f52165c59d1be10abe15782f903920aba115c181287d086e281804307f609c486385511c7606bc8fc90a9059608ac11b81cd103e0742039c00705da086c03942f99a5a32d210dc2af026e086a157cbdd0b3a310a14cc68f06f901ce0398299188101ce0398299804a04dc8ea4073853201cc14dc32918790a6661d846d07fa0574883807309d2488c1498a7509e22a0a149c46d27a908b61978df681070bfc7054073883a1f247188bdd00e6310a003c007172a020c0038d6a8107001c041822c83730c3c09cc9ab20d2111c157907281b70174a0d80db06f5020e09c808300ba491c7a6816f27f20a4c23c850b07121f243e181b908a607161ef8605121906e60e28d8482733bfc09c40f5807a10a422d8021084203d209ccf37010604e400e83890f961d94609802524ca3eac6734139a48e020c14c829b1062007402e941b08f20bb47a690bb03060be495b83df24be03ac38684f722cd03e660d81b91829020e04183e11ede020c1d0829306560f84542855725ca11e49238f4d04f203e4a5883890272260c1cf413982720e240a1839e86570f84972951d107604741c284211e9a0cac42a43a18106017478f80a8873f1f2c3e887651022415460d94cb18310e2699a8d84810701749fc82ed010600f402e92471d1a0d768c8805d28360a7c17d821d06b9020ea818479010618bc075870d01b1020e02e8e8d248e020c02e94930e490e0e06794ce86bf21ec7dd435d87be10a488f42d5837203aa041cd85081213ac0418beb004a4c02116c007045a0b546444353803a362216ac01d1bbe3622149c4f91a4108b60038c89000e02446c5822d0831071e2b183770c3e183c37b80ea82e309e4a5540e581ca03aa06acd8b0b3a3222048c40d038d01960a782d502e101667188090800f01649e7805900ca03549ad800682db2da40258b5c800f0bb402c8065000e0352056c04b1719001e5db950308f2001c1a9816d0322029c056829327b20b4a1a9c04b16ba54945bf416daa0605b4003c05d27f2540c1a9804b16ba2e3c0ab8a95000e40521a9d50308160bbc5b493b717210bbe02e941b27f60ff4a0d82710aa20b7c17782c081ab03541a98b75081a199c5db8355068e200420d4355803a2ed21a9c0d506a62d8c3418bb486a700745db40d5a79e03520dacb8516fe4c5c5c3409182ea06d404840d585da03521a5d0bf223d0d1e27c8b8c866743ec3e441a589d62ec20b6c479130605b423c939110d9035606a8b6323fe2ed41fe81a51c9616842058b8100562dd4143927c834b11e4148833281ab2d8c8ff81a516c6102c0ab834708e603545bd93610ec638c42d6828704c220bc00092cc81ab11e452080d4868f102c9c88157273e106a0d2c1a523fe2d8a199d4c71eb106960d28bb4836b17cc95841a58f9e06942178b631762055c24641a58aa21632032c059279e01640d281b505da019217cd045008210a422d8021087e0bbc976406580ca012ca8191ff1805019603282f8862f0f8497280f9150a159ca0d883b0c4e0c5c210824522ca116a18bc3e11076150c83a859e85f3540c23c898302da3d340c882f885a70cfc36182d281bb037428f9517103d03561fe8fff01aa2fec83942f9890e21b209cc0411cea10fc22d40658082540c2f8847900ca050c09c8791162a053c60541399eca02bc02e8725008208649a983df1cea0f0421f845b0612062c8d9813880cb0174a0d82f907c24b949e9843f27f2019422d42f980ba4fe402e85f1081611e4a81848728364fec392821907be02bc17e82f905de08dc22d91470ca211d490a821907be105c22987cb0f921d943e190550992314a0dad3cf0369)) (q (ReplayFast.packedGroup 6 0x4ab40d891ed1bd506c65698ad5013a121c96a4179881a00a490c816f25ce412407f877123862a22091c1b100e6001c176817902460df466284eb08be4cd43e587b5219e31cc165881d19990b2e3da90cf18e650bc1658c8086fb04dc1c4881d06fa0e3c3e587c90f6a433c8b98c6c871f4cd48f38c7c871304dc1da838f074e0e246328c6d1c5a31c21c4c389005245ac91987d30f121f343ae87cb0f6a10bc3e485a3076a057c1bd8a891672535c07f83f3274211ec2409057230631f21d3c137071e50bc634438f805240fa1c4cb191985048e0918cb486fb056c88942cb9f023a52091c37d024631e411dc3eb18d1048e40e840b024600a4165412382460e3c291826f285232cc01c840b00524ab45529219015e06340c994ea824708ec13780390816070c2919429024611cc90c90e7031a064c374437da85e00a420582cba00a45aa0bcc1b100e6001c02382cb02f216741be8d5d266a1f2c3e687b50eba433c1bd8cda86fb011c1f593a723da1f2c3e687f51a290dee01c91b082f3001c03981b1059616740bc8d4b07d6341a0bcc00700e606c416581790b3a20746b283eb23d253e468d417982f20dec8678d0700520eec217921905aa2a221bdc7b70f9a4e9c6a542cb859600a4743942f06172b7457d83ba859705e4a178add219e341a0bcc40d00520ed42d192331ea245ac0e180130f961f4423f8ee5102252d43068178851b445c21c41fb9aa647b470541b1859632b2085c40d081632f2039c00702160074039935b169901ce085935b00e6001c085801d187606c4620800703f62f541bd8be283f700a4206828c836315bc5ee80291806299c535809d274d01ce085800700e630ec00e83b5188230f45ee845f266a169ca5787c8821330fc0848bdc80e730ec0038bdd0f9e103403984350205042e08581b1000e0bb41be83a7075a0e2418594b103f6498488c87690eca148c72a87cb266a0ebc6ae862909f23b021d9c3b703950ebe99a8ff71c350e26014840b076a48cc3e587650f6a49841c483ba86170c2c52c940b29620ebc0fd9260875f1d943e593351bf10eb61d683a686170edc18543ad9c06102c90895031a910e9e09d8df0874348cc1cfc7cb0eca052c930438f80523b621bec10b000e30ec1be8c430816300c8f387c9296245cc61e437d82160bb400381b118820edca05830a8217001c1be838f1be232d486e8b3f081a1d5432b92c704b21034014841906ce45ac0bd81770f96148c217822101fe042c3b28fdf1592498401f8e3e817702ec8af438f98860df6205800700520ed417492330f9645ac3b2926106fa0e2624090f886fb167465642d582de03fc97341b1800e06c416a836e86f7396c7798f0a86df18f462142d58c7a012c0f8d503180506c6003863d1886001c31e84dd00524ab42d192330fa22044306802917ba299c04e40738f9e2fc2003c073000e2e5206ac403246e16d40b494fd0a063bd452b887f08aa312a056c1430d4a06c2003c0731ad602b406a81f1000e0bb4a0d833c83e303540568073000e3a1c01e8f6107fe203c03d82d51b1101ee31780eb0e1a241c0f8850f076201ea16ace8707fe203c317803d28363d8478484ad0b420e1408e8d8b05da48cc3e587cd1dca01ac3ae8d2105aa1404780842f19be051c8c542d587621a9449c41c9807a3cdc19840d581aa01cc0568007003a3624a0d8c1304ca40f401282ed1eba45e43b583ed100e170429181c907ee11ac8078569234d08d6a0d805d07f648dc9238f3d0c121faa06ac2ed00e602b4003832b0bea035411a82d48657506c14990c685ab366c3178d9705aa48ca11ac5f52836017481e82ed08ce491c926943107be11548808d8881ab01cc1958d2d1b1502b603980ad000e03541768aed067902b60398007015a00741b78bd719220dec11a8c8c86f72f5c176801d19222a2c23382650392509a1b7c01d1b12304c206836e86d70fec792898907c2005434783c926ce0682056c073191201cc056432b80e6304a056c59d1b15001e03980071b0501ce056807317350abe15782c286173cdc0e542ef9d3e0f62056d3cf00e6001c056935b175e0bbc5b18b75003a10345da91f706162e02177cb75175e2d8c00e906b17022ed40d7c02b104d02b6176800700e62ebc1b580ad035e2dd2056cbb505de2dd40568bb685df0bbc5ba8f3706550bbe1778b7486d701cc5db8b63065f0a1c957832584c229ea17ac2f517610c6e2748f7c82db2d640b68b6a8617058419242ff86362eea179d0b5013d09b600e8dee83bf264c0dc407380e6001c9e790b11b5505fe136900280e701cc9ad817e839300941328fab1ed61d9436487cb26861de20bfc1df192e01cc0bf81df003a07246d841df800e01cc0bf801d05da077c1798cb3004a2a5c2d382651f563c74a1387650d9210243e58caf083a119c274877885e70bcc00e81c9033e3522179c01d05e632cc130865685e7077c17981c904ca509c17cc409195d0bce1fd80250a06169c132829d9e3a1b249eb41df803a37bc0128265119a32b20bfc00700e6307c9ad82ed187605fc0ef8bdd008e30f48f68c0283bf077c5ee840d08321f343ae8c0325662fc20efcbdd061e3c4c1fd8467081a4a7420c82790f9238c4824816f1ea640f409c8fb30dfa4a04273417f85da30ec1fd903d08da057414e817f22ae) (q (ReplayFast.packedGroup 6 0xfe42d88fff003a491c22a838d22021c147dd829f2302087433781ef058618942cb409d813a0354039800702ca360c00483b702f2016c08a84170f961f243da8e31219e03b4671823727723342076c03902be4da404783f301d905e60cc800902f232220cccd2107d6337a0b2ce8701a9027604e80731b0502760b280d500e6001c01483b703a2002408a8199255a10648b587cb0f9a10d43da875d047a08dc5578aad013908f680c804706f5066600383b70332365a0e8c16500e607440034237991a4c9c63341d1803a361458c8d8a82cb01cc003816503a200242068c8883a300a41db87cf1975073637b861f0c1d072e0048d8b1912048c6c4416581aa046e0ad911481ab01cc06a80071826360c08d80091a421d54644411b803a348418a9210822b10342048b9e81ab01cc60980731b06045403980d5000d04560398c1300e6001c6c190dd0f9e337a086c40b0812366206ac15724c23bac6c2408d991229bc609407f839a0b540e8407380e642c403f4083a8620b0a03fc08300e6001c176808d00fe035400e8029021a04541d08ef701fa4fc48bb842f17164ffa08ac629025a102c00e8164821b01fc0cd80d5076e043408a8f410575045606a807f003a43840cd80290536105c3e587b5077a148c1388824821b0edc3138089188a189c00e90e1033600a436e829b082e1f2c3e987b50f120eec1de842f0a46235c08d81431e9a05bc0d5810705722fc203fc0d5003a00a4086807f076604546ae840923a9045600e80d5021a01fc08a83b3076e143c1f492e5080248cc7a687cb10ee3fa208ac01d076e18a408a81ca80ff00741db8627011201fc11e8d4d0c4e00a4a0e940d048a09649538e371de210bc3b384e90f6e43dc11b423d8816102470d4237a8361004a0385cf21ca0fe42b0849b1d9a165a03fc627003a01fc0e5c12d081610246ae412d8dba12d4274841711a23bc2086c0d5021a0edc6018115803a072a086c0d5003a0edc3138089021a01fc601410daa06303207ec39f082d035600e83b7055e189ca0d82370802119c1fc8fff04e2458458d882508ca3f7c22a81e7093e137a046c00700e6020c06a810d011a31041608df6811b00a4176863d0096023408a80fd08124eb42798255025a1f4c5fb82970f12041c053816f0d5903f6025863d2836066c5fa8c5118aa041c72d924105560a5c3de825901fa029c3b0862300d208840c583392711045631e805d187a10249d684f30f921f0c08a82970c4252942b180a708a6133430a411580960dba046d35b009618f40148c55275a1f2c3da83bb085e0232086c10d022907c61da8333246504569fb8d48821b18f40f840e9821a279a06ad4b10107020c137808300e600ec9ba40bb8a06119c79c80d4810701cc003811501062d3400e8137047a02ec14780e919020b061cf93ac81d32d34147801d026e00a476c92330a461f2c3e891db0eca1f6412c9261104a0a540a580e919050aee1f4850f11e50a562798cec851f007463e83a1198902ee200801d0052011c32b92c704b2412456e816f07760ef42918825051e47b42368f6d052a084c66d80bb25e90a5691987cb0a1e3fa2147c01d0b3a357470d828b833a3e1211ecb4d003a04dc14591db08321f2c3e887650fb249841478b4d003a32d45a6801d026e08f465b84f101d31bbc074428f953a48ec2a08c6c85172d3400e8137258e41240b7865704b205ec0e182210a461fda11ec629072504b662f92ad18b5045603980070052020c5a68115003a1dbc096823d0516320466784fd22ee4fc4639842f17150a2e2b7840108ce0edc205923323b61f2c12c8fe912ae52142e58496847b100400e84670a063fa43e59040825b04545a6876f15ba00a41de865704b2011c206856f076e0fa409682bb11f1020e5ee80830b3a08f2144c01d188508f61888c4282131034014817b02ee004c0e1916b063a19a4114852d0f1618e41ba4083800e18f45ee80070c7a00a408480070c7a020c62185630c4200a420692ad0026106448e8687013906c622a865b1f664e1a091c5a3081648cc3e888110c1a1f247188029255a011c0bd8177002648fc82480e7063a0a2c1448e408107001c31e82e880e7048c9ad81b100e6048c00382ed047a52c40418273080a02547a69247051e0174746941b076e062c16593fa8107020ca5882c127fa0a5418583eb23ce2c1c68940839dfe52c47a6816f21463a1c0a18e0b1aa6020c9d687d30f1206ac0af81071a190b2e09583f903f6513c16141fb83f60e941918344852b346c3bf8d6483f7189c9dd41b180e608f40d8826f0a16121c13188a6836352c4091c12303f6090c00381b103f601f40fd81b1024601cc0038295000e50bc63c84f919620aae01482aa852b0a54158c3b522c632ba14ac6210ac60ac20fdc1b1024601cc00381fb052a0b2a185ccd9264e356a165c01d00520c2a14ac047003a00e4a17817905960a549d342cb8072011c6ad9335052b1f2c14a87cc83f7001c0d8807303f608f42068029255a0b2c1f593a715762adc04e42cba6da2b74988423da19a01ca0fdd42f02f2011c24392d50f961fd43e641b1824601cc0038cad003a00a4206804703f643340d8801d1bde103401492ad1a8637b42b18b2b164e33fc04e81071f0a4b2c11e8df283f7011c206801d005205e4a1781b183f6) (ReplayFast.packedGroup 6 0x1c1768015171a020c056813700b22f3c52a8a51178e01945be4059a3ce1f2405380591e9e2f12056c083000e0124026807f171a02b45e786d1029e3abc1f58b88815b020c17680070092013403f8b8d015a0fac7a78b86815b11cc90c90e703260cfc90c815f015e00e41db86491cf20372053cf4f16f5027627c91e70f961f4c7c087b50f1206ac07f8a89085e0f0c1dd8b7b000221aa041c07f000e0124039804d171a09cca2c807787d62e0200ac015013a13e41da805d27f24ff403b8bcf0abe2f1c2d386d108120fc203bc3b71e9e2ae200ac273080a17bc03b8095002a0edca0d8f4d248e4fec746818b025607ec04183f8813b2e4c02e93f916322e3a03fc049175e0134024800700fe2e345b1814f09f2007490687690eca39543e58461176902460488b6280ff01340248007171a2d8c03f8bb6811300745ae863d172101fe016840b245901360398049000e0edc03f809d009a39fc125404d809a4fdc044404d876e100484a846d02ba441c00e80a716ce2d645b58b6d0b5a0a1c02640a7805a09844668b748033189c00c409d80fe0236233850303023a24115407f80fe4334039407f80fe01cc0248007013a0234a818b4d16ce03bc275845f21c62da204ecb6501722efa046cf3701132d345b1407f9d0e0124003807f2a0602240468b6480ff007403f4091976e29bc5ba408d96ce007458c8b6a8113007409b813480ff1f3c5b1829127a206b42af4077880a3ffc0c8907922de029a039cb950093027423c8073000e00a41db8049001201fc03b8115011a02b495681c322d6106433487c90f9a38c43ae80b1016639fc0448047002605ec0bb9049247e082418e82290f161e341ba87d70c760a345654089876e045405684190fa61e243e58ee51b1a002407b8c750122319c14a80888163001c1db8073009201dc08a808d086202b2046c007076e01cc0248077022a01fc6c6809d011a05a46c484190f963b94048c03b012e0964573408d800e0edc039804900ee045403f809d0052023495684190f961f243b28e310122011c009817b02ee412491f8209063a08a4058878a81230edc08a84190f961d9400480291f562f5a046c3b7022a363460c8d9709e23bc41db811508321f2471882590386148c0908d97165205ec0b7881a80ef01cc003804900ee0274004808d1cfe0e140bb8c88811b01dc039807f1b1a001c024808d001200a41db80910ade32242068047002605ec0bb8419247e082418e87cb0f9208a43b28e310f164124058c3751f56297a046c3b7183204841458d2880ef027402482ed011a02ec003804900e601da048c0b1290901de00480291b1201dc609408d80e6001c02481ca80ff001c1db80730092024408a84190f9a1d7403f809d0012023473f8029070a446c6444091813a023420182ed08ce140404880d1189648dc79c84210b6a058c52b40d1800e024421793110f6e1f343de8761013a01cc024800900fe023473f8029070a446c0744091813a02342809220811b01cc0038049001201fc1db808d022a02cc20c91db0f961d940489260815b34a408f8d96811b01cc0038049011a10bc6098d8904ca4a9a046c09d011a01cc0038049001200a41db80ad1826362413288cd253102b630f84670a023ce437b8c4b1eee0bb405686db01e102b625787410e8e1a7c770409184ca052c694408d800e01cc02480d1001201fc01483b7011a07740cf8ad6811b02b4046407f80e6001c024809d00520edc283807f01220454a59916a8123002401482ed29fa10bc05d809122d501fe04e85070e1a01cc0038049001200a41db80e3022a03ac8b5842f1e8e1cd40ae807f17ae02b48ed40e3800e0124039800900520edc071842f22d610345eb80ad254d03a69198c9281c7001c024807301c638e40048029076e0244068862f083207742b787c90f9a02b41328e310eba004c57b926881c701cc04e80070092141c17680e30db61b540748c4b0dee3a2c0d840f188aa158c80640e9800e01cc04e804901c6141c3e7846701a2002401480e910e207740a8826519cd03a60688009012212a47f492c081c7119c2838009095e12ac0a183f501c6024480d80d18012306c60c812317ad02b60788bd6811b2f5ca078c928113041c05640499d0e01cc00e808d013a001c0148049011207ac059cc15070e2ffa044c01d021a16ec1db80b3075636340448633083215bc3e48e3101a22f5c023817b20924b34104810881a310643e6875d0f9238c43e587650052007412781dd24762abc9348c6681670074086802922d610bc20092231eda06ec3e0404980e6023400380b301a20124039801d011a043404e8007076e0e1408e885107d218940968c1281a3491c13c801d021a36340688c1b1a56084c07e40d1803a48cc07480f901a23492024d41b013a0bb436e840108da05840f08048816701cc0468007016600740868cdf18264b0c91d40b38fda0272046ce8700e602cc046809d00e6001c081802902f20594609876f033a293c6c641798b3a31d2081c00700e602740bc846708020fe42d8840b003a0bb4a0d8f4d00ba1d7c1ef8189085e040a0bcc01d05da0356233840107f216c4a0d8f4d00ba1d7c222818907bd023600e80731b1601cc00380d50119059600e81eb17ad0356039809d08ce001c1db82ed1e361304a1084670802))))) (q (q (q (ReplayFast.packedGroup 6 0x1a49d88af881fb51946a440f9a2b2182a078c043207a0174a0d86050c020f7c9268429299e403a074c077012a01740748f250026001c92382791bfa0b1407840f7861e0fcc238813881e3399462040e98026001c923809500ee09e402e82a91d1a52847dd83e10c5e03c444a822701d103c662f90171c3903a662c80252589022e0458d0680ef01dc04a80e78026001c154801d00860cc2071c219140a15b410082fb219101de743807681633c2c6a54077812a0ff47ff801d00ba506c0098007017a0aa4923827900860cac2a890c7101e0d7c05994df24ba0f7c22a8b4f04b202c403b8c428167010c02e941b061e0e0c83940b180860174a0d840b24661f2c3e88793102250ec2ab83df08aa2d3c067825922da008204ac0131b623a1c04a409783ea36b204ac0131b6200740098db30127102c0098007145e307a047c24d1bed01ce01386e0808b00944668015804a4e0a009c013008a0052037c7b5076a3b52024c47d1dcd011624280448027012400983548093004c0478bb6808b01cc00980b30029006e00d84291f5d004e0228049090a00a402480450fe601cc6fe8073011e00a402480451c062b7498883bd0cd21fcc023840d0ac6004c0bd81770832088c3e4855b1c6223d448e92cd2092164413f80e700de247a022c049012a0aa40398009011e32d4058809301be0112049c073009202541548009012e024c05880f7055231e45ee8cb71cfe0e6c08e8f3f0762213a058c07300920aa40048095008a024c047807300920aa40048097012a32d486a8467005231e45ee9047121209ac3b28815254e1f2c364842f1f0a107465b84e92951024e0248095012e00a404783b701264ef4285848704160fa42c985910b060aac551890b111e243c29485250ab208947e44093809201cc1548009012a011402480730552002404b809318f208ec6564093809201cc1548009012e02540498c79195a4d540a78fee812701241548073012e002404a80b1011e00a465a81a308320d9c8b58a970f96148c2178ee501d2454c01c85630dee429c30f860f012616847d982590b861a6c17886c90cfd025e0398049012a0aa40048045011e012403982a90012025407180f1196a03e40b480df0ac632bc20484190f961f4477287a30fb232dc01d84f1012e096436683970b860ad439185a102e103e6154800917ba03de154800900520be448440f181c6025402480f10a06119c2018169284653f2078c04900e60aa40048095008a01cc02482a900122f74047804900e60aa4004809501c632d42818467005224241359307254e1b2421784ab214e05fc65b40e381c6012403982a9001232b4024809500e60aa400482b081c701cc02482a90012038c65640e98f963b9465f8f5e81c700a402480730552002404a87cf18d210d4867916b0f760fb4403945a808b00a41db8cb107d245142938227008a52fc2bc40b180522f746569047121209ac3b29307254e1f2c241841c812b01cc0718048811f023c04a84850029023e0398015055200240478b74812b01cc5da808f8162102c0398029009248cc15487cb001245ac772842f01d203c4047840302c60254a25408f8052102c8b5842f24661f343ae87cb0f6a1e4c772928b296e31ec0478c6b01ee445a047c03902be0dec0578fd5011e011444640f780163a02078c2a900124a2c65940e98052102c8b5842f24661f2c77282a900124a2c07180e901ee117407840f7880605a425980958d9252d412c809481e30ed47a840e9a51632b4014840b22d610bc91987cd0eba1f2c3da87c9251610d4634815b00720dec057804529ae008428f845d03b23a6a071c2a91e2d0376140949708160ed49198d3d1ea254143e88001009e20441b3916b1ca214a42929325083e41fa068c46d02c202bc01f9189272e147c8149453062502c6039801501622d8c937807301670aa419640b1a5160aa4004813f17b902b613486d106e252d2039ce8700e5029e1a38bae80e700740398bb7013a01cc5b1409d827e0052045c1071a9501fe02e941b0116491c7a6927f1d1a065409382fb24b101ce024825b00fe3a1c0398288812300746a5407f809200a42dd83b5081648cc0e1916b0f961f443d188110cd216b403f841f0f7d01fe3c9827d125250ec159857300fd02265f88435187501ce024807304ba00a4466813f01ad01ce024825d00e6476c204801d296237e2039c0730091020e09f804880ff01fc2d487bf0bf217dc35885130fe101fe34286870bf501de7328dfe80e700a4962404d881a013202cc1a505fd01362048b78802b005403990b100b201340398049000e2d8c03b801d169901de02e8297270202245b1801d029649843b287cb0c7a47f202cc007009201cc026801500ee2e3402c8091013205b403f863d179d01fe0a592610eca1f2c02591fc80b302445b18b8d08022a4402c92610eca1f2c03f93ad178d01fe2008a9100b206b203bc049000e52c404840598296051c5ad401580922ebc03f804d00e60124003801526b601649c88077013a029c03b801d01064e441f592d51f7e06d2053c01d076e2ae204ec355003a020c206814f076a027496a816f1d461f2a041d2c916f101de00e8b7117222e3c206925480b3001c024804d00fe00545c68077015e11cc0af919b029e0d543688874802b01fc02680730092) (ReplayFast.packedGroup 6 0x1dc0248013000e005415485bb0192037c0748013000e00546da84f106c103a60098007002a121464d40c980ee46ec09040778026001c15480150b76012406480e901be0174a528077022636b46978db5275a1b3487787ca8227100c00a900b1efe05a412c818310ee116ca2e83f908421b242d08a130636170a03bc0490192004c00382a9002a16ec07480df0be201dc3e58ee51b56464c6da40e99062032601d80130092001c15483308093012403f805f0026001c00a82a90b7617d440794b101d2429c61d8c4509ee0322074d4b10092017c2b78013000e005426e8c4317ba420c3b880e90ee9012686a804881673cdc0098007002a36cc697840b016501268dd80131b56048c20680472376044c0098007002a0d845a880492111048e08991bb023d04862b78013000e005415489b7023e011c20692cd0ee21dd40748db2823f004c64b411380263cdc8dd8dab0026001c00a825f1a5e042627c80fda0da053c40240f38f961f44074cee50f26204405440e7802636aa071c0a9002902ce9a2879d0f363b943c987c50153390c7af86651d0250ec0ea80b28127005400980070836020e3e58f811dca07a202fc081002a004c003807f07c2020c02f80930bea4f4c0d090470eca1f2c0128233197a4cd4662409380be004c003808300fe005482387650f961d8c7189083264617d48108cac80bf004c0038083002a01fc049880f07ea14e41f983e127a6152c2fa8521208e1d8c718826b004a038c7928563131202a402f840d128a41242ea84e902de09e41a88fa120961bf40119073040a41d42cd40e3804a08cc65a40a98ac60f842908a93195a0ddc4a081cd196d024e00a8013000e411c3b18e310ade17c484180cd0125020e03f8013000e0aa400a80e3010617d441880a91be237e40d38d4a81c701fc1f092e500ba00540098007208e1dac3ca87a304d6491c22a82790566088402185f50a964f4c0679499004101fe0098c1f002a004c003807f0225024e1358253208e1dac40392910cca20443d194cb0566088c059407f8026307c0498013000e0054823826b0ed61e8c9238279056a01fc7a6924700ba411c3b587a304d609e415982230eca1f2c403856f284e4ccc1f688150b8219940598db30ac6529448e84db213d02ce298932480ff411c3b287cb0b760aa420c841d08124cc440a80df0e3e370203bc07701be083420e40779b724cd46df401580fe3a1c03b8015003a02cc009800716fa0c0c5b540b3813a2d8a04ac40d16f901de03b807f802a2ed203bc077017a025400e8013000e0aa401e805d1d22491c7468e7d00fe0d7203bc0bd002a2ed403b80e700ba01dc00e83fd101e010c86385510026001c154832b248e3ffc1af80b329be49741ef8455019e4e5c93f4077803a004c0038b5f027e2e82039c22700e5005600a80770026001c8d58cb281b70aa4150862f2131005674380150026001c1548077003a0a8404a80bd0bea036c074822704f6038a074c047081a023c91e40db812a00542fa8013000e0aa403b801d054202f406d8227019a038e2fa90c70026001c154888502fa0a4a06dcbe3027e3322061c27d17cd00567438013000e0aa403b801d05420054061850b090e038c45c40c3812a0ff44078013000e01dc00a801d0086154406d80e90186038e13d80cd84fa32d2061c09507fa203c8638e6d0aa2010c0098007055201dc00e82a1117e18cc38680cd29be038c0618120819b004c00382a9012a0ff4407887b14b605f405e80cc81d300741fe880f2062431c2a8804305520a8444a88850c66023c13d81232042223c39c84c304320f4c08f8021087e033a00ac013000e0aa403b801d054202541fe80bd01d2010c2a890c7101e036c0798a5b1e0639b407e81090c661c3400a81219176230445e8121109a197c19085130a55042615482a1117e245c490891d0ae2023a07ec3fd101e007410a944f1c9503ce1fe880f0552007415088850212023a074c013000e0aa403b809507fa007405e80430aa2431c818880f01b603a4319870d01fa04247368013000e0aa443d80e9003a0a8416980f30242005613d80148247042c5ef8a2f19790056009800717ba099c00a4121917623042b888bc81e7004c00382a910f6296c0be801d0c66086410a8fed1e6203cc101410987fa203c86385510086047c084868d0d12130a08fd4df01c6130c3539075227e0f7a084c3fd1ffe40c4863855100860c3c83981e307a60e0a07ec013000e0aa4150808f117622142978a5b1cda1f9446088230cbe0c6434c88b1041e2132074c013000e0aa400e82a1112a22fc48b817d14b621ec736892104f604c42b8891d043208547148fed11260b4c4a940db85520a84110822701b622ec45f852f0c661fbc3f2870d0f02208c80f8695117a230410c8acc81b7089c047c27b026101de04a80bd283603a4047833d012a03a401e808f1d260ffc03b8013000e0aa406d85f500f5036e04a80e9011e3a4c03b805d0026001c15485f50c5e12b457c811d1bfa089c498835f2701023e0098007012a01dc07480fd021202f4047841d0f9a1d74086811f044e01a406d8af8823f0254074807707fe203c6fe410d80ba506c85d8e91248e39f417e81b701ea0712084c2a9020700f419840fd80ee025407483ff101e3cdc00980071bfa089c07e87cd0eba)) (q (ReplayFast.packedGroup 6 0x54009800704d2020a04ac013000e00548bf805f808a2dd202ac3ff008a005402a805f08ce05a477a83f91e0e1b242d082590b86201c3e89233012a106202fc04500be2eba045d17f16ed017e0228bb7008a004c003801516ea28f40564055807a465c009800705523a440a18e7d04b2011400a85bb00aa15bc31782a1117e017c1a38083900a024a02fc27b16ed01560098007002a16ec8dd805e80930114024808316c60054009800700aa022c74980a7083a1f2c7729481207a01745a4941b060224aa053c04505e9022e0228059083a1f2c77280150d262eba041c049008a2d8ca0d805d002a004c00385bb1692015404193671256148c04584e91c661072045d41b00ba2d249b3892b08ce1de433980e2810701145d780150026001c02e8f1f0116020c20e408b808a029a03dc045176d01560228bb70026001c00a92330fa220443e58ee50816097c721827d287615cc7ab4049808a2d8c02291bb176501160098007002a01241358025208e1dac3b387950eba01147fc94271f4a3d540058c20808b004c02280e08093011402a8013000e01248d58bd8809301ec0228049248e0b0c302948480f701540228013185201140248015248e0b0c13c85572a090116022808b0026001c03d8015016209aca13937105f1011602a8013000e0aa402480150b76010c02280db07f6119c81e80b104d6411ca1382e10ed60fb4274880707323ce421d82770faa3ed206dc013000e022c03d8227002a02c413590471ff24dc41708767072213a43ae806901fe030c0c081ce81874d5463c40b1811601540098007002a12145ee40458026001c154808b002a16ec024862f00f6089c44a82a5117e02c400a8013000e09ac02240b180aa004c0038049002a16ec06d80c2811701ec0098007002a022c92382791e52004c003801504be004c003822700aa517c7ab408b81160fec02e807b0092004c0038015248e02c407c84c1016740f40d1823481630aa492382270b7618bc1af8894811701ec0098007002a022c135853a8117015461d8013000e005412f8013000e491c13c807b044e00547ab82b307da0f743ce407f987613ac61e407b80fe01ec00a8013000e00941358049153d01ee03d807f8092004c0038015283601fc1fd808b04d6009482391791e1a1dac1f688070b82148c021903d129e2c1421d82dd1bfd01fe0458043160a004c0038015208e1d943e5841d004a09ac8bc8f550d921dac3d184091e1a01fc02488c91bfe02cc70492471f1a02c2059c0150026001c045826b004a0b8c8bc40b1a8360174923818720c21bdc2828fb11e4213141a884e501ee11c483a89aa80ff01fc02480150026001c03d826b004a2a7a03dc0550092004c003807b002901fe9238279016201fc81e81a300aa01240098007002a3024135802522f23c342048d61046a3562058c013000e00540459047291a1daa045c055009230fa03dc48517c5017e154862f0542022a02ac0550026001c242801480ab015408f81bd0026001c00a848500aa32b40588013000e017c02a807b044e005413486d105060e8c65b8e39195d02c602a8cad002a084463c407b809201540098007002a01b62428cb080ab015403d803b1ec203ca02ac013000e02cc11380550fa21e8c03640558026001c00a80b100be01ec01d8f61055216ec02482bd083a13a41b48403246e0b0c31b85fd07d201541b6407b816202cc0098007044e005412f807b1e6e491c13c82b31eae1e741f684091dca516c6db407b816602c40748013000e005403d80e681e702c4074c0131a5d039e78580e68163506c02e805f16920cf405840e388ce3cf43bc84551896285a058c0b101c6350c07180150026001c12f80b3044e4c641d186931a8a20243d2819120ee0aca071c0b30026001c02e8b4907fe089ca0d805f002a01b413482110f3e4fac3ae8deb00d2264c08381b919fd03860248dae819309a407e40b3816601240098dae816701745a4805f28360cf403f80b1a836017c02e8b4921760bf473e92471e6e01240098007002a0aa42dd810d01ea2a8495b83df24be03aa03fc0491a8e005400980070092097c0848dec80f71f443d1905280bf00542dd80490026001c154862f00be01ec03f408b811e22fa02fc05f007601ec00a85bb0092004c00382a90c5e0fa47d38a851e12146c0598a051e5501ee02f84030092004c0038015055216ec01e8e9300f612b4045840b24661f2c3e88ee50f262044058822704be09f47ab40b18816004c07180068117047400a85bb0092004c00382a90c5e022c42b407f8552038202fc05f0026001c03f810b08321f2471880b1210632b2058c013000e3f3400a407f802a004c0038ffd00be0054009800700ef121465a405f802a16ec0248013000e0aa431794850026001c15481031e6e017c03b8df124661f443d1806d1a8501de024805f0026001c00a82271c22102c079923280bf3cdc0098007002a017c7fe80b10fa21e8c6a5806d8026001c7f0801480bf3cdc0248013000e0054113805f0f961f447728793102201b420580a880db01246ff405f9a8e4fcc6ff4049809201dc02f807f07c206849e9405f80ee01fc2fa8013000e032402f8015022603a45ee806d1875044e03b804900be30f2074c07700be310a064c077009201fc1f092e527a6108498a4077a376) (q (ReplayFast.packedGroup 6 0x24053806d28da3c2a053cd8709f2149c78587cb1f023b942df408380ee004c05180091b06409c0038033010501f603e800700662604041c083090a030a051c0a3230e001a051c077002602940518007006602340224083a8da107203ec00700f300cc6904045802a0d82018c033014d004e03b8013008a02b4041800704de00c44ba806f80f2001c03886d100fa13e4894840d274e1f2c0378d0280f301e46694083810602b60c780068107001c851807100c6057c0418bbd18d6149c01785a704c62c42041c40d1bda522c67f4045802601dc0518031011a428c0a186d1010500c60038e7704de428c11c803105520b9ca178057046241644bf81c1037e06cc02290a1059a0e341a840a3802a36aa046c0151e91004e009800700e220e41f293510aae2f7462182872a09004e0468077002600dc05680a3081a4b543e5806f187d02b601b808d00ee004c00a8407000e01c45ef8c4925aa149c3e58ee51c96168462640a39ef2001a046c00720f600dc003807100ee023402b93c8811b022461f852707721edc3e692eb0831020e131811880ef023403b80a3016202b400481a3000e020c80c883904be32c420192370b42396476d8807005e1f4420e84e90c6e31a2041c485081a02b420192370b42001c41c80831b0d02b600380ad230e02ce00a8c968163028c01b800917ba121460940a3a162001c0388bdd00ee001c41c8c3f081a0d6401b4095881a0d62041d47b083101de04680950146020c047800900ee02c2045c27b1fc6022c3cd40b18106362a047c0151b65020e00380b10012020c12f848518f2023c1f293510aae0334a6594372689023e9198ac50fa2149c3d1808f1fc5020e058801504c602cc0418ac50a4e35c2059c40308ce0fe40038057006200541a683e50a8e4d4428d85b90c82495c05984b1095605ac17740b38a02134c3188d8d07624f1450d40b1802a001c10b8c97015b121405240a7802a34ba052c0151ad5028e003818f188602540038057046202340d1840b0b4600dc00492330f961f4477288110c1a02941ab8281292e028a052c40b182e2f5ca458beb24661f2c3da80a30a4e0ee421780d08147305c53b80dc813b0c241868305043243040ff4095a162310c003807100ae08c404681a3012a0f942a3935108b2159c5ee8263050e022c3ff8fcf296a31143648316812b00dc0038071013a149c04a8be2813b098c562409584c6020a045ce311cba52749664083850e168c91982db247d013602b82a905ce00d411c87dd20ce4282022c1d90b0245c48194037983e0056026808b012a028c00a840910cd005600a801d006e01146fb4037800e020c01981a3002a022c02683e300ae0f6414c8459012a13e4051803728a2520ca8a80ff013900de00a8045006e090a051c007002a011401b801d12e5025600a801d000e020c022809380663522045c045000e020c01981a3002a007403d8dee809b001c939808a808b001c9398007010600cc01b82cf009a022c04980451959024e0038083006600dc63c408b800e020c01981a3002a025401b8bdc809b001c00a80830066068c04a82cf006e2f5c63a804d1915021e7b3841c806f001c0418033002a068c04a8093059e022c0438037081a219c136409d829a0e547e092de812b3d0c2b4805707c60f641ff8799144a07bc15f89931d324de40874093802a00dc188408b8106001c0198015006e0b22043c01501060d4c01bc099000e020c0198037010e0204167808b008a0a12045c007010600cc167808b0106360a045c087009a00da043c015000e3d0c2b4805707c60a641ec80830066068c0458037081a020c043906d1825021e003808300660b3c61d4037800e020c01983e3006e024c6908087059e350a049c015000e020c0198f430ad2015c1f1829907b2068c601808b87fe1e645128553057e2fcc0f74085800e00cc2428d2481072a64003407b80ae0f8c7a1856905320fec81e88ad275d017e31183a90dee14148c6405587f645f49e595150a7e015202cc0510146065c0528fbb230a0a7a02ac3e3250e4e5417d856d1e85012640487a5268900560038379002901161358044802b005400383e300ae0a6401b80331c8a0b1c82f8f8f20ba0c1c7a190c1140a537c9974015802a001c7a28048809b09940224049800e015c1f180371e86091c1ec404589f2217a00ac00707c6015c1ec845903460a6401b908120ba4ecc78781171e2a3b8c99783f301a64622009d3571875001e0038013008a2e6a003c007081201145d88049002a0fec003840d009a015402f4049800e10240228bb1000e103402f80150166013200ac045175e001c02483ed1e6a0052003c0592586004c0038049002a09ac042800508321f2c3c98ee504d60a8a02cc013000e01244b4801480ab061c2338e210c16491a026c07b013a0126022804900aa2d8c02680450026001c15480150b76020c04a805901d6008c520833c8107004c00382a9002a16ec04a805901d646ec3174059808a13c45d8404d808a016400a8013000e45fc022804d16f22ddc275809280ab01140248b6300aa011400a85bb0106119c04a84e91e7240f451f80e2810701540228083175e13dc04580451c722ee2045c045068d020e02a83ff008a022c0498083081a05545148a2b03be2dba045c0450026001c04580148107) (ReplayFast.packedGroup 6 0x11b41fc84451715028613d81750822117c05090010ee1038612f90d881bf100c23683f90b6a033c10f8fb281ab495c06a404f8b460a04209839504d23f8c8eb879d0f3605d40b98ee51c621f142e1950b049239349b18e510a4a013c37987f90ab9001608e80a710a50006209828711b60994002800105e503462b78523250a034206ec2d105ae0dfc1a540d18a46034435381fc81b709c416f40d984ce478a06bc02301e1035602181f280df2ac403740d3803a037a006c2a90019034629189a2819f110445640cd82b20c7a065c0430795032621280ce81874814734894e817b07fc865820281671534223858c816301642f880ad05520a0474382a10c5e22fa056c4031cee00c2003c0071381029e00382d8814b001c09940a3800e12fa04bc0071fad02560038c348127001c5854091800e2c3a047c0071bc502360038dce8117001c6eb4089800e372a043c0071b3902160038cf48107001c6e8407f800e374a03ec007161101e60038b0c80db001c6e64065800e3772030c0071749016e0038c1080b3001c65040538a06119c0ae934703025332022c0071b92001c69b8365002500de0038dc88063001c6bb4015800e34da009cc2d000f00540228031006e0164009801d000e01c4029802d00da362c9f4841c80b300c4003807100b1014e003803300a5011600a8013003a00c400380370a6a310a018c0150062035c0094037808a005601b813b002a016c375923280b7001c00a82a9006600dc02d85351805016600380350066004c00e806500b20cc202dc03118f100de00a813f006d005600a840b00b604d4030405b802a016c01880070a6a3222030c05b1825005600a8d6b00b7001c009927900e2016c018806107422f7203bc1db21f9016e003805b00f101960038035002616ec05e801d01aa0cc202dc031000e01c4030806518f2001c009803100e208e4138805b00ea32b4634932b196d0196003803100e231e400380130472016c1388035002a015c4bf807680c3001c03880b3006300c441980131d0e0182018c01300620192030c013003a310c018c32f00263a1c9198d2318264abc0188287064900c601892330f9238c403e85231db20004030407d806248cc3e48e310f961e4c0098271000e08e420685811fbe074c2d6828703e2145c12b845d02de0cdc0a04077818a007c84b403780263a1c01b40758c5247ca036c013003a3d2a032c01d011d00c6018800680a702440094045802a04940094031802649e401b4013800e004c0188ad9196610340298031225a0112029c013000e00c456c8cb300ca014c022806d000e004c1ca840d055200cc116841b0fa21e8c13d948e80db001c00980bd00ee01b4037c057046200d40af9219015e11cc8c4818d027901b6009803115f6341420692a9006101960098007008a0aa4049404580263624018800715b22d340098007008a014c13789751a090116022803100260fac3a28c40808b001c0188ad9008a2d34022801300a643346a4405380263102022c013000e00cc6944031802600546d84013800e063c029801300624ed40038ad9008a32c2029c0130062001c56c80450c7a3222018c01300a60114059803100ca01b40438015000e0aa4019808d1b56025ca6c8cea80db00540188f110eca1f2c9d68dad1b66107400a84e909fa36d437b897680cb004c09f8053802a011400380b300e235aa022c013081a0944009840d000e01140c78381014a0116009863d00260114206801504ca4f0c6d588cd000a00ac675814b298244f2022c013002a34bc0038057002a4f240d78cea802702b40098007008a2b64029806500da01bc03a8cb100de004c022805300ca01b40038ad900ea019403684f322fe361a03ad3ad0f963b942938e4306823222037c013008a014c036806f000e2b64032803318fe349c0368adb22fd01be204835880db01940038ad900de01b46608d9504d2022a036c00715b201940378033002a02545cf807500da32e203ac879005e2fa4636406f800e00cc0428c7c80cb001c56c90cd00de37d473b840300ea03b4032407585ee37b2032ccd71a162afc6378ac100c901be866800715b201bc73b84030812121c03a406f9cee100c03e80ed1cee100c0378d0880fb149c0c281f91971014e003804515b2004c0778053055200cc61e902317c60d3c6044053800e011456c801305ce014c0198c1517fe305c1a08bd680a70114029800715b2004c0778c3d065210543e58ee5187e40ac0224053800e08e402d804515b2004c0778c3f0a4e014c03f808928ed016e55a800680a7016c022800715b2004c077805300eb40dc20a40538a4e001c11c84f114da31140298bf1005e0ef43dd88072055016e0098c3c808b004c003805b055200cc0d1803700ee121c285804500a2506c07280d90c5e3da47c390132352181406583df05fa116c03a8fd90c8a194433083350dce3c82022c007055200cc0228077a692001a022c487008900c600382a90061016e0098015000e00dc03b807d0066016c6b78d1d022a35b41ad841a80fb01dc0038057002a01c403e90cd090e142c41e90a304de41640a188a701fe105c3e987890106028c79185bd2121028e00a8dac810732646db913b1a6101f600a8409081a326a03bc015216235aa036c4f90191004e05680130146002403b807d0106)))) (q (q (ReplayFast.packedGroup 6 0x42c40254011801a002c0388401005a017473b801304e200540308093012209840a592ef0ed61ebc01f804d0086154486391a322460042026c015010e0fa4561895526a6148c8db811d014e24ca01fc2710ff6151458d82eb0a661b24082807e805b4fdc0064011a07a01dc05e400d801601c40419503002a0044046804b21464f3c73b826f1e9a0fcc00a812904c6439c00640118016004466a80128023002c0388061006e540c00a920f0ed23954138808300ba024c048826100220ff40218551218e203c217806d054e13ec044807f22c218a48a38fdf01a2036c76b8327014e24da008c26100c200dc00a920f0ed61e5403d800d007e06449f18efb066e074c478400b8016004c0088009010e00b47499349009300540188395011a09a404194a30f3a1e843c987870676493c04280a7066e051c0d4816f288100b60188011011a020c01b802d002a0124a5b402d80220024043800b0392004a008c00b1d0e004a006c11d014e001c49a400b8062020c00585bb04d60024043800d002200b400a804d0d2e09f41b9879d0566088402a402d87f600c413585a30066140c03080250539004600580830b46014a006c00b0b7600240438031010602240168015002200dc02686970c5e003438686ef09ea04ba026c04304d60184823876b0ece201c3ae877b0492148c82892dd010a029c217814523150046018802d002a022400585bb0012021c1358fa3054e0044075842f00c21ecc317402d81060224207800b0b760024018826b00660184823876b100e20443ca827d1cca02a2008c03101060044044400b81060234016804d0122024c018825d218e467c01b800b002a01449bb400b806200cc030802504ba431c217855100860dcc98f875b0ed61d9c3ca877b1c92002c00781d300ce088410082eb02ae031c3e78084809b00b40468031010602240268015218e10bc13e825d054e00dc8918085072a07b2026c089005a023401880830066018412e8011006e448c042815100be478a008c25d004a103c22f87c7263e0044868402d809a020c018825d010e00b498f80518ed61e54927833720f10136018804d002a021c016808d01060224207807b00de014403c806d06e609f412e931f0e5a1e7415987670ae61edc5474079806a00b41da807d00f21514120825d263e1dac3b187670f2a118c3bd924f1c92003c0e981d703aa4cfc100808505d6051406380bf08660402037c031010e020c0308015005a097498f876b0f2a493c72483370016456c037407b8112021c0fb8036809b021c0188083009a00b412e931f00bf1dac3ca93ef249d013604383b501060134044840f00660184018803708be1f1a026c187009a130472f943e809b00c4043808104ba1f3c00380a506c500be00b801b805e017c03d804d0b4e09942dd801b0122024c030803700623d743b58807211a028203dc07b00be00cc017801b01260184018836b0135017e017805f015a006c15482e500f600bc048806104ca3d743b180b50112140c07240b59c620184048801b207a0fec594816f08da49dc05a8fb4815b2a6400d40a180fe071c04dd30b00d901ee017804d00be00bc030804700360cec030801500df401c042404d805e013402fc5a700a73cd401b404d812601ec00d402f809a00bc23c801b00264f3c018803300c2011c4ca80c901110136017801300360ffc00a84790b760264026803104f60354368839511863afc477404da79e006a017c01b0122024c009833d006d00a613482b68037021c002c005002f00740464005802e00b4002801b00624c243b587630f2a38c4135825104f63f2c8d08411066e002c044939b0135006e00b85bb1a7d005e0148017055200cc030875100da011c00287cf0552006c0444017805200140098015005e01843a8801700da001473f8037040e01fc8539368805f001404c806f01d900a6009803127fa001200dc0d3009a01fa00bc0150112005c0508036802f02645f44005803a021c0468085002e001401780ad00d9005e002801b005e018c009806d0ea2396c01887bd0ec24acc00a90b1006e09bc368805e800b00bc002801b002e00a486e80368053018c0294017805e001402390070029001600b801b005e00a40028013006202ec00383bb0f761e540ad8a15066e3f2a05dc093017500160318013002a4354003844b0009005e073801b005e038400b801281c310d423c8063002a112c08e809710a502b6a798e5a8037021400d8088809b1044026401b80360bdc01b401b810a00bc00d80ad045e0222056c0ad017200c2056c047002a263c044401b805e02b40428013011200a4070816900c6006c93b920902de0cdc8e240e19a220052056c0ad002501361cb80e0805f00bc03080331072023403680870062005413d80fb236900be0178061107202340368085010e149c05c8829002900be073806108f220e401a80570472013400a808d089601b4042808700260524293802f086a09bc83190590f7203fc3be880301561b4413185190aaa26ea026c04d0025039e01b90b1002500661fe80430aa2431c10d8271003247e405e85ed04321b5c8d340c9a79e0ffc4c9815b03020ab42398a151ea63d8c19f80b520d226ac064823f10f5017e22583e900be1b9400389f6809b015c118826f04724e8c02640e587f6488c7e189b081c7) (q (ReplayFast.packedGroup 5 0x21a013c0470001002e013800a800b035c002404b804e034a024c02701d5011e45a8004808b20c400240418146001201fcb05000900260028027001100ee77f8004806b491c0024031804e00c2019c027076100be0138276805b0174002402baa060012013c00526b6000200bc0170001007ea58800480373cdc002400b84c2002a007c00f00650066031811c80230e3459a400f80e20012006c0cf07f616d44d8400780c200140038001003a2b64043400b80b6097c04a4007a4e60012000c0010015001600080588007000400e800a8003000c01b8005001a000c000802b008a001c0cd856f00220aa4027808729ea003a008c03121620012007c00d003616ec0248086801b02340028003007609d49ba8036800f026405840038006001600080128007000c8668004800700540a7800d000a00ac2098479001e02142258007050e16b4001806124f20234131826f1149003e1ff8e770009000e023809f00061dc2006c00d029e0052006c00d0da23aba006c08d29920016743800500620234015811100290016002811b011900160188033005652dc3ff8e3121060182001c027020e1e4c035800301820034007834904ad00060008019000a02143e7801500c202440498011005642f43b88765241e00dc20080e2800300ac53780870002434c046401980c200ac0168019005e007ca8e8086803f007c015802f0166010401280470826448c42390310112024401b8a33015e4e5c00a80cd21d218fc0f1402f810a0016002801f810e00660178a6f01050016008800521a60182002c00500321dcc3ae92b30029006601790bd01050046046802f0002020a002c02b000a00d40158005008e00440188e4d0ee21d9400f40118122024c008802b005e001403180b70132000400c808c80230044025803f0061012e1a1802a807f4a940434035806e47d49324011805e020c143802b002200b6000808c805700bc0414011803a020c01580050826410c3b8876524ca00dc002841300220bb400e8063016e0264043803101220062015c01d000a01b40398082803f054406c40118056410c51387710eca1ed47f59260800b0184008801d000a059c0434011800a0044046808700c217c40158a9506f200da008c08d0036020a002c061006608e404880b9011a0aa417680b704e201d403f800500ae4164008801f03b238bc1ce82cd071649da008c0570fba00d413880c4800b00dc0a983b7016e001c225803504e2448404880050056026498290cf00ae02243dc9059013a1df407f88030156153c0f391011c96174c06e400d80d61e4c8cc80c080170164041800b001a00440469503002a) (ReplayFast.packedGroup 3 0x3ccc06f808a801b0034799808a8063001c0188395056e1e7c3ae8068807f00dc003403380620e540cd8033000e066c0058019006e213a01cc03104be005a01bc00b012d00a601692b6804f089c0184025805a0f7a005c0030012021c00580450001002e0018027004a001c01a8279001600c4732806c804f004c012ce7f0006009400480910082009c04340258012021c01c803f00c2024453983ff0002009449589a5085e10fc7da845d0062005400b8037072a1b440a784910fc21e8c036822700510096018852314e6005400b8061229e00dc1ca86d100da089ca23401d803a002a007c00f00c2009478e40478012))) (q (ReplayFast.packedGroup 2 0x1c00180910bea001406580490e1a030c008800d08520f44a6780210c1e033c2d083cf1c4e07944e289c7133a004c3878027001e023a006c091004a00a4304900f24990026004803b0029002600b80070072002404380330002169c01f870d07fe00f400f80490096008c0488031004e019400683cf0aa6) (q (ReplayFast.packedGroup 1 0x600080070016006400280030072212a001c009000600ba004c0030011001601b80148003000c0238001005a010c7978e93003a00d481e83fb0036) (ReplayFast.packedGroup 0 0x1f0002000c0cd800b000e006401b850b12da2152001c02b0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34907 : (runProg 6 (evenMask 217) (s34907,get4 s34907 0) p34907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h56 h72 h77 h82 h85 h94 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s34907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z933 82),(R (R Z5783 u36 36) u56 56),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1939 101),(R Z6938 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2836,(R (R Z7829 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z247,(R (R Z4783 u8 8) u72 72),Z247,Z247⟩,⟨Z1158,Z6098,Z1158,Z1158⟩,⟨Z2336,Z7080,Z2336,Z2336⟩,Z2999⟩,⟨⟨Z566,(R (R (R Z4872 u8 8) u56 56) u72 72),Z566,Z566⟩,⟨(R u91 Z1383 91),Z6550,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2464,(R (R Z7273 u44 44) u108 108),Z2464,Z2464⟩,Z3257⟩,⟨⟨(R u77 Z754 77),Z5171,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1585 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2677,(R Z7665 u104 104),Z2677,Z2677⟩,Z3432⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3858,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z989,Z5887,Z989,Z989⟩,⟨(R u121 Z2093 121),Z6995,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2892⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4802 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z6154,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2368,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2368,Z2368⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1404 27),(R Z6625 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2537 u97 97),(R (R Z7427 u44 44) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3283⟩,⟨⟨Z784,(R (R Z5378 u36 36) u56 56),Z784,Z784⟩,⟨Z1642,Z6846,Z1642,Z1642⟩,⟨Z2700,(R Z7743 u104 104),Z2700,Z2700⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1031 82),(R (R Z6004 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2160,(R (R Z7019 u44 44) u108 108),Z2160,Z2160⟩,(R u121 Z2931 121)⟩,⟨⟨Z481,(R (R Z4823 u8 8) u72 72),Z481,Z481⟩,⟨Z1234,Z6219,Z1234,Z1234⟩,⟨Z2398,Z7163,Z2398,Z2398⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5065,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u30 Z1501 30),(R (R Z6646 u44 44) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2578,(R Z7467 u104 104),Z2578,Z2578⟩,Z3311⟩,⟨⟨Z816,Z5491,Z816,Z816⟩,⟨Z1749,Z6872,Z1749,Z1749⟩,⟨(R (R Z2776 u38 38) u56 56),Z7762,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4755 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z6056,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z2287 37),Z7035,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z509,(R (R Z4847 u8 8) u72 72),Z509,Z509⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6461 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2430 u103 103),Z7232,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u77 Z704 77),Z5115,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u30 Z1517 30),(R Z6723 u104 104),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u99 Z2623 99),Z7484,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3359⟩,⟨⟨(R u82 Z913 82),(R Z5659 u56 56),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u99 Z1847 99),Z6896,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2798,(R Z7811 u104 104),Z2798,Z2798⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R Z5848 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),Z6942,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,Z7833,Z2845,Z2845⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4787 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1167,Z6122,Z1167,Z1167⟩,⟨Z2348,(R (R Z7111 u44 44) u108 108),Z2348,Z2348⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z577,(R (R Z4883 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1388 91),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7278,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3262⟩,⟨⟨Z760,Z5178,Z760,Z760⟩,⟨(R u91 Z1592 91),Z6762,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2685,(R (R Z7670 u44 44) u108 108),Z2685,Z2685⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1011 u18 18),Z5958,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u121 Z2106 121),Z6999,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2900⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4807 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1201,Z6162,Z1201,Z1201⟩,⟨Z2375,(R Z7150 u104 104),Z2375,Z2375⟩,(R Z3103 u108 108)⟩,⟨⟨(R u77 Z647 77),(R (R Z4902 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1424 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2558,Z7431,Z2558,Z2558⟩,Z3294⟩,⟨⟨(R Z798 u8 8),Z5431,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1652,(R Z6858 u104 104),Z1652,Z1652⟩,⟨(R u37 Z2712 37),(R Z7747 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4734 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,Z6010,Z1035,Z1035⟩,⟨(R Z2164 u108 108),Z7023,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z485,(R (R (R Z4828 u8 8) u36 36) u72 72),Z485,Z485⟩,⟨Z1242,Z6227,Z1242,Z1242⟩,⟨Z2404,Z7168,Z2404,Z2404⟩,Z3158⟩,⟨⟨Z684,Z5082,Z684,Z684⟩,⟨(R u30 Z1505 30),Z6654,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u82 Z2582 82),(R (R Z7471 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3315⟩,⟨⟨(R Z825 u72 72),(R Z5538 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1760 u97 97),Z6877,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2780,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2780,Z2780⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4759 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u30 Z1110 30),(R (R Z6074 u44 44) u108 108),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z2307 101),(R (R Z7046 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z4854 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6466 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2435,(R Z7249 u104 104),Z2435,Z2435⟩,(R Z3210 u94 94)⟩,⟨⟨Z712,Z5127,Z712,Z712⟩,⟨(R u30 Z1525 30),Z6728,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u99 Z2632 99),(R Z7644 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3376⟩,⟨⟨(R u82 Z920 82),(R Z5734 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6902,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2802,(R Z7817 u104 104),Z2802,Z2802⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z5852,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),(R Z6974 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u103 103),Z7838,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4793 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1181,(R (R Z6141 u44 44) u108 108),Z1181,Z1181⟩,⟨(R Z2354 u38 38),Z7115,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3052⟩,⟨⟨Z596,(R (R Z4887 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1392 91),(R Z6605 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7283,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3267⟩,⟨⟨(R u77 Z765 77),(R Z5189 u56 56),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1606,Z6790,Z1606,Z1606⟩,⟨Z2690,Z7674,Z2690,Z2690⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z5969,Z1021,Z1021⟩,⟨Z2122,(R Z7011 u104 104),Z2122,Z2122⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z441 65),(R (R Z4813 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1212,Z6194,Z1212,Z1212⟩,⟨Z2379,(R (R Z7154 u44 44) u108 108),Z2379,Z2379⟩,(R u57 Z3117 57)⟩,⟨⟨(R u77 Z654 77),(R Z4948 u56 56),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u91 Z1428 91),(R (R Z6636 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2565 u18 18),Z7447,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3303⟩,⟨⟨(R Z803 u8 8),Z5443,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1656 u94 94),(R (R Z6864 u44 44) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 Z2732 101),(R (R Z7751 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6021,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2169 u108 108),Z7027,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z497,(R (R Z4836 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1250 u72 72),(R (R Z6322 u44 44) u108 108),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2412,Z7190,Z2412,Z2412⟩,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z688 30),Z5090,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1509 30),Z6678,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u82 Z2586 82),Z7475,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3322⟩,⟨⟨(R Z829 u72 72),Z5591,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u99 Z1799 99),Z6883,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2790,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2790,Z2790⟩,Z3694⟩⟩,⟨⟨⟨Z183,(R (R (R Z4764 u8 8) u56 56) u72 72),Z183,Z183⟩,⟨(R u82 Z1134 82),Z6080,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z2316 101),Z7050,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4858 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1353 82),Z6471,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2443,Z7254,Z2443,Z2443⟩,Z3233⟩,⟨⟨Z729,Z5141,Z729,Z729⟩,⟨(R u27 Z1560 27),Z6733,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,Z7648,Z2649,Z2649⟩,Z3384⟩,⟨⟨(R u82 Z924 82),(R Z5747 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6910 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,(R (R Z7821 u44 44) u108 108),Z2806,Z2806⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),(R Z5865 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6979,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2886,Z7847,Z2886,Z2886⟩⟩,⟨⟨Z300,(R (R Z4797 u8 8) u72 72),Z300,Z300⟩,⟨Z1193,Z6146,Z1193,Z1193⟩,⟨Z2362,Z7131,Z2362,Z2362⟩,(R Z3076 u44 44)⟩,⟨⟨Z608,(R (R Z4892 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1398 27),(R Z6614 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2523 121),Z7289,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3274⟩,⟨⟨Z775,(R Z5309 u56 56),Z775,Z775⟩,⟨(R u30 Z1622 30),Z6826,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2696,Z7680,Z2696,Z2696⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3891,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1027 82),(R Z5998 u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2140 u44 44),(R Z7015 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2920 57)⟩,⟨⟨Z463,(R (R Z4819 u8 8) u72 72),Z463,Z463⟩,⟨Z1228,(R (R Z6206 u44 44) u108 108),Z1228,Z1228⟩,⟨Z2386,Z7158,Z2386,Z2386⟩,(R u121 Z3137 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z5008 u56 56),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z6642 u44 44) u108 108),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u82 Z2571 82),(R Z7462 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3307⟩,⟨⟨Z809,(R Z5466 u36 36),Z809,Z809⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6868 u44 44) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2748 u85 85),Z7757,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4751 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z6034,Z1095,Z1095⟩,⟨(R u99 Z2214 99),Z7031,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z2944 121)⟩,⟨⟨Z504,(R (R Z4842 u8 8) u72 72),Z504,Z504⟩,⟨Z1254,Z6330,Z1254,Z1254⟩,⟨Z2420,Z7199,Z2420,Z2420⟩,Z3195⟩,⟨⟨(R u77 Z698 77),Z5097,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u30 Z1513 30),Z6713,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2615 u35 35),Z7479,(R Z2615 u35 35),(R Z2615 u35 35)⟩,Z3351⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5606,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6891,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2794,(R Z7806 u104 104),Z2794,Z2794⟩,Z3739⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4772 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z6086,Z1148,Z1148⟩,⟨Z2329,(R (R Z7075 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6486,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2450,(R Z7268 u104 104),Z2450,Z2450⟩,Z3246⟩,⟨⟨(R Z747 u13 13),(R Z5155 u36 36),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u27 Z1571 27),Z6743,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7661 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3413⟩,⟨⟨(R u82 Z929 82),(R (R Z5770 u36 36) u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z6914,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨(R Z2830 u56 56),(R (R Z7825 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z934 82),(R Z5839 u56 56),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1940 101),(R (R Z6939 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2837,(R (R Z7830 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4784 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),Z6100,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2341,Z7081,Z2341,Z2341⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z567,(R (R Z4874 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1384 91),Z6554,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2465,(R (R Z7274 u44 44) u108 108),Z2465,Z2465⟩,Z3258⟩,⟨⟨Z755,(R Z5174 u56 56),Z755,Z755⟩,⟨(R u91 Z1586 91),Z6758,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2679,(R (R Z7667 u44 44) u108 108),Z2679,Z2679⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z995,(R Z5923 u104 104),Z995,Z995⟩,⟨(R u121 Z2096 121),Z6996,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2894⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z6155,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2369,(R Z7146 u104 104),Z2369,Z2369⟩,Z3100⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1421 91),(R Z6627 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7428,Z2541,Z2541⟩,(R Z3288 u56 56)⟩,⟨⟨Z790,(R Z5404 u56 56),Z790,Z790⟩,⟨Z1649,Z6847,Z1649,Z1649⟩,⟨(R u37 Z2703 37),(R Z7744 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4635 u56 56),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1032,Z6005,Z1032,Z1032⟩,⟨Z2161,(R (R Z7020 u44 44) u108 108),Z2161,Z2161⟩,(R u121 Z2932 121)⟩,⟨⟨Z482,(R (R Z4824 u8 8) u72 72),Z482,Z482⟩,⟨Z1236,Z6222,Z1236,Z1236⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,(R u121 Z3149 121)⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨(R u30 Z1502 30),(R (R Z6647 u44 44) u108 108),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2579,(R (R Z7468 u44 44) u108 108),Z2579,Z2579⟩,Z3312⟩,⟨⟨Z819,Z5492,Z819,Z819⟩,⟨Z1750,Z6873,Z1750,Z1750⟩,⟨(R (R Z2777 u38 38) u56 56),Z7765,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨Z141,(R (R Z4756 u8 8) u72 72),Z141,Z141⟩,⟨(R u30 (R u21 Z1104 21) 30),Z6062,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z2290 37),Z7036,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z510,(R (R Z4848 u8 8) u72 72),Z510,Z510⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6462 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2432 u103 103),Z7233,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u77 Z706 77),Z5116,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u30 Z1518 30),(R (R Z6724 u44 44) u108 108),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u99 Z2626 99),Z7485,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3372⟩,⟨⟨(R u82 Z914 82),Z5661,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u99 Z1848 99),Z6897,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2799,(R Z7812 u104 104),Z2799,Z2799⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R Z5849 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),Z6943,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,Z7834,Z2847,Z2847⟩⟩,⟨⟨Z290,(R (R Z4788 u8 8) u72 72),Z290,Z290⟩,⟨Z1168,Z6124,Z1168,Z1168⟩,⟨(R Z2350 u38 38),Z7112,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z588 u44 44),(R (R Z4884 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1389 91),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7279,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3263⟩,⟨⟨(R u77 Z761 77),(R Z5179 u56 56),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u91 Z1596 91),(R Z6785 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2686,(R (R Z7671 u44 44) u108 108),Z2686,Z2686⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1016 82),Z5960,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2109 121),Z7000,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2903⟩,⟨⟨Z406,(R (R (R Z4809 u8 8) u56 56) u72 72),Z406,Z406⟩,⟨Z1202,Z6168,Z1202,Z1202⟩,⟨Z2376,(R Z7151 u104 104),Z2376,Z2376⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z648 77),(R (R Z4903 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1425 91),(R (R Z6631 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2562,Z7432,Z2562,Z2562⟩,Z3297⟩,⟨⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1653 u94 94),(R Z6861 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2714 37),(R (R Z7748 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4736 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1040,Z6014,Z1040,Z1040⟩,⟨(R Z2165 u108 108),Z7024,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z488,(R (R Z4831 u8 8) u72 72),Z488,Z488⟩,⟨Z1245,Z6303,Z1245,Z1245⟩,⟨Z2406,Z7169,Z2406,Z2406⟩,Z3172⟩,⟨⟨(R u30 Z685 30),(R Z5084 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1506 30),Z6666,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u82 Z2583 82),(R (R Z7472 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3316⟩,⟨⟨Z826,(R Z5555 u56 56),Z826,Z826⟩,⟨(R Z1761 u97 97),Z6878,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2781,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2781,Z2781⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4760 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,(R (R Z6075 u44 44) u108 108),Z1111,Z1111⟩,⟨(R u101 Z2310 101),Z7047,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R (R Z6467 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2437,(R (R Z7250 u44 44) u108 108),Z2437,Z2437⟩,Z3211⟩,⟨⟨Z715,Z5135,Z715,Z715⟩,⟨(R u30 Z1526 30),Z6729,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u99 Z2639 99),(R (R Z7645 u44 44) u108 108),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3378⟩,⟨⟨(R u82 Z921 82),Z5735,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1879 37),Z6905,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,(R (R Z7818 u44 44) u108 108),Z2803,Z2803⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z970 91),(R Z5853 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1974 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u103 103),Z7839,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4794 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1182,(R (R Z6142 u44 44) u108 108),Z1182,Z1182⟩,⟨(R Z2355 u38 38),Z7116,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3073 u44 44)⟩,⟨⟨Z602,(R (R Z4888 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1393 91),(R Z6606 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2490 57),Z7284,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3268⟩,⟨⟨(R u77 Z766 77),Z5190,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1618 30),Z6791,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2692,Z7676,Z2692,Z2692⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z5982,Z1022,Z1022⟩,⟨Z2126,(R Z7012 u104 104),Z2126,Z2126⟩,(R Z2910 u104 104)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R (R Z4814 u8 8) u72 72),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6202 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2380,(R (R Z7155 u44 44) u108 108),Z2380,Z2380⟩,(R u57 Z3118 57)⟩,⟨⟨(R u77 Z656 77),(R Z4956 u36 36),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1429 91),(R (R Z6638 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2567 u18 18),Z7448,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3304⟩,⟨⟨Z804,Z5452,Z804,Z804⟩,⟨(R Z1658 u94 94),(R (R Z6865 u44 44) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2734 101),(R (R Z7752 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4742 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6022,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2170,Z7028,Z2170,Z2170⟩,(R u121 Z2941 121)⟩,⟨⟨Z498,(R (R Z4838 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1251 u72 72),Z6325,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2414,(R (R Z7195 u44 44) u108 108),Z2414,Z2414⟩,Z3186⟩,⟨⟨Z689,Z5091,Z689,Z689⟩,⟨(R u30 Z1510 30),Z6697,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u82 Z2587 82),Z7476,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3326⟩,⟨⟨Z830,Z5596,Z830,Z830⟩,⟨(R u99 Z1801 99),Z6884,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2791,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2791,Z2791⟩,Z3696⟩⟩,⟨⟨⟨Z187,(R (R Z4765 u8 8) u72 72),Z187,Z187⟩,⟨Z1137,Z6082,Z1137,Z1137⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7051,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1356 u94 94),Z6472,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2444,Z7256,Z2444,Z2444⟩,Z3234⟩,⟨⟨Z732,Z5145,Z732,Z732⟩,⟨(R u27 Z1565 27),(R Z6740 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,Z7649,Z2651,Z2651⟩,Z3385⟩,⟨⟨(R u82 Z925 82),(R Z5748 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1891 101),Z6911,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2821,(R (R Z7822 u44 44) u108 108),Z2821,Z2821⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R Z5869 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6980,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2887,Z7848,Z2887,Z2887⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4799 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1194,Z6150,Z1194,Z1194⟩,⟨Z2365,Z7132,Z2365,Z2365⟩,Z3089⟩,⟨⟨Z612,(R (R Z4893 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),(R Z6618 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2525 121),Z7290,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3276⟩,⟨⟨Z777,Z5320,Z777,Z777⟩,⟨Z1626,(R (R Z6841 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2697,Z7685,Z2697,Z2697⟩,Z3545⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z3975 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1028 82),(R Z6000 u104 104),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2148,(R (R Z7016 u44 44) u108 108),Z2148,Z2148⟩,(R u57 Z2921 57)⟩,⟨⟨Z472,(R (R Z4820 u8 8) u72 72),Z472,Z472⟩,⟨Z1229,(R (R Z6207 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2388,Z7159,Z2388,Z2388⟩,(R u121 Z3138 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5011,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u30 (R u21 Z1456 21) 30),(R (R Z6643 u44 44) u108 108),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2573,(R Z7463 u104 104),Z2573,Z2573⟩,Z3308⟩,⟨⟨Z810,Z5479,Z810,Z810⟩,⟨(R (R Z1734 u36 36) u38 38),Z6869,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,Z7758,Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4752 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z6044,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R Z2219 u108 108),Z7032,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z506,(R (R Z4843 u8 8) u72 72),Z506,Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6341,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2421,Z7200,Z2421,Z2421⟩,Z3196⟩,⟨⟨(R u77 Z699 77),(R Z5098 u56 56),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u30 Z1514 30),Z6714,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2616,Z7480,Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5610 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z6893 u104 104),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2795,(R Z7807 u104 104),Z2795,Z2795⟩,Z3742⟩⟩,⟨⟨⟨Z191,(R (R Z4776 u8 8) u72 72),Z191,Z191⟩,⟨(R u21 Z1151 21),Z6090,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2330,Z7076,Z2330,Z2330⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z6538 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2451,(R Z7270 u104 104),Z2451,Z2451⟩,Z3247⟩,⟨⟨(R u77 Z751 77),Z5159,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1572 27),Z6745,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7662 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3415⟩,⟨⟨(R u82 Z930 82),(R Z5772 u36 36),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1936 101),Z6915,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2831 u56 56),(R (R Z7826 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z935 82),(R Z5843 u56 56),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1941 101),Z6940,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2839,(R (R Z7831 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4785 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),Z6102,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2342,Z7108,Z2342,Z2342⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z570,(R (R Z4876 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1385 91),Z6558,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2471,(R (R Z7275 u44 44) u108 108),Z2471,Z2471⟩,Z3259⟩,⟨⟨Z758,Z5175,Z758,Z758⟩,⟨(R u91 Z1590 91),Z6759,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R (R Z7668 u44 44) u108 108),Z2680,Z2680⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z5930,Z1006,Z1006⟩,⟨(R u121 Z2100 121),Z6997,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2896⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4804 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1199,Z6156,Z1199,Z1199⟩,⟨Z2371,(R Z7148 u104 104),Z2371,Z2371⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4900 u8 8) u56 56) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1422 91),(R Z6628 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2547,Z7429,Z2547,Z2547⟩,Z3291⟩,⟨⟨Z793,(R Z5408 u56 56),Z793,Z793⟩,⟨Z1650,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1650,Z1650⟩,⟨(R u37 Z2708 37),(R Z7745 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3551⟩⟩,⟨⟨⟨Z88,(R Z4659 u56 56),Z88,Z88⟩,⟨Z1033,Z6006,Z1033,Z1033⟩,⟨Z2162,(R (R Z7021 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z2933 121)⟩,⟨⟨Z483,(R (R Z4826 u8 8) u72 72),Z483,Z483⟩,⟨Z1238,Z6224,Z1238,Z1238⟩,⟨Z2402,Z7165,Z2402,Z2402⟩,(R u121 Z3150 121)⟩,⟨⟨Z682,Z5072,Z682,Z682⟩,⟨(R u30 Z1503 30),(R (R Z6648 u44 44) u108 108),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u82 Z2580 82),(R (R Z7469 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3313⟩,⟨⟨Z822,(R Z5503 u56 56),Z822,Z822⟩,⟨Z1752,Z6875,Z1752,Z1752⟩,⟨(R Z2778 u38 38),Z7766,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4757 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1105 21),(R Z6070 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2299 u13 13),Z7038,(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R u57 Z2951 57)⟩,⟨⟨Z511,(R (R (R Z4849 u8 8) u36 36) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6463 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2433 u103 103),Z7234,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3208 u94 94)⟩,⟨⟨Z708,(R Z5123 u56 56),Z708,Z708⟩,⟨(R u30 Z1520 30),Z6725,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2627,Z7486,Z2627,Z2627⟩,Z3373⟩,⟨⟨(R u82 Z916 82),Z5691,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u99 Z1854 99),Z6898,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2800,(R Z7814 u104 104),Z2800,Z2800⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z5850,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),Z6945,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,Z7835,Z2850,Z2850⟩⟩,⟨⟨Z293,(R (R (R Z4789 u8 8) u36 36) u72 72),Z293,Z293⟩,⟨Z1173,Z6130,Z1173,Z1173⟩,⟨(R Z2351 u38 38),Z7113,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z592,(R (R (R Z4885 u8 8) u56 56) u72 72),Z592,Z592⟩,⟨(R u91 Z1390 91),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2485 u104 104),Z7280,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3264⟩,⟨⟨(R u77 Z763 77),(R Z5187 u56 56),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u91 Z1597 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2687,(R (R Z7672 u44 44) u108 108),Z2687,Z2687⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1018 82),Z5961,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z2112 u97 97),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u65 Z434 65),(R (R Z4810 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z6185,Z1203,Z1203⟩,⟨Z2377,(R (R Z7152 u44 44) u108 108),Z2377,Z2377⟩,(R u57 Z3111 57)⟩,⟨⟨(R u77 Z650 77),Z4910,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u91 Z1426 91),(R (R Z6633 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2563 u18 18),(R Z7445 u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3299⟩,⟨⟨(R Z801 u8 8),Z5436,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1654 u94 94),(R Z6862 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7749 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4737 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z6016,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2166 u108 108),Z7025,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z491,(R (R Z4833 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1248 u72 72),Z6310,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2407,Z7170,Z2407,Z2407⟩,(R u30 Z3173 30)⟩,⟨⟨Z686,Z5086,Z686,Z686⟩,⟨(R u30 Z1507 30),Z6674,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2584,(R (R Z7473 u44 44) u108 108),Z2584,Z2584⟩,Z3317⟩,⟨⟨(R Z827 u72 72),(R Z5583 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1762 u97 97),Z6880,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2784,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2784,Z2784⟩,Z3691⟩⟩,⟨⟨⟨Z176,(R (R Z4761 u8 8) u72 72),Z176,Z176⟩,⟨(R u30 Z1115 30),(R (R Z6076 u44 44) u108 108),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z7048,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4856 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1319 30),(R (R Z6468 u44 44) u108 108),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2438,Z7251,Z2438,Z2438⟩,Z3213⟩,⟨⟨(R Z723 u94 94),Z5136,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1553,Z6730,Z1553,Z1553⟩,⟨Z2642,Z7646,Z2642,Z2642⟩,Z3380⟩,⟨⟨(R u82 Z922 82),Z5736,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1880 37),Z6907,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,(R (R Z7819 u44 44) u108 108),Z2804,Z2804⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z5857 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6977,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2857 u103 103),Z7843,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4795 u8 8) u56 56) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1183,(R (R Z6143 u44 44) u108 108),Z1183,Z1183⟩,⟨Z2356,(R Z7129 u104 104),Z2356,Z2356⟩,Z3074⟩,⟨⟨Z603,(R (R Z4889 u8 8) u72 72),Z603,Z603⟩,⟨Z1394,(R Z6607 u104 104),Z1394,Z1394⟩,⟨(R u121 Z2516 121),Z7285,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩,⟨⟨Z768,Z5191,Z768,Z768⟩,⟨(R u30 Z1620 30),(R (R Z6822 u44 44) u108 108),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2693,Z7678,Z2693,Z2693⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3881,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,Z5990,Z1025,Z1025⟩,⟨Z2135,(R Z7013 u104 104),Z2135,Z2135⟩,(R Z2911 u104 104)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R (R Z4815 u8 8) u72 72),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6203 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2381,(R (R Z7156 u44 44) u108 108),Z2381,Z2381⟩,(R u121 Z3132 121)⟩,⟨⟨(R u77 Z657 77),Z4957,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1430 91),(R (R Z6640 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2568,Z7451,Z2568,Z2568⟩,Z3305⟩,⟨⟨Z806,Z5457,Z806,Z806⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6866 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7753 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4744 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6023,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u99 Z2207 99),Z7029,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2942 121)⟩,⟨⟨Z499,(R (R (R Z4839 u8 8) u36 36) u72 72),Z499,Z499⟩,⟨(R Z1252 u72 72),Z6327,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2415,Z7196,Z2415,Z2415⟩,Z3187⟩,⟨⟨(R u30 Z690 30),(R Z5092 u36 36),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1511 30),Z6699,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2588,Z7477,Z2588,Z2588⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5601,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u99 Z1811 99),Z6886,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2792,(R Z7803 u104 104),Z2792,Z2792⟩,Z3707⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4766 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1140 82),Z6084,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7070,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6478,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2445,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2445,Z2445⟩,Z3239⟩,⟨⟨Z733,Z5146,Z733,Z733⟩,⟨(R u27 Z1566 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2656,Z7650,Z2656,Z2656⟩,Z3388⟩,⟨⟨(R u82 Z926 82),(R Z5749 u56 56),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1892 101),Z6912,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),(R (R Z7823 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R Z5870 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6993 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2889,Z7849,Z2889,Z2889⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4800 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z6152,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2366,Z7135,Z2366,Z2366⟩,Z3093⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1402 27),(R Z6622 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),Z7424,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩,⟨⟨Z778,(R Z5323 u56 56),Z778,Z778⟩,⟨Z1640,Z6843,Z1640,Z1640⟩,⟨Z2698,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2698,Z2698⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4023 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1029 82),(R (R Z6001 u44 44) u108 108),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2150,(R (R Z7017 u44 44) u108 108),Z2150,Z2150⟩,(R u57 Z2929 57)⟩,⟨⟨Z475,(R (R Z4821 u8 8) u72 72),Z475,Z475⟩,⟨Z1231,Z6214,Z1231,Z1231⟩,⟨Z2389,Z7161,Z2389,Z2389⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z5017 u36 36) u56 56),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u77 Z1489 77),(R (R Z6644 u44 44) u108 108),(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u82 Z2574 82),(R Z7464 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3309⟩,⟨⟨Z813,Z5488,Z813,Z813⟩,⟨(R (R Z1735 u36 36) u38 38),Z6870,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2762,Z7760,Z2762,Z2762⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4753 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u21 Z1098 21),Z6054,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2276,Z7033,Z2276,Z2276⟩,Z2946⟩,⟨⟨Z507,(R (R (R Z4845 u8 8) u56 56) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6343,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2427,Z7228,Z2427,Z2427⟩,Z3198⟩,⟨⟨(R u77 Z701 77),Z5099,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u30 Z1515 30),Z6716,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2618 u35 35),Z7481,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3353⟩,⟨⟨(R u82 Z910 82),Z5636,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6894 u44 44) u108 108),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2796,(R Z7808 u104 104),Z2796,Z2796⟩,Z3743⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4777 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1152 21),Z6092,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2332,Z7077,Z2332,Z2332⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,(R (R (R Z4867 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u91 Z1381 91),(R (R Z6542 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2455,(R Z7271 u104 104),Z2455,Z2455⟩,Z3251⟩,⟨⟨(R u77 Z752 77),Z5163,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1580 91),Z6746,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2674,(R Z7663 u104 104),Z2674,Z2674⟩,Z3417⟩,⟨⟨(R u82 Z931 82),(R (R Z5775 u36 36) u56 56),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1937 101),Z6916,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2833,(R (R Z7827 u44 44) u108 108),Z2833,Z2833⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,(R Z5847 u56 56),Z936,Z936⟩,⟨(R Z1957 u104 104),Z6941,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2841,(R (R Z7832 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4786 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z6110,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2345,(R Z7110 u104 104),Z2345,Z2345⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z576,(R (R Z4882 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1387 91),Z6562,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2477,(R (R Z7276 u44 44) u108 108),Z2477,Z2477⟩,Z3260⟩,⟨⟨Z759,Z5177,Z759,Z759⟩,⟨(R u91 Z1591 91),Z6761,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2684,(R (R Z7669 u44 44) u108 108),Z2684,Z2684⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z5954,Z1008,Z1008⟩,⟨(R u121 Z2102 121),Z6998,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2898⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4806 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z6158,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2374,(R Z7149 u104 104),Z2374,Z2374⟩,(R Z3102 u108 108)⟩,⟨⟨(R u77 Z645 77),(R (R Z4901 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1423 91),(R (R Z6629 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2553,Z7430,Z2553,Z2553⟩,Z3293⟩,⟨⟨Z796,(R Z5412 u56 56),Z796,Z796⟩,⟨Z1651,(R Z6857 u104 104),Z1651,Z1651⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7746 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4733 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z6009,Z1034,Z1034⟩,⟨Z2163,Z7022,Z2163,Z2163⟩,(R u121 Z2934 121)⟩,⟨⟨Z484,(R (R Z4827 u8 8) u72 72),Z484,Z484⟩,⟨Z1240,Z6226,Z1240,Z1240⟩,⟨Z2403,Z7167,Z2403,Z2403⟩,Z3155⟩,⟨⟨(R u30 Z683 30),Z5076,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1504 30),(R (R Z6650 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2581,(R (R Z7470 u44 44) u108 108),Z2581,Z2581⟩,Z3314⟩,⟨⟨(R Z824 u72 72),(R Z5505 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1759 u97 97),Z6876,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7768,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u30 Z1109 30),(R (R Z6073 u44 44) u108 108),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z2304 101),Z7041,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4852 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6465 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2434 u103 103),Z7235,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3209 u94 94)⟩,⟨⟨Z710,Z5125,Z710,Z710⟩,⟨(R u30 Z1521 30),Z6726,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u99 Z2630 99),Z7488,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3375⟩,⟨⟨(R u82 Z918 82),Z5700,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1860,Z6899,Z1860,Z1860⟩,⟨Z2801,(R Z7816 u104 104),Z2801,Z2801⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5851,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),Z6972,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2853 u103 103),Z7836,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4792 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1180,(R Z6138 u104 104),Z1180,Z1180⟩,⟨(R Z2353 u38 38),Z7114,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z593,(R (R Z4886 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1391 91),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7282,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3265⟩,⟨⟨(R u77 Z764 77),(R Z5188 u56 56),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1598 91),Z6788,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2688,Z7673,Z2688,Z2688⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1019 82),Z5962,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2117,(R Z7010 u104 104),Z2117,Z2117⟩,(R Z2908 u104 104)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z4811 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1206,Z6187,Z1206,Z1206⟩,⟨Z2378,(R (R Z7153 u44 44) u108 108),Z2378,Z2378⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 Z651 77),(R Z4917 u56 56),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u91 Z1427 91),(R (R Z6634 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2564 u18 18),(R (R Z7446 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3300⟩,⟨⟨(R Z802 u8 8),Z5441,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1655 u94 94),(R (R Z6863 u44 44) u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 Z2729 101),(R (R Z7750 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4740 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6018,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2167 u108 108),Z7026,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z495,(R (R (R Z4834 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨Z1249,(R (R Z6321 u44 44) u108 108),Z1249,Z1249⟩,⟨Z2411,Z7172,Z2411,Z2411⟩,(R u30 Z3174 30)⟩,⟨⟨(R u30 Z687 30),Z5089,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1508 30),Z6676,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u82 Z2585 82),Z7474,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3321⟩,⟨⟨(R Z828 u72 72),Z5587,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1763 u97 97),Z6881,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2788,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2788,Z2788⟩,Z3692⟩⟩,⟨⟨⟨Z182,(R (R Z4762 u8 8) u72 72),Z182,Z182⟩,⟨(R u82 Z1133 82),Z6078,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z2313 101),Z7049,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4857 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 Z1347 82),Z6469,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2439,Z7252,Z2439,Z2439⟩,Z3219⟩,⟨⟨Z724,(R Z5138 u36 36),Z724,Z724⟩,⟨(R u27 Z1554 27),Z6731,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,Z7647,Z2647,Z2647⟩,Z3382⟩,⟨⟨(R u82 Z923 82),Z5737,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u37 Z1885 37),(R Z6909 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,(R (R Z7820 u44 44) u108 108),Z2805,Z2805⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),(R Z5863 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6978,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2858 u103 103),Z7846,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4796 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1184,(R (R Z6144 u44 44) u108 108),Z1184,Z1184⟩,⟨Z2358,(R (R Z7130 u44 44) u108 108),Z2358,Z2358⟩,(R Z3075 u44 44)⟩,⟨⟨Z605,(R (R (R Z4890 u8 8) u56 56) u72 72),Z605,Z605⟩,⟨(R u27 Z1396 27),(R Z6610 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),Z7286,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3271⟩,⟨⟨Z770,(R Z5303 u56 56),Z770,Z770⟩,⟨(R u30 Z1621 30),Z6825,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2695,Z7679,Z2695,Z2695⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1026 82),(R Z5997 u104 104),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2137,(R Z7014 u104 104),Z2137,Z2137⟩,(R u57 Z2916 57)⟩,⟨⟨Z459,(R (R (R Z4816 u8 8) u36 36) u72 72),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6205 u44 44) u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2382,(R (R Z7157 u44 44) u108 108),Z2382,Z2382⟩,(R u121 Z3136 121)⟩,⟨⟨(R u77 Z660 77),Z4960,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1447,(R (R Z6641 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2570,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2570,Z2570⟩,Z3306⟩,⟨⟨Z807,Z5462,Z807,Z807⟩,⟨Z1712,(R (R Z6867 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u101 Z2740 101),Z7754,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6030,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u99 Z2211 99),Z7030,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2943 121)⟩,⟨⟨Z501,(R (R Z4840 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1253 u72 72),Z6328,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2418,Z7198,Z2418,Z2418⟩,Z3192⟩,⟨⟨(R u30 Z691 30),Z5093,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1512 30),Z6712,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2594,Z7478,Z2594,Z2594⟩,Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5604 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6889,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2793,(R Z7804 u104 104),Z2793,Z2793⟩,Z3708⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4767 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),Z6085,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z7072,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6483,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2449,(R Z7266 u104 104),Z2449,Z2449⟩,Z3245⟩,⟨⟨Z742,Z5147,Z742,Z742⟩,⟨(R u27 Z1570 27),Z6742,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2662,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2662,Z2662⟩,Z3390⟩,⟨⟨(R u82 Z927 82),(R Z5759 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1901 101),Z6913,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2829 u56 56),(R (R Z7824 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R Z5871 u56 56),Z985,Z985⟩,⟨(R u57 Z2070 57),(R (R Z6994 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2890,Z7851,Z2890,Z2890⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4801 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z6153,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,Z7136,Z2367,Z2367⟩,Z3096⟩,⟨⟨(R Z614 u108 108),(R (R Z4895 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),(R Z6624 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2532 121),(R Z7426 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3280⟩,⟨⟨Z781,Z5361,Z781,Z781⟩,⟨Z1641,Z6845,Z1641,Z1641⟩,⟨Z2699,(R Z7742 u104 104),Z2699,Z2699⟩,Z3547⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1030 82),(R (R Z6002 u44 44) u108 108),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2152,(R (R Z7018 u44 44) u108 108),Z2152,Z2152⟩,(R u121 Z2930 121)⟩,⟨⟨Z480,(R (R (R Z4822 u8 8) u56 56) u72 72),Z480,Z480⟩,⟨Z1232,Z6217,Z1232,Z1232⟩,⟨Z2392,Z7162,Z2392,Z2392⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5041,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6645 u44 44) u108 108),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u82 Z2577 82),(R Z7466 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3310⟩,⟨⟨Z815,(R Z5490 u56 56),Z815,Z815⟩,⟨(R Z1737 u38 38),Z6871,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7761,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4754 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u21 Z1099 21),Z6055,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2278 37),Z7034,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z508,(R (R Z4846 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6454,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2429 u103 103),(R (R Z7231 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3201⟩,⟨⟨(R u77 Z702 77),Z5109,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u30 Z1516 30),Z6721,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2621,Z7482,Z2621,Z2621⟩,Z3355⟩,⟨⟨(R u82 Z911 82),Z5656,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6895,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2797,(R Z7810 u104 104),Z2797,Z2797⟩,Z3746⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4782 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1156,Z6094,Z1156,Z1156⟩,⟨Z2335,Z7078,Z2335,Z2335⟩,Z2998⟩,⟨⟨Z565,(R (R Z4869 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1382 91),Z6546,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2458 u44 44),(R (R Z7272 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3252⟩,⟨⟨(R u77 Z753 77),Z5165,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1584 91),Z6749,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2676,(R Z7664 u104 104),Z2676,Z2676⟩,Z3420⟩,⟨⟨(R u82 Z932 82),(R (R Z5779 u36 36) u56 56),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1938 101),Z6934,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2834,(R (R Z7828 u44 44) u108 108),Z2834,Z2834⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34907 ok34907)
