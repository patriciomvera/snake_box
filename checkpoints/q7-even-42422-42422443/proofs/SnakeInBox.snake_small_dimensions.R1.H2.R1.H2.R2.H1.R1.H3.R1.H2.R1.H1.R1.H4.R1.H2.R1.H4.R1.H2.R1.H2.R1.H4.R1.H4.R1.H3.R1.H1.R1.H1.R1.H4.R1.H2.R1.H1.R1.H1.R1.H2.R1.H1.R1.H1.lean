import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 1466428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 792711605111881742) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 9150341751067296202780) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304900) (lf 140754065293382) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 14898937916) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038684137005078) (lf 878304192388087836) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 1135039058768003112) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 8191147077034557440008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634616894) (lf 87965494116384) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357582479) (lf 954870335466537012) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 1080990367828721736) (lf 4362592315) (lf 4362592315)) (node (lf 7315693637) (lf 720652910891106316) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 130849266253892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 131951865495580) (lf 31339370061833) (lf 31339370061833)) (node (lf 647179) (lf 990890334647713818) (lf 647179) (lf 647179)) (node (lf 9372022478413690945710) (lf 990869989521670158) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414440) (lf 1144046257217454108) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868629) (lf 1112511168515915868) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 17180917830) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 878307491057238046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 8412724198492798189612) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 1062924286098456584) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841377) (lf 1062937480238071840) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53328528793629) (lf 131954483085370) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325179) (lf 1117024664285020260) (lf 17114325179) (lf 17114325179)) (node (lf 135255434215590) (lf 999876089398984716) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424537) (lf 122052099571782) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 864790094165835828) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 1112519961656279088) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 96767358402586) (lf 2007267) (lf 2007267))) (node (node (lf 88520417992841) (lf 109964250185800) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833297) (lf 8412490009113151242280) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950489) (lf 639585918575034376) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 8117288053041151606810) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521691) (lf 963877533915988008) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 9298276001523035996206) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 9445795890026731372552) (lf 1843297) (lf 1843297)) (node (lf 141304358969585) (lf 1062946276330995760) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 106113677910161) (lf 1008916280780783688) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241712) (lf 806229005090111500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 8707854071681992327180) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1071977664975962192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 136355549151352) (lf 1433647) (lf 1433647)) (node (lf 130856783569038) (lf 120952453627955) (lf 130856783569038) (lf 130856783569038)) (node (lf 8121131109) (lf 129753110380576) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563219) (lf 878304192119652376) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 7822320299542938452008) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 130851011411976) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 1071941381092048922) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120957017759898) (lf 1116999921515298860) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860085) (lf 1080987068756918336) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 9395814412) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506747171700960) (lf 9445804919216218685488) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8265006124671490523280) (lf 1144030866671910996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1153027619828400288) (lf 12013649934) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1639370194860933164) (lf 129751902421006) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522869)))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 1466448) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538449985582) (lf 78069889466382) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1206980094170578948) (lf 3408249) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 1080966175619760156) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 135804450734160) (lf 134155184283858) (lf 134155184283858)) (node (lf 1040503) (lf 573508) (lf 1040503) (lf 1040503))) (node (node (lf 88520954929289) (lf 963877533110681628) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 1080962878158569516) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 74771488800776) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985919) (lf 87966299488288) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 122608365609119) (lf 1035935128759353396) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 1135039060915486792) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156770) (lf 8707583855704349605900) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244301) (lf 129749620490308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 837756401773658142) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695949) (lf 98417028661280) (lf 1695949) (lf 1695949)) (node (lf 141303419347121) (lf 1152999578522927118) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030849709) (lf 6641602572536254922782) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255833) (lf 1071986465699643500) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 15972810832) (lf 8523849851) (lf 8523849851))) (node (node (lf 102814874558611) (lf 1008913529518686238) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825541145) (lf 9150611975841031946284) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 999873890375827464) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023611969) (lf 8707854082677108604960) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 35736342732825) (lf 900827140743299136) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588751483038) (lf 12013600776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040457) (lf 76971183226892) (lf 6913040457) (lf 6913040457)) (node (lf 3195163) (lf 999920069864292422) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764917767) (lf 3293533) (lf 4764917767) (lf 4764917767)) (node (lf 33538393350157) (lf 131954281414720) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 120958292295740) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 10335420442) (lf 2023651) (lf 2023651))) (node (node (lf 97316510998665) (lf 125357412974692) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607889) (lf 7379508369780556333096) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227672) (lf 8781289765007005958152) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727731888189) (lf 792718202181648410) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 33537319477261) (lf 131954482937896) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 8412580087702768582708) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329681) (lf 639588117464072204) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358904001) (lf 999895880608301104) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 123705863938201) (lf 1117002671837872200) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228420168508112928) (lf 135799081762828) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906726115) (lf 9445732841830971326476) (lf 15906726115) (lf 15906726115)) (node (lf 3408175) (lf 1153043558988234832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142112670088899641358) (lf 1080950782188306456) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184723389923400) (lf 129754385449028) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389566549) (lf 11811717168) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136882) (lf 1080973873006575656) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 693629113969360904) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 1062934181703106586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 9150611986836148224064) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 129751768203276) (lf 17248821469) (lf 17248821469)) (node (lf 9482770504547611443392) (lf 130849266237500) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 3557138473) (lf 131955758227542) (lf 3557138473) (lf 3557138473)) (node (lf 1728707) (lf 98415820636174) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 693632412504244238) (lf 139104396091627) (lf 139104396091627)) (lf 3506487)))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 138554572824700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 14764925020) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735759) (lf 78070023749646) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 9298023790048298139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672278) (lf 129750358917200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 15838576708) (lf 2089207) (lf 2089207))) (node (node (lf 10805780617) (lf 131954482839580) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 1080969475228434476) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 990866690986770440) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140203773386943) (lf 87966299504672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7010483411371519295630) (lf 1144021519816441908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 9150621006130030886998) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156770) (lf 792710505600253964) (lf 134156258156770) (lf 134156258156770)) (node (lf 3162383) (lf 1062970465587003460) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (node (lf 828759099802173576) (lf 810740301567524904) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695939) (lf 1112511164489383968) (lf 1695939) (lf 1695939)) (node (lf 140753663541424) (lf 1071934784022380558) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 783713206245908614) (lf 107212585435160) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783057) (lf 1080962877219045406) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101239497) (lf 630578719320277000) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 130856648556636) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402579759250) (lf 1116999920575774750) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 9372062976718496792620) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 8191345235418162102280) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 9445804910420125663264) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625612834976808796184) (lf 1026927930309902400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222010417) (lf 98415418048520) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912811049) (lf 1071933684510670860) (lf 6912811049) (lf 6912811049)) (node (lf 3359007) (lf 1062971565098647622) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 1035937875122503752) (lf 7315365933) (lf 7315365933)) (node (lf 7449731143) (lf 130853897093180) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 130852219371546) (lf 2056403) (lf 2056403))) (node (node (lf 792713258540826760) (lf 16107724944) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8855301943827497320592) (lf 1080966176425066536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376104027) (lf 96766150443016) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 8781442897289941483546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020239958042) (lf 878300894926897196) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16845856923) (lf 1080989266974900276) (lf 16845856923) (lf 16845856923)) (node (lf 53332555735073) (lf 8190993956846249820172) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751809) (lf 1062946276331094064) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 106113677861009) (lf 1144024269602144328) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 98415686582284) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846282987) (lf 87970459942926) (lf 16846282987) (lf 16846282987)) (node (lf 3211569) (lf 8707863122861712195676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 8265006119719660945432) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 120958292295750) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 122057602613296) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546503) (lf 131954482806808) (lf 10671546503) (lf 10671546503)) (node (lf 16376045746) (lf 1080987067146305576) (lf 16376045746) (lf 16376045746)) (node (lf 1810525) (lf 8707556831907562078216) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 1071941381092147226) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 34636831121423) (lf 1035935128356700206) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 9372062987713613070400) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 6493947545257412608012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 129749620408380) (lf 3318163) (lf 3318163))) (node (node (lf 6778429445) (lf 1026943873429831776) (lf 6778429445) (lf 6778429445)) (node (lf 11953940559313576148996) (lf 98415820800014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057627309) (lf 720654010268516366) (lf 132507057627309) (lf 132507057627309)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 1144052856904466556) (lf 3288670217) (lf 3288670217)) (node (lf 1646728) (lf 15972884590) (lf 1646728) (lf 1646728)) (node (lf 9372026984762366017710) (lf 1062927584633323534) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918820095555379332) (lf 3391869) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681343016) (lf 1080989265364287516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038103) (lf 140746078945331) (lf 14967038103) (lf 14967038103)) (node (lf 8658034805) (lf 14764703814) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8412616112101741101100) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1152996279988027400) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 1071944679626948640) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 963877535123947578) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 1144046261780856928) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 1062926485121630220) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 1071986461069115460) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (node (lf 128654538801314) (lf 1026913083681701928) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 98418102419504) (lf 1925315) (lf 1925315)) (node (lf 1007699) (lf 8781650056275731136526) (lf 1007699) (lf 1007699))) (node (node (lf 927837191354310790) (lf 107214061830190) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318390276241) (lf 1080987066475216926) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295834777) (lf 5682236760618164142088) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 130857722298476) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983952621714) (lf 878300894658461736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 9371846805035894243374) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 8707863076682223829000) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002361) (lf 96761721421872) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123705863954589) (lf 1135014321366990912) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 74774777298952) (lf 70922862567457) (lf 70922862567457)) (node (lf 8120770601) (lf 1062926485121794060) (lf 8120770601) (lf 8120770601)) (node (lf 3277089) (lf 1153051255569743942) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906250925) (lf 131956428898400) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 16576462916) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 10737991712) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 878287699444989976) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 8486367057400671240232) (lf 483379) (lf 483379)) (node (lf 6107586587) (lf 9127460872) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672121417788) (lf 84667764604954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 1008913530458210348) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 1080987068354265146) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 87970325725196) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303956250849) (lf 8781641067768174051376) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8264866511433774596240) (lf 1035944475614822484) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231119024) (lf 999897532962947084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941613) (lf 9530032142) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 8781713150650979549278) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524477583) (lf 7084306414808068325404) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 129754385449030) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 557116) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 9150611973642008690728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 792708305771692040) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 8781641055673546145818) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 1144021519413788718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570745373) (lf 8486529204579442917448) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789603) (lf 8117261023746805940236) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 5369282628) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927599370584068) (lf 1135030264486920288) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 98531217821735768226848834) (lf 12013748250) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855504637150434525356) (lf 8781370833098833657870) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 1466436) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 8191147080333092323342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122891) (lf 3539315) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 1080958479038251036) (lf 12819226767) (lf 12819226767)) (node (lf 1531287651155091524) (lf 120952453726259) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16443416757) (lf 15838576700) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667218440) (lf 878307490923020316) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023609) (lf 1144046258022760488) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 8707655911099364409352) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711701987074490430) (lf 87965628334112) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606352326807) (lf 963877534721294388) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 9150620998433449492552) (lf 4362592303) (lf 4362592303)) (node (lf 893029) (lf 720652911562194956) (lf 893029) (lf 893029)) (node (lf 3326217) (lf 140746078863428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 3288670217) (lf 756691608480841758) (lf 3288670217) (lf 3288670217)) (node (lf 876611) (lf 1062947928685772826) (lf 876611) (lf 876611)) (node (lf 141303419363565) (lf 999877188910628878) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524526761) (lf 6346436652957855711262) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150809) (lf 1112518865097424988) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 14764703824) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590957989897410068490) (lf 900827138461597726) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 1080987067414741036) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 1071931485487415304) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 1071944679627030560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342749209) (lf 1116999922454822970) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 1135039062794535012) (lf 12819226783) (lf 12819226783)) (node (lf 135255904018598) (lf 1062926485121695756) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490073) (lf 129749620490310) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3178845) (lf 1543626759) (lf 1543626759)) (node (lf 4094042157) (lf 864793392700719162) (lf 4094042157) (lf 4094042157)) (node (lf 15906480269) (lf 12013043772) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 10335256602) (lf 2007251) (lf 2007251))) (node (node (lf 97316511015049) (lf 116561319952468) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 1080958479843557416) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711753881) (lf 8117206978352254140424) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 8707583863400931000346) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025421) (lf 1008913530189774888) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 9372062977818008420398) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 9445804897225986129928) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358969569) (lf 1071953475719954480) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123705863954577) (lf 1026930679290298440) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 806232303625043980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 8781641047976964751372) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 1153042459476590672) (lf 3227941) (lf 3227941)))) (node (node (node (lf 84122371432581) (lf 3391851) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 138554572406908) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 120958292295748) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131093) (lf 130852622024736) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 878307490654584856) (lf 5838659603) (lf 5838659603)) (node (lf 1466531) (lf 8265042157312772997160) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 140746616209416) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180253) (lf 84667764621338) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084556) (lf 1135014320024813612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064438813) (lf 9150593972437638709312) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 9395896332) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171700928) (lf 4698177596) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1335331) (lf 1008923977362178134) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 806229005224329230) (lf 1597507) (lf 1597507)) (node (lf 1639378441399517228) (lf 130851414065166) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 2023504) (lf 5436416071) (lf 5436416071)) (node (lf 140203907735787) (lf 78070023684110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206988890263601156) (lf 3424633) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 8265006121918684200988) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 135804584968272) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 655428) (lf 974951) (lf 974951))) (node (node (lf 10805780631) (lf 1008913529384468508) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 1080966176693501996) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 1071931485487333384) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 990879885126303776) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218076303) (lf 131954483036212) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 1144046260170244168) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156770) (lf 9445453618654073847820) (lf 134156258156770) (lf 134156258156770)) (node (lf 3260685) (lf 130849266335812) (lf 3260685) (lf 3260685)))) (node (node (node (lf 873787397950718084) (lf 3260753) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882300070) (lf 864777999537930270) (lf 101166882300070) (lf 101166882300070)) (node (lf 1679555) (lf 98417028677664) (lf 1679555) (lf 1679555)) (node (lf 140753663541484) (lf 990869989521752078) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96217938927759) (lf 3211649) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783081) (lf 7084324430306089467934) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 1112519965682810988) (lf 16711868617) (lf 16711868617)) (node (lf 8389615723) (lf 17180917840) (lf 8389615723) (lf 8389615723))) (node (node (lf 120409073885339) (lf 1026927928028200990) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 1135039059036438572) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 1062924286098538504) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889590881) (lf 8781650066171335786528) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53328528777241) (lf 954870336271843392) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 806232303356608520) (lf 1581121) (lf 1581121)) (node (lf 6913040425) (lf 990868890010042380) (lf 6913040425) (lf 6913040425)) (node (lf 3244315) (lf 1062970465587003462) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9597689991) (lf 3342685) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 1135012668878323776) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449747535) (lf 135804450734140) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 120956614574106) (lf 2023635) (lf 2023635))) (node (node (lf 97317584773261) (lf 126456924602470) (lf 97317584773261) (lf 97317584773261)) (node (lf 7084346957107568115856) (lf 1080962877890134056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117010369560772760) (lf 9445372551661757775880) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492573) (lf 8117360110635189665818) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129505521677) (lf 1116999921246863400) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 1080969475765305396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 639588117598289932) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358772929) (lf 1062946276331012144) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 106113677893777) (lf 1135017070347386952) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 98415686483980) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 9445795892225754628108) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 1071986461069115472) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328850567662002214) (lf 7379454317788934766616) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 130853897093188) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566517) (lf 11811733552) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 12349513906) (lf 9150485872852442087464) (lf 12349513906) (lf 12349513906)) (node (lf 14698569883) (lf 693629114103578632) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 990876586591518746) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 954870335063883822) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 1135039060378615872) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 130851279847436) (lf 15101304993) (lf 15101304993)) (node (lf 9482761497348356702400) (lf 140746078847036) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6778363945) (lf 1117010368419266646) (lf 6778363945) (lf 6778363945)) (node (lf 1859779) (lf 98415820701710) (lf 1859779) (lf 1859779)) (node (lf 139104396091621) (lf 693632412638461966) (lf 139104396091621) (lf 139104396091621)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 139654084452478) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 15839158380) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 78070694838286) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 1080973872201269276) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419007622332438) (lf 135805524607056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 15972810820) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 1116999920441557020) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 9150449846254446313516) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811278492) (lf 999873890375729160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881521099734106334) (lf 990879885126320160) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191075032088930599054) (lf 878307492936286266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 1080989269927690336) (lf 8523341855) (lf 8523341855)) (node (lf 16376496357) (lf 8191147079233580695564) (lf 16376496357) (lf 16376496357)) (node (lf 3211535) (lf 1071977664975962180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 101166882300040) (lf 837761899331797032) (lf 101166882300040) (lf 101166882300040)) (node (lf 1794255) (lf 1062947929088426016) (lf 1794255) (lf 1794255)) (node (lf 140753663525040) (lf 1152999578523009038) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 927828394321764486) (lf 107212853870620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607919) (lf 8265006123018195828766) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950549) (lf 630578719991365640) (lf 16711950549) (lf 16711950549)) (node (lf 17114833147) (lf 140752253354076) (lf 17114833147) (lf 17114833147))) (node (node (lf 981871590655615122) (lf 1135014319085289502) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 9372080991117006307372) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 8707854069482969071624) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421467232) (lf 96761587138608) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10625756967207516225564) (lf 1035935129564659776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010401) (lf 98415418064904) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121000009) (lf 1152998479011299340) (lf 8121000009) (lf 8121000009)) (node (lf 3440927) (lf 1071978764487606342) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3342687) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 131954818285640) (lf 7315234829) (lf 7315234829)) (node (lf 5302181903) (lf 4698177587) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 96767761055776) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079378060) (lf 136352529252472) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8855301943827497287824) (lf 9297996775047603634216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869907) (lf 9127297032) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658419804) (lf 84666959233050) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164998020239958028) (lf 878304193461829676) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126004372998078618) (lf 8412580091001303466042) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 8781289767206029213708) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224686305) (lf 1071953475720052784) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 123705863905425) (lf 963886881576763476) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695649) (lf 76973800554508) (lf 141300197695649) (lf 141300197695649)) (node (lf 1958123) (lf 96766553096206) (lf 1958123) (lf 1958123)) (node (lf 3244337) (lf 8781650099156684619868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243183) (lf 9371846792941266337816) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 135804450734150) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 129754184122416) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 9298167911833444024360) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 8781343808202534502408) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606910172) (lf 1153006175592775706) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52229017165839) (lf 131954482987054) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 9371900862525073948744) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 693631312455745548) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 130849266253884) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927599370633250) (lf 1035951072684589152) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 97926681115941660810297348) (lf 135799216144398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 720654010402734094) (lf 139104127590573) (lf 139104127590573)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 401449) (lf 864776900026302492) (lf 401449) (lf 401449)) (node (lf 647235) (lf 98416626008090) (lf 647235) (lf 647235)) (node (lf 8855513644349823500462) (lf 1071934784022282254) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369121227842879528) (lf 9150611967044938924060) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 140749501890640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034745) (lf 14898937926) (lf 8658034745) (lf 8658034745))) (node (node (lf 32437673631771) (lf 878296495940796446) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 8486403088396713525292) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 74772159971336) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 1153009474127577120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 76970512121868) (lf 6912794663) (lf 6912794663)) (node (lf 3326223) (lf 1153051255569743940) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 864785696119324716) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 98418102501424) (lf 1925339) (lf 1925339)) (node (lf 111830139851395718072385586) (lf 9445795893325266255886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79724190736521) (lf 107214464483380) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030833321) (lf 1080989265498505246) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852185) (lf 6493893499862860808200) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 720660606801412122) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 878307491728326696) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1080987067548958766) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 8781650052977196253192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002353) (lf 96762392510512) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88521357598865) (lf 1144021520621748288) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862534705) (lf 1071955126732570632) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621351947657871400) (lf 1071933684510752780) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3293473) (lf 1153052355081388102) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218125) (lf 1135030261064368224) (lf 15906218125) (lf 15906218125)) (node (lf 16040845519) (lf 5369266227) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 10738073632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 878288798956634136) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 9150449844055423057960) (lf 417827) (lf 417827)) (node (lf 8255135771) (lf 120955406614536) (lf 8255135771) (lf 8255135771)) (node (lf 114852565098911132447113276) (lf 990876586591420442) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682637) (lf 1026927928967725100) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 1080989267377553466) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976316379168) (lf 96766418878476) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141303956250817) (lf 8707863098672456384560) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8265006124671624773784) (lf 131955624009812) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119008) (lf 1062947927746248716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68726792478821) (lf 9530114062) (lf 68726792478821) (lf 68726792478821)) (lf 3391797))) (node (node (node (lf 7379454317793297612932) (lf 3359091) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 7379454319987958022172) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 135805524607046) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 573500) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338296188937) (lf 878294296783290396) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515699) (lf 1080990365681238056) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 792708305905909768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023726687) (lf 792721499911225376) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357615247) (lf 878304193998700596) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 1080989268317077576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 8191048000041778364428) (lf 15504007331) (lf 15504007331)) (node (lf 3178761) (lf 120952453644356) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927599370633220) (lf 1144037463741677664) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 98530627489893313900199942) (lf 12013797408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368015970476) (lf 9445453619753585475598) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309885))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 1144039662764933220) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 1466438) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538450182222) (lf 8707655914397899292686) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 7895990175650529263644) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 120958292295760) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 15972810812) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564851) (lf 9298275998224501112872) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 8781442887394336833544) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358985967) (lf 990879885126238240) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 9371981927318366765128) (lf 4362592287) (lf 4362592287)) (node (lf 827461) (lf 8117288045344570212364) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 120952453726276) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 774706006990356510) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 1071955127940530202) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 1062927584633339918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961593105863866925062) (lf 3441023) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 7379454321087469649950) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255881) (lf 1071977669606621276) (lf 15101255881) (lf 15101255881)) (node (lf 1153058410315284664) (lf 14898937936) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102815008792731) (lf 954870333990141982) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 8486529189186280128556) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 1152996279988043784) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 1153009474127659040) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53328528793625) (lf 1135014320964337722) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 1117024664419237990) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 1071933684510654476) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522841) (lf 130849266335814) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3195229) (lf 2617368583) (lf 2617368583)) (node (lf 3288702989) (lf 1008911879311720512) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 16576446524) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 10335322138) (lf 2007219) (lf 2007219))) (node (node (lf 97317584773263) (lf 117660831580246) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607913) (lf 6862999535715749363752) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227720) (lf 8190993954647226564616) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 792718201376342042) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 1026927928699289640) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 1080966177230372916) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 78074720927756) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969537) (lf 96762392526896) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123708011454623) (lf 1035937878545055816) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288176160) (lf 1112477078286237708) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13355992209000642732130) (lf 8707863078881247084556) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3309861) (lf 1062971565098647632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454789) (lf 3441003) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637904994319) (lf 139654084034686) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 122057803939908) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131061) (lf 140748226822176) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 900827138058944536) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 8412616109902717845544) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 6493947543058389352456) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719085) (lf 990876586591436826) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120956816408716) (lf 878300895061114926) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570860061) (lf 9298167925027583557696) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 120955675049996) (lf 15101321377) (lf 15101321377)) (node (lf 9482770506747171569856) (lf 120952453627964) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1368227) (lf 1026938375871692886) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 806232303759261710) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 140747018862606) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408183)))) (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 14764703795) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 990869989521588238) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206988891270258698) (lf 3449251) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 8412580074508629049372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641470535) (lf 129749620490291) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 14764703812) (lf 974935) (lf 974935))) (node (node (lf 10268893321) (lf 1026927927893983260) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 8265006130714777223212) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 74771488866312) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358756543) (lf 1062937480237973536) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218043535) (lf 1116999922052169780) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 9372081006510169096264) (lf 8523341883) (lf 8523341883)) (node (lf 15839568098) (lf 792710504794947596) (lf 15839568098) (lf 15839568098)) (node (lf 3293453) (lf 140746078945348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 96768366002312) (lf 1026907586123563038) (lf 96768366002312) (lf 96768366002312)) (node (lf 1794253) (lf 98417028759584) (lf 1794253) (lf 1794253)) (node (lf 132507124990128) (lf 999877188910710798) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 113810124972175) (lf 3309953) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524493969) (lf 8412490003615593103390) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430052505) (lf 76974940848136) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 122060555403356) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 1035935127282958366) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 1144046258291195948) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 1071931485487497224) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 9445732852826087604256) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293661) (lf 963877535526600768) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260913) (lf 806241099449761800) (lf 35738356260913) (lf 35738356260913)) (node (lf 8121016393) (lf 999876089399001100) (lf 8121016393) (lf 8121016393)) (node (lf 3277083) (lf 1071977664975962182) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134560903) (lf 3162463) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 1008916277358231624) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 129754385449020) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 122056126218266) (lf 2023603) (lf 2023603))) (node (node (lf 97317584773257) (lf 16107307019) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827497320616) (lf 9297969753449839362088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253129368) (lf 84671522357256) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492541) (lf 8191147086930162090010) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384602653) (lf 1135014319756378152) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325083) (lf 9371846808334429126708) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329633) (lf 639588118269378572) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224751857) (lf 990888681219424304) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123705863938193) (lf 1144024264971190283) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 98415686500364) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941739) (lf 9445804899425009385484) (lf 1941739) (lf 1941739)) (node (lf 3457327) (lf 1153051255569743952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001391241) (lf 3260781) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 8412490000317058220056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184724396580936) (lf 12013142086) (lf 184724396580936) (lf 184724396580936)) (node (lf 7852564565) (lf 11811815472) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 1026927927625547800) (lf 10671546515) (lf 10671546515)) (node (lf 134152768102578) (lf 9298059825442386935848) (lf 134152768102578) (lf 134152768102578)) (node (lf 16846119067) (lf 693629114774667272) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345131228) (lf 999883785980477466) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 1144046259633373248) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 140746884644876) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 120952453644348) (lf 3162371) (lf 3162371))) (node (node (lf 6778429481) (lf 1135024766928781398) (lf 6778429481) (lf 6778429481)) (node (lf 55531042054213) (lf 98415820718094) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 693632413309550606) (lf 132507057823917) (lf 132507057823917)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1135043458626453624) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 16577822828) (lf 4899512329) (lf 4899512329)) (node (lf 132507191861423) (lf 990869989521653774) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 9371846795140289593372) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248573974) (lf 130853897093200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 17180917828) (lf 2023639) (lf 2023639))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 9298023798844391161900) (lf 2023575) (lf 2023575)) (node (lf 9298154428528259072156) (lf 1062924286098440200) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099734106302) (lf 999887084515278880) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104918) (lf 900827140340645946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 9298185957018279116896) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 76970377838604) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 1062971565098647620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3490133) (lf 106501) (lf 106501)) (node (lf 12550791341) (lf 864783497096069160) (lf 12550791341) (lf 12550791341)) (node (lf 1925327) (lf 1071955128343183392) (lf 1925327) (lf 1925327)) (node (lf 1007733) (lf 8191345238716696985614) (lf 1007733) (lf 1007733))) (node (node (lf 927837190414786694) (lf 107212988088350) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849681) (lf 1080969474288910366) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101239449) (lf 9445363544462503018504) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 129757271130206) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983952629915) (lf 1144021518340046878) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 8781641045777941495816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680482238421270592) (lf 1062946276330930224) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88521357631633) (lf 131954483134528) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 135798813409288) (lf 35738221944865) (lf 35738221944865)) (node (lf 8120999977) (lf 990868890010124300) (lf 8120999977) (lf 8120999977)) (node (lf 3490079) (lf 1153043558988234822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 1117002668415320136) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 12013060164) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 10737909792) (lf 1859795) (lf 1859795))) (node (node (lf 792721505079378056) (lf 138551552508028) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8855301943827363070096) (lf 7379562412976084877352) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869851) (lf 9127362568) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419772) (lf 990876586591354906) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521223397517) (lf 878307491996762156) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 1080969476167958586) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010214945) (lf 9445372553860781031436) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224686273) (lf 8191345257408394657840) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 135799081926668) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925347) (lf 9529950222) (lf 1925347) (lf 1925347)) (node (lf 3309873) (lf 8781713149551467921500) (lf 3309873) (lf 3309873)))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702671) (lf 1080989265095852056) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 122057803939910) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 130853695766576) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 466967) (lf 8486529186987256873000) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 720650711867850760) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054703836) (lf 8191345245313766752282) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 9371909869724328706120) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181475939) (lf 693631313126834188) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 1071977664975962172) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923201055637508) (lf 131956429316192) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 11953940565910645915652) (lf 1062947927880466446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368016167116) (lf 720654011073822734) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 900805697045331996) (lf 3825541129) (lf 3825541129)) (node (lf 745551) (lf 98416626024474) (lf 745551) (lf 745551)) (node (lf 9372026984762365821102) (lf 1152999578522910734) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828892453732493) (lf 3539325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369129474381430828) (lf 1080990364875931676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255893) (lf 140746079264848) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 15838576710) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590831888008332066826) (lf 878297595452440606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 9150485875051465343020) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 990866690986786824) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105473) (lf 990879885126402080) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 1026927929907249210) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1080990369707769956) (lf 12819325103) (lf 12819325103)) (node (lf 135255904018658) (lf 76971183210508) (lf 135255904018658) (lf 135255904018658)) (node (lf 3375385) (lf 1153052355081388100) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 1026915282704957484) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398220994) (lf 999895880608145456) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2023669) (lf 9445804900524521013262) (lf 2023669) (lf 2023669))) (node (node (lf 88520417992845) (lf 107214867136570) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751766673) (lf 7084324435803647606824) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950537) (lf 639585917903945736) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 720660607472500762) (lf 17114816731) (lf 17114816731))) (node (node (lf 18143888236557) (lf 900827139132686376) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 9150593962542034059310) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 9445732839631948070920) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002337) (lf 990888681219326000) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 106113677910169) (lf 954873085252239432) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 806222408020246540) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843262521384) (lf 1152998479011381260) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3326241) (lf 999920069864292432) (lf 3326241) (lf 3326241)))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577741) (lf 131956697333860) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972559) (lf 12013142084) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 120957017227296) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 9298023796645367906344) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 122054918258696) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792886373586534460) (lf 999883785980379162) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87971467575436) (lf 1035935128222482476) (lf 87971467575436) (lf 87971467575436)) (node (lf 33539064504365) (lf 1080973874617188416) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 9395732492) (lf 15101321437) (lf 15101321437)) (node (lf 141303956119745) (lf 8781650074967428808752) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8265006124671624773776) (lf 1117009268907638868) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231053472) (lf 1071955127001006092) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 68726792429613) (lf 120955809267726) (lf 68726792429613) (lf 68726792429613)) (lf 3424565))) (node (node (node (lf 7379454317793767399558) (lf 3391859) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403519221903) (lf 8412471988117571960860) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879364) (lf 130853897093190) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549813) (lf 655420) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 878296495806578716) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 792708306576998408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634747998) (lf 792721500716531744) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 9150611991234194735176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 720652910220017676) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 122052099489860) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1035953271707844708) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 12013928496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298226494919463764140) (lf 792711604306575374) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 131956831969382) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 655411) (lf 4899528773) (lf 4899528773)) (node (lf 13503516619794991923246) (lf 8781442890692871716878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 1080962877084827676) (lf 16040452239) (lf 16040452239)) (node (lf 16443482325) (lf 120954265763920) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 17180917820) (lf 991351) (lf 991351))) (node (node (lf 1261038684137005064) (lf 954870333855924252) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1466535) (lf 9372080988917983051816) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 74771354583048) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985951) (lf 87965628399648) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606352326799) (lf 1026927929504596020) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 1117024662405972040) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 8191075021639542636556) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 122052099571780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 810734804009386014) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 135800423940128) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363505) (lf 1071934784022298638) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593105864873598986) (lf 3506559) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526737) (lf 1080956280149180446) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950551) (lf 1112518865231642718) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 15838576720) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 963877533244899358) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1080989266438029356) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862875) (lf 990866690986868744) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808577) (lf 8191345248612301635616) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53330676293663) (lf 1144021520219095098) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 806221308240166920) (lf 17114325151) (lf 17114325151)) (node (lf 8121016421) (lf 1152998479011282956) (lf 8121016421) (lf 8121016421)) (node (lf 3162395) (lf 140746078945350) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 1026926277821235264) (lf 7315267629) (lf 7315267629)) (node (lf 5436465223) (lf 12013060156) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 10335338522) (lf 2056439) (lf 2056439))) (node (node (lf 88520417976457) (lf 123158389719136) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030800529) (lf 7084360464600666636328) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008923978503880856) (lf 8707502788712033533960) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889607277) (lf 792718201510559770) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51131384569883) (lf 1035935127954047016) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399003) (lf 8265006135112823734324) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690051105) (lf 6493893502061884063756) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358904033) (lf 990888681219342384) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 106113677893785) (lf 131954818703432) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 98415686418444) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 8781650055176219508748) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 1071978764487606352) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060943) (lf 7084252369413516525592) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 135804584968260) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566565) (lf 11811651632) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 8486403086197690269736) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 693629113432489992) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 999883785980395546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120957017759884) (lf 878307492130979886) (lf 120957017759884) (lf 120957017759884)) (node (lf 35738221977645) (lf 1080989267780206656) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 122055186694156) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506746634698944) (lf 129749620391996) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1859747) (lf 1035945575126450262) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 806241099852414990) (lf 581699) (lf 581699)) (node (lf 1639378441399468076) (lf 6493947546356924235790) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 136355549569144) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 14765416540) (lf 4899528713) (lf 4899528713)) (node (lf 132507192058031) (lf 1071934784022216718) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 1080969474154692636) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 129754385449040) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 14898937924) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349897) (lf 1035935127148740636) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 8412580083304722071596) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 74772159954952) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824415) (lf 1153009474127560736) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 1080987070233313366) (lf 4228243487) (lf 4228243487)) (node (lf 16376439010) (lf 792710504929165324) (lf 16376439010) (lf 16376439010)) (node (lf 3326221) (lf 999920069864292420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 131951999713310) (lf 101166412513416) (lf 101166412513416)) (node (lf 1925325) (lf 1112510064977739808) (lf 1925325) (lf 1925325)) (node (lf 1153054011731837104) (lf 1062927584633421838) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 113811198828687) (lf 136352529055755) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030849705) (lf 1080958479172468766) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868569) (lf 630578719186059272) (lf 16711868569) (lf 16711868569)) (node (lf 8523833435) (lf 129757136912476) (lf 8523833435) (lf 8523833435))) (node (node (lf 120409073901723) (lf 131954482855966) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 9298276000423524368428) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 1152996279988125704) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889394241) (lf 9445795903220870905888) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53330676293657) (lf 1008913531800387648) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356260897) (lf 98415417982984) (lf 35738356260897) (lf 35738356260897)) (node (lf 8121016361) (lf 1062926485121712140) (lf 8121016361) (lf 8121016361)) (node (lf 3490077) (lf 1153042459476590662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211615) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 1026930675867746376) (lf 4094009357) (lf 4094009357)) (node (lf 6375989319) (lf 135805524607036) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 129752707727386) (lf 2056419) (lf 2056419))) (node (node (lf 720655664502898824) (lf 16107307075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8855234388183685070992) (lf 7084387486198430908456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867118911640) (lf 87970057289736) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889361469) (lf 8707655920994969059354) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528610971) (lf 1080987067951611956) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010313297) (lf 8117206980551277395980) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751841) (lf 999895880608383024) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 123708011454621) (lf 1144024264971190339) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 135799081844748) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 84671925010446) (lf 16040943843) (lf 16040943843)) (node (lf 3178801) (lf 1153052355081388112) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594819598) (lf 9150395792063801491480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 16576544838) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 120958090969136) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 14429642899) (lf 14429642899)) (node (lf 134152768102578) (lf 9371846801737359360040) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675162) (lf 8191047997842755108872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 1062934181703188506) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022421519) (lf 1026927929101942830) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311917) (lf 9298276011418640646208) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821409) (lf 5903651734897633214476) (lf 17248821409) (lf 17248821409)) (node (lf 3252619) (lf 122052099489852) (lf 3252619) (lf 3252619))) (node (node (lf 6778429485) (lf 1144031966183538774) (lf 6778429485) (lf 6778429485)) (node (lf 11953868501719538221060) (lf 135799216062478) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091565) (lf 720654009731645454) (lf 139104396091565) (lf 139104396091565)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 1144050657881211000) (lf 2751782921) (lf 2751782921)) (node (lf 5436416009) (lf 15973376110) (lf 5436416009) (lf 5436416009)) (node (lf 9372026984762366017742) (lf 999877188910612494) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 774704907479523460) (lf 3375485) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605737) (lf 8486529180390187106332) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 135805658841168) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 655430) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278472) (lf 1144021518205829148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 9371810775139363586092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976408625308) (lf 1071931485487398920) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099733975230) (lf 1062937480237989920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104910) (lf 954870335869190202) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 1135039062526099552) (lf 12953575599) (lf 12953575599)) (node (lf 6913024071) (lf 990868890009960460) (lf 6913024071) (lf 6913024071)) (node (lf 3260687) (lf 1071978764487606340) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734690) (lf 900812294115098664) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 98418102403120) (lf 1794243) (lf 1794243)) (node (lf 958547) (lf 8781641049076476379150) (lf 958547) (lf 958547))) (node (node (lf 927837191354318991) (lf 107213659177000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751766697) (lf 9371846796239801221150) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852233) (lf 78074452492296) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 130856782774366) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983818403986) (lf 878296496611885096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 1080969475362652206) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 9445723832432693313544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14167680481138641207360) (lf 1071953475719888944) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 106113677910173) (lf 1116999922857476160) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 98415418146824) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778593321) (lf 999876089399083020) (lf 6778593321) (lf 6778593321)) (node (lf 3211553) (lf 1071986461069115462) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 1026943870007279712) (lf 11879686285) (lf 11879686285)) (node (lf 6375989263) (lf 7986528324) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 10737975328) (lf 1859763) (lf 1859763))) (node (node (lf 792721505079361672) (lf 139651064135806) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 434227) (lf 8265006128515753967656) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 9127378952) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 84667093516314) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682651) (lf 900827139401121836) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 9371846811632964010042) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695200) (lf 84671790792716) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224555201) (lf 8707854091473201627184) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123708011454609) (lf 1026937276360065108) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 1112510063635562508) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2056427) (lf 9530015758) (lf 2056427) (lf 2056427)) (node (lf 3326257) (lf 9445795936206219739228) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 8412426952121298173980) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 135804584968262) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 140749300564016) (lf 16712114357) (lf 16712114357))) (node (node (lf 7895918115861830975622) (lf 1144021517937393688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 1080989266169593896) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 9445453616455050592264) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256988) (lf 8707854079378573721626) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86441664369572614550798358) (lf 1135014320159031342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 9371954905720602493000) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 693631313797922828) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1071978764487606332) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599102148612) (lf 1117015865977405536) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 56630687899719) (lf 1071955127135223822) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167084) (lf 8191075022739054264334) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 335881) (lf 1008892088102420508) (lf 335881) (lf 335881)) (node (lf 876623) (lf 98416626106394) (lf 876623) (lf 876623)) (node (lf 9372026984762097385646) (lf 78070694854670) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381430824) (lf 9150620974244193681436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150857) (lf 999920075568562268) (lf 14430150857) (lf 14430150857)) (node (lf 17249018101) (lf 15972810822) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590957989897477251082) (lf 878304192522305566) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 9371846803936382615596) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 999873890375745544) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 999887084515360800) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022470681) (lf 1035935129162006586) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325087) (lf 9150621013826612281444) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846502) (lf 990868890010025996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408153) (lf 120952453726278) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 128655344124066) (lf 131952939237420) (lf 128655344124066) (lf 128655344124066)) (node (lf 15906611405) (lf 1071955129416925232) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 87971265249306) (lf 2056437) (lf 2056437))) (node (node (lf 97316511015053) (lf 107215269789760) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 7379472340983537303592) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 639585918440816648) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 720660608143589402) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537319477275) (lf 954870334661230632) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 1144046258425413678) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 8781713103371979554824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002305) (lf 999895880608284720) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123705863954585) (lf 963880284506996808) (lf 123705863954585) (lf 123705863954585)) (node (lf 96716463925156082222497824) (lf 12013633548) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 8191345237617185357836) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1062970465587003472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3228009) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754184654988) (lf 1135032460087623780) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714383) (lf 16576544836) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 122056528871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 129751499767816) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768237) (lf 1062934181703090202) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 990879889489084556) (lf 131954482970668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504349) (lf 9371846814931498893376) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 9395798028) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303419248833) (lf 8781713125362212110384) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8265006124671624741008) (lf 1135023667417153620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 1112519959240359948) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441399517284) (lf 122055320911886) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506485))) (node (node (node (lf 7379454317793767399556) (lf 3424627) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 8486258964412544385052) (lf 11745419407) (lf 11745419407)) (node (lf 1531287651155091538) (lf 140749501890630) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443547861) (lf 14764703804) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261025489527685128) (lf 878300893853155356) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515687) (lf 1117024660258488360) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 8117360100739585015816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711704186634747966) (lf 8191147090228696973344) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326811) (lf 900827139937992756) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 9371972920119112007752) (lf 1564735) (lf 1564735)) (node (lf 7315693667) (lf 720652910756888588) (lf 7315693667) (lf 7315693667)) (node (lf 3227913) (lf 129749620408388) (lf 3227913) (lf 3227913))) (node (node (lf 3154452519) (lf 131956697751652) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821732469624815622) (lf 491571) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007367613317292) (lf 792711604440793102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p32780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x296a781c41f1d3a178c4348895104e450c7818555228b105c2365143883e3a742f18869112a1f441db914184460a8289dc441161a024454586f722763c5409f8ee6a27b11346ec841f1d3a178c43488950fa211148a0913d19ae44fe02580c1016544f689f804b227a02e28a0ce9d1ac243f601790fca27f0a3c06b80b7227b098414e83b7077a3c0a89dc4dd225144e61bd9137868a44d62e9823ea24b36bc22284210f0e4494046804b029202cc0608f16a2670524046513189d204ca816c421083a053c816512f962a0244525512d888202f40ad8098a257107c78b8f030496178a894c53b16c2449e305862ea24b1e1c434841f0bc634846d79123805e022a890c4130432447e23682a1223b43a4416511b8aba14ea87ec41f21f9440e231842108361504288910308ee42da88cc42d0852445e34a86910a69445618386570b3d218643083f0a22702243c28787112622543d3877d023a002c02d5111818a443e13e80b4a21b086402d510b805e016a884c447089a3842883cf1721f23602882c18703163af2881c4471d111eb643a87ac8f67366c7bf842f08520954046878511261e9c08f8345050e08ec30e862704bd038608f812101c21ecc0bc51018e1614ea87fc21b207942ee433886f112621443d3878d217543f6879808aa1f7112474d50f98da209540a790f78bc63fe404648498a7a21221e7c3cf07a60c5a87ac2e505c600aa879cff90bc543c6316822315d140ee0178223207543be14380b8a1db1dac3098764a1d70a1c05a50e990a21f5285bc037216d439e00c90e58886027a811c43f2045438e0c08185062d43862a8846c8a7b214443745398a7a10cc29c460b8c22182c21e50678d220e8483347178d221c5a86fc6b90ddd437619f823085db0b7c19982ec8f231e44449877aa1b7158428950d99016209a86bc03721ab022c23390d38f1e1ff441750d187360f62867c05b213322143bf489fa132227a866c89510d141ae83582e8a19719d435250c987361d241ef434b85b2046c1a550c785b20d2a862c30105fa0642861c8a1113d1a96347833f0d49430626b8175023942fe0e583dca17b42d404550bb8112000c08e480b912a202a85cd04507e142de04483ef216b1e3c3fe8812a167205c4428794900b2014403889c8fbb22343ee47ed91421fb2858c2c701a542be0a28e44840f081c2d047db9cae357c09e8e448ee71dcc3ed82e8a15b1a442948717061a126a839d07305d142ae34786a4a153044403b50618d1e4182853c4850cb54296347833f20c1421632886f090f319e48424839866e0e6c16283d88fc3426441c47b385f221e43d947778eee1f82174c2d705d1428e34886b30e25428644d8832a13f36046bf84051b0542768458102a1370b7c197867d05d941b6349906ca133228444350978ee61fbc1a450958bde1bca849c4f50236392a848c80311172234445508f8cf21bc2846c10521171dd444742f185be0bc2844c6b30ddd421e16f832f05d942162f586ee832f41a4444419383260c340cb5083858218ca840c8950f6d41fe33c85eb0b12193c376507d9c86051473f507b8cfa1bc283cc7771009418e83181048f4322343d050778d1e19cc83682ff0d4941d63478677066a1a92839d06f020121ee44d879e8ef31de443d863aa0e3414c3ce506fa0d21e7a836c5770b4141ae400906991361f6a833c6bf0e2d1f8e3bc87e305f1015e02b8cd5080e335a832c10120070be4801879ca0c71e844468802a0c319c4352505f8ca60c5a82ec68105dd416e3ff83be8f4703dc18b47758eea1e8a82cc2e10d221afc32d42ef85be0bba82bc38920ab1ab41a4c2d90691414e4508838a0a31acc38a46f789c604ca175c2df05d51bce37b863f0de529e653c8ac706be2b3a827c32706422b1a56fc67b0de92b6e1c183c70b270be480187fe8b1b1a4c105857b0b3d0f862c686410b250f761f082fd07b92b5e56f8ad70e4a2b6a826c2fd061608ba825c67f0b1141263a5839b0e2d218640885bb0ee31dc44305047a05e40c4822c86b20872214406504186160f6224ac68d092940fe3e58879911a1f9a3e6c8790f9908ce10385a2845b08b417f8232a07b00d4122903b811640e614d90378f0e22543e85035881e403a819c2770c3540c61f2858100660fc23b7c08b0f121dbc40683f0a05f16042f0502d811a13fc815c78b205321d4423502787ca161c01c83f0a04b00c410f805aa047173421e50218b8e10f280fc1e70cb5407612d85f8a03720443e2c8510f894066272865aa02f099c05250158b9a096c2fd501389d210f27fbc0351fee022e040808aa02300e410c8409201f010402d40a581060292806c039043616140fa500b84ea02d2804c33907bd401e248863b107621f644d887c902b224c40a500585f21f64801c8a10fc5400602380a49fd70e9c3598fea9fff224c3c8410982120c5a7fec8930f4d3fee3d488950f253fe643788510f193fde0fa87890f8722143e14ff58b0617827f9c2f505ee0f0a7f8c4f30cd21b5a42cc85b10b13fbe1c082d906ae0d227f6c46f09213fae348852d0e7a1c5a7f4c3a10d7e0d4a7f3c45f01713f961c281a7078d169610785a49fc72e942d58afe9fc3126c07584ce9fbf0ae47eec09104bd2e46345868d17212cd61c0838316693f6e18d8355078129be18d832514dd) (ReplayFast.packedGroup 6 0x1ece85d8421083e44cc3d991871f451ece14780d32266462406b804b085a42ec1a386c5088a10843d98f171b5e0ed404691030f1a1e1c42888950faa1edc14e81b304c205a405c47b388960a3c069913301ae012c85d83470d9a460c8778169031635d485d841f0f65462685d813b2312464c7d184491f61464e210841f230e4646210841f089236b48c28f7ca31f46347d284551f41463622584491f65462609d828f01a6035c02590bb088a10848c48f171b5e0ed4046878d10a21f5414e8261017221ee0c5815c906721ec419518982760a3c06980d7217646248c183470d9a04ec02590bb051e107c8778169031635d43d9d18d0f6640bc76b518d883e40bc7c147b3883e108420e870b205e1eca8c5c41f205e3c1a877c44521dd4626210841f0896461e6d48f79230b45fc0465183883e3c646d88f81230313ec8bfc78d10a221bc817517d89d204d28bdc1e7047d44062b39100a2f3190432786f4a2ef3ec487c8fa8a2eb108420f8cb11a4243e468e51738d7208fa8b8c70b0c3945be47c81c1120545b633886f4a2c30fac32d4ad382aa458404c4acd95a60d54566516b86720f5a8b4c54509fd459e19b83d8a2cb108420e886710de224c42887a70f1a0474001808ea2c70f3c0ef5161885a04ca67ac8930f4e33d408f515f87560a726bac42110de453c4288d750f1a02328aec421083e3edc6d890f91f59456e00b90eaa2b310ec11f4347868e3a5a8abc4e9027144ce6b081491cb142ee12582491b5d37ae3fe878e868f0d1c6f54f7181f201626f5c44d1bb113ee2109132868f13ec2248347030e3a6a67ac345050e174c11f802101690d1e1a38e7a99d7108420e813d21750d1e87d8deb068d1ee643a87b8868f1cdc27d816903161c3c67a83b51ee233ac09f834699d7111420f8ee919d6178c02580bb10d202d444a826122ab1f4414e4347888a107c1a385e31a42454e02580bb21d50d1e1da844b089a108420e886710d221b4449889510ea1e9c3db87d10ff2047c08e81b1053a0a841be834701b207fc18e826f02061e843e54f7189f605a439b828f1ee2052409f8d749ee3108420f8f711aea43dc7744f71883e3dc48a7c421083a219c895c8930f4e047c1439125868a36062e9825f047533d627d81690e1e1114210841d225633d4882804b050e02d405d8d81028642ea816c895108937ae39b841f1bd63dc62f18e9c9e07174c30e4deb90d222543e88e59076a4502691c3451983174c11f802908792ed601091388e1f112c74f44fb889a112c39b8449088a107c20e84fb0e1e389c7128e231c52382c522870b0bc63884434886b10da225444288750fa220344238bb51be6159c29d853909d237ac0a384ff08c612645f78bed0842107c87c8d4b1a46330401d80c70222077c1d583cf0542013c10980749a4740c47084bb5883a453a387ce7b08961cdc27d8449088a108420f870f227e3dc46908d1f1a462ecc5da8d251e06159c3858d1d0a7614e487c84e7196202f405980b700a6014414583cf20593dc6387844b0e6e112422291251ee23ec47d990fd1b5a02f48a6c287016d449622584490e6e13ec8a9828f0de6453405e863314c53dc622584490e6e13ec3879153088a159c7b880bd016e0a1c74f502d8d2a077c25781130eca0c5c32286f49ee3112c2228f71224a2254385877d0a7613a48aa8daf1f5600bc8168463050e02e401e910ca2ab107c20e85e321fa21ac4368dab1aea221443a8147101a211c27f84632062366a8a9c44514b644948a68a451f6243f46d6514d9f7243f46d951259f6e43f46d84a5b817a44b400b80b28e1f1134225873709f61124222841f083a4494043914714b61c3c6908f030bc6453468e4a5b94b6107c39b8e9d0bc60ed48a8c869112a1f448a0514f8aa244ea8a6c551029a452e436902909fd452605c80232287174c21e4a5b88961cdc27d8449088a3c6c78b912b1e2a3c64385886b10da221443a880d108e296c75ec5630a75296e22284491e2a112c78c870b14b63c4c20e84e91d7a051c27f846320623c1a89ec4dd0a754496147844516ca0ed47b888950fa20a74130911b816e02e402580d69ee3107c43485e322493c0e68f8d231a4a291626e870b14892d96224844b088a108420f8f1b1e2a3c64883870b1e26296e26e8a458abe14ea39bc243048e3dc2387cdf31b02451c67a44fb883e3a742f1871d0892112c226828f088a44f47818e271c46382c1db84fb19821cdc6f980c70e1e388437991428e1f15843874737889a1124711886d10ea211c43488951156111420e85550e6a1be439b913b1c411cde26e911a89f711342248e230896389c4368875108e21a444a88ab104e1c74222841d00aa29142b2870f1c421bcc2a784fb08da1cdc52d8b6508ee100c34b81d1099d1c3e220815b09ba14ec28785130e1e3dbe33d86ee948b1c746f983dd01aa15545258a450aba1bca781d13d083e3a742f1886d10ea211c43488950fa21c7414784451e06451c68483b7053a098405b80bd07ba3dba8a3c04b017602ca7b7c7d1051e111420e83b7053a098405b80b90176007c0118cf50aaa3dbc68e913b829a13fa7b7ccf50aaa112468f871d088a157489d4f03a27a107c74e85e310d222543e8871d0892111478180bd016602dc00b8261225a0a7437983b71ede3db48a1c5650a9e)) (q (ReplayFast.packedGroup 6 0x107c88d853b04c2118c36685e310d222548aa446387ba3f3c309883c87ff0d1c2288453089e111c147844507fe32346478fc5192238bc7e58f2109ba29140b4818f03163bbc0d88db9088211cc3708353217506c609f83b50842107412484fb0f1a1e143c38851112622543ea87a70f6e0a74150811d023e06c40ff838901b20ca4137c2f9207e09ba1ffc34708a6111c23183ff1bb6113c2238ea50882107c12585e310da21d43fc8869112a1f442288447088a137440d8ea9148a062c69150bb850e3302691d02f076a0a741308d22a05f04fc7244d23888a348c1bd4ceb956a2c440d08a8f81222a3a40dc4471cb50ffe20f824b08c6178c43788510f1a0d1c22984470e1e0ffc6a684fb1be91c3e22784471b6e13ec78f43ff868e092c20f84630bc621bc428878d0e1e21a444a87d1088e0a3c22283ff148a1b840b4818f0316206c1da84fb053a2f4413083531b0121ee27d8d629037360c75f814322c91c3e22884471e4613ec6dd43ff84960d1c228844707fe21ea231c34708a2114c2278447088a1b142318441103638b471884dd0e1d206e23186c5068e206c50fc447089e3a9240dc44108a2111c147844508e63aa2231c24b068e114c2238463068e206c362824b08a2113c2238ea510f70a3c22284dd0a2611cc6dd828f088a3c8c1da84fb0f1a21443ea829d04c221ec88d481b8496114c223881b08c735346fa84631c25206e125844f088e0ffc6db8f8708c63c7a1ffc24b08a2111c2228421083e107420d83ff1b0636ec6ce8a4502d2062c6bb813f080e1604817886710d6224c44287a7101a047400183f087ff10b42288447088a3aa43858a450a6a05a40c5848b0496111c210841f083a106c50f8f091db20ed40a484fb19d61e343c787850bc221443fe88930faa206c3d382a1023a16ac2db800b07fd287e1258a1ea17300dc78cc5810edd3c5e8168826868f0d1c73d4ee990d222544134c7384c20a72239ca45031e11ca41ec25f1621118e0a484628f7740bc2c090b88e6f222c42b45cf911a20f2231c421011a1e34428886f083e40ba1a3ce9708c60d1c222844d089611242e78f190f761cdc87786c5017a061c05b80b300a6014463986d118f631e47db8ee91f7131ce0c38c7118e63eb47d78ee9879e0a2c2b3870b0eca077c1a083168f773ea43688fb08e6f0d1c22685cf1e32112c39b8463088a3ba40b490bb1e2e3eac7db83b50aa205341438a211e261eec69090db90a21f548a050bb8da23a62789c04b017602d2774c347089a173c78c873708c611148a38ee91e2e3eac69083b51e25411e1438f029e27088c20b82a1223a4382774c6d11a3a107c20b90471ef53af63858ebc8b9f11242268463068e1b1422284410b9e056c6ba918f1c46389689680bd22b535d626e90da8b9f173c87d4b65809600ec05d80788f7b15a428947b38ffa1ef22e7c4630882112c22683470d8a111426e85cf1c4a389c3668e290abe1c3e522870b0a26143429a815901e606441cc87b28b9f112c23183470d8a1c3c0c78b6508820a3c2228e9f1d4211ce26e855f0e16143429a869508e61284243876507ae0bec17f85cf087a0fac2d082870c41173e2e885cf0cb51c3e23184dd0e1e110422282872291118e1a384452176118c7898ee9089a112c2248d751e3245748828187227e45d4017808b0f0e22543be8445050e02e401e841722194416210841f22ed440e0c39100a1df1b343678faa9dd33e8c3688f9e9aeb0d1c2318f1321760a3c2228421083a1134225915d1dd20ed40a484fb0f1a1e143c38851112622543ea87a70f6e0a741308f191aea446c0b4818b144215447729125023d3c6671286d11c413c4e6d786d11b553ba6210841f220e3c4a510c3b50365118e1a38463144243ec74b4df3847e008405c4a219d2e11346ec844b14422d963668e9c944311140c38e9f148a3a8250dc0371435287e01b841f143745fc04547b389421d92231d0bb21de42ec20f8a1b0f6642ec1478445089a112c89984631c4a3c5c6d78fb7076a13ec3c388950f6e288406b8a1f229a15540b481b294433c5c85d8daf089a38941a386c500962882231c44d2266112c26e87b321760d1c36284450842106c3668ee9143e37cc6a58e271c520ed427d855f148a1e1c2868169112a11dc3db81b308c642dc7084a1fa266112c26e90bb068e1b142228e5916ca0ed427d878d0f0e214444a87d50f6e0a741308a1f016d3ba61a386cd08961ecc85d86c5051e111406980d7009639645108b6589ba36cc6d8855f148a21ec2894a21876a44cc26e844509f61e343c38851112a1f543db829d04c202e450fc169031606cc0ae91028f6742ec20f87b3089a286a3d9d0bb083e1ecc6ba8a1b9f4636a478891811ef11ece3d98e97226610bc85d8445084210742258a1b1c4a36bc7db808d229a1e140b4818b11263ba43d38287023e02d41a28021047d286e1a386cd085a42ec362828f1e32288450d8b651be5286e1478445076a286c1ee875f0e92144450f853508c6127c50e4f19a176108420f8f191a9646147084f19868e1b3422590bb051e11145b283b51e3221ec8a64f19888a10846d8808d0f1a21443ea829d04c221ec05b4b6588962d9478c910502d2453c8c547b3a1761ecc877cd751f4636a47888149232535d685d84491e2a36b47d881492321) (ReplayFast.packedGroup 6 0x6c220dc64f0ba2168431043ad85c20d4a1a3c2870ba608e2137c3b5053903862eb865a81b30d1c137834708a6111c6ed80d9068e11442278447088a03841d6841b030e05ec7e38eed1c4a051c7de441b888a0d1c22380d901c202f452d8451075a02cc00b801f15a645347e081471de10eb606c80e1017a0d1c228844f088e1114210841f083a0eb40b4818702f63f1c7e28eed1c4a090c7de86d10bc633d443343ad81b2038405e834708a2111c22280b7050e111405e80b3016e0984028805314b6107c20e8fcb192a325c7e0824b0da2178c434886d112a21d43e8884709fe1504141831722be044c0ef40e181b20d1c22784470e1e03840b4818702f63bb41218db702860a3c210841d011a44ac3c2437b8ba608ea070c34701b21c3c2278447088a44fc070837d06f633621becd63029e3a8a1bdcea51d4e11145228eab04861b3487e8d62842b1ff43eb40e1888a036489f8347088e1c3c121844f0842107c0708cb31a5234ac10a90f91a4d0856222913f0842107c5228d2f0d9a43da070c34701c20854223870f04861114210837b1b7202343c688510faa1fec14e82610172008420d913886f70d1c07082150e1e090c222841f06f6090c20d4215888e090c2278421042a0df46db4215888e1c3c12184450842291410a8db906fb023486d878c842b090c222841f042a0dee2f1886910da225443a87d10ff20a741308bb501710856223824308421b346de808d0f0e3e3444a877d2021038622280d9227e0d1c223870f0486108420f837b01c232cc69390f91a5503861a380d90e1e111c1218445227e0dec2278421083e0df41a380d90e1e111c1218445227e0dec1d683b1076e0674229844f0842107420d8473191a32446dc8fcd005e440c04684e90f0a1e1c7778893112a13ec3d3877d01c2085481a4473868e111c20f85e310d6221440690fd081e40c46ce441b888e108423986d1083636e2239c447084236d420dc02f011a1e1c44a877d02410dee1db844f088e11141bd8d29148a34ba1bdc44f088e3a9402083ad07620edc0ce8453089e111c2228421083a106c2b084dd148a3f346de8c9d193243f4017808d0d8a0d6c3c787850f0e1ff444988951f1a204c3d3877d08120fbc02d8477042a144407081571de509be2238e7c8363452c2f14121844640d206cc347088e39f41a3844f088e3a940d8826f068e11442298447088a03647df8e2f1f963c840a683b504860dec0b4818b1dde04842398345050e174c11d823f004202d404990bb0a621dfa239c421083a11ca090c347088e03642298e2f04de06c41bd818b1dde11447e582431e420ed47df814d088a1b3c7e6870b02421dfe649881a8243111c2288fcb08a638bc22282871e2604821bdc44704863c841da8fbf029a0a3c1bd84e90efe0f743798fcd0d9e1ede8978a908eff111c2288fcb088a3af21bdc445088e114c71784511f9613ec79083b5029a111c777844508a638bc8a381219a56088c210841d05421f443e98895110a1ea43bf8121000640d206cc1b104de0d1c22984470fee376c1bd84470316036409f814d1dd503661bd818b02d2092c223841f0e1e1edc2f1886710d221b4449889510ea1e9c3e887f9076a111c222829d0542098478982191772036467647b7876a092c2228421083a1b343688fc31dd61c2c41e811f0f4e224c3e784450f6d20f6644881b868a0a1c2e9883c8f6f0a74150826104463c4c693437b876a092c2288453088e111420f841d10361edc5f98e2b1c621b442f1886910da225443a87d10ff2211c1bd84ff068a15042a98e330e1614ec21d8c73107b188411f81e703ca168240dc14d1d451ede22283b504961144223841f10361edc22386d11d45206e2229147076a092c20f8fc11a5a1b448a885e28f6f178c43688750ff21eda3fbc81b068d1ede1bd84fb868a118e14385d31be506c61378347089e111c210841f03620df67de8db721f23f120d8c26f068e114c2238421083e06c46a68e2b21f238ba0d8c347088e114c1378463076a1144147844506fa0d1c223826f08a6118c228841f049613ec0b4818b03621b442f1886f10a21e3443d41b1990e320c6da81b11dd513ee1a3844708a209bc27d828f088a0a1c88d47b590b61ed227dc421083e3f0487c8dba88c7108420f8f211e3a43e46c1426f868e113c2238ea50aba09ba1ffc13f1aed09be1a383ff04de111c2298dda84df287c137846288e70dec08f8ffd0fed118e2238ea684df13741378441051e0f742238445083e092c40d83b508c6178c434886d112a21d43e887f909f6062c817844708e51c3e22884471d5111ce1da8441051e11cc691862e88e711cc52444fb851e31cc29d80b70172008c894912719d511ce5478b1088c7111c3668eaa84df114c223841f08c609bc6a68e2f1bea38cc12686cd21e613ea231c44f088e107c6db8fc91f8a093436690f30e1d09be2288453088e0a3c22284dd1cb60ed4137837d991a32446dc824909f61e3442887d5053a098488d8169031606c4777426f876a11442298447083e092c2318169031611cc36685e310ce21a4436886f1126225443a88510f4e1f443fc878d09f60a8414e8bd31aee04fc06cc1ff08a2114c210841d06f60df416c831d0712047406c826e88e736f464e8c9903623bca231c24b076a0a3c2288447088a))) (q (q (ReplayFast.packedGroup 6 0x33d61d18cf4a34b030c80551a382da135c08e44db8ad2143226cc4d909b611fc411c83510454686237849108fe428441d44d38fd62104248887f09a613f207dc0fb0fd621023dcc16901451e5e3dc8796a33f115c0b980a2a33b171c809519b843e40d28ccc03f00b1465e8bd8088a32b174c8095191888646428c9c03b018e02628c8c25b013d463e22180cb04ba02728c6c2450115462e22b8175014d462635c8352a30f061c22e913ea30b03048c1c04b21d7117c87551818ada144a888c45f222145fe01b82450b0a022c8bdd0b507e1172e2e585c98b92196a8bbc1e70b1d45d631486e90bf545b61fe82610b2a186a8b2c287047d457e2be83f0909f2074427501f88a2407a8aed06d0c3513b62768351026d456e20a9150a29f09642fc510b88ae453a859c3fd21663afa41ed123107a442a8aac5cd04b208e28a8c02f043e440c43d910a901b05ec05c44e18dd61b8c270880d0cb51fe68a887f8a02309148089151907a448a8a7c1750145452e221803b018e452612d809a8ffb117c8a345c58ffa17128a0c407225d44e64568074a26710fc37485f4a25f16141f8512b8f0a023a894c3a10d7e1c6a7edc4511fb5449e21484350bf144960598051062d446e2e386250bf1411e22c9046a22b044403a410f88ba14ea084c10f0211444e1d6863f0c9e1ae42c785fca21f37ac0445107880642a280fc585080e407a882c8151011440e2c2841507e144060f583f0a03f0fc42cc8809102a0ff2275c39d075904ae09584eb09da407c11e50fd8cf61bc287dc70b0a691b063608352a1ef3ffc05150ef8cfe122286dc6cb0bcd430606582572176006c04b50bb84ae2a4285cc1f50f8621ac2f0501388b6404a85bc0a521031e64874829aa0a310a404c504f822201f2824c04f00e9411e01f9016a08b0f5406681dea07f188429c84018b2a122c200503189aa047a817c5e32003109427f4fed803608e2441c4e911053fa638587669fc31f944524fdb8b320ff27b5c877103132761e58c9c9e3300bc0444f05807e028a77ac24d22453bbe062827d08be02da76ac03f01493b0621a82389933201436b4bb5811600040524af384ce3afa522c1751102002e00580a28c1317041338608915b0894113831691431e147ff80a488c7117c231486187ca218220dc6470835226e04090b68edf00dc3b748998d2a3f8244ac4471769224e2238af280ff111c03f488d87ca42e2442c3e51931220e22d91009103021486043ef87ca0fba1f9c3e507e50fd61f283f487e30f941f844918d1a124243fc68d1fd91a76343869c89271a3424947018d121c02381c6890e051bf634486fc8dff1a2437f440187ce1002091c0850245047e042811e87f30f9c1fc43fd87ce0ff208ec0850239029e04180a68147020c05143fb87ce0fea43ac3811fb502260408088811b0204046408f8102023a439c82110e9216e22f90469043111c8c6480788b629123d2c8070f491ff644688208fcb22343f247c78ffa1f1a3cdc7fd0f35207644a881c8f8322543e0483f90b620fa41ac85b10691ebe42d87ae903f226c40f4865913622623f7c89b0fdd1ec645087b090a32144456485f910a217a40bc885102d1f9e44987e6802b224c00a4863912621ca426c893109918ee441863a9047220431d482190fe18ea2e2c8650b89207e43185c4884f2084213481d903e109a3f4c823084d1f9e40e842685f31fa417c47e58fce0be23b6c7e505f100563b6801498930f9420a85810066312275fc45301064002103c693040d3aee348905090731d2441c4e258d2241226bcc32b209d08ce34982329ae7105481847138d221c4a537c32714dd1c6e348871a8e2b1a4438a47198d221c622d0c6930b41169634985a48b3b1a4c2ce459f8d26167a2d1c6930b45126e34a849a8513117c144464d8c9a44526b7c74d21492e463438b909a5711dc287487b90161df2270c4e110f5348e21484330a1d33d613c831690ef214443b4ced88be443a675c5830bcd321e0658441190d32761e8804e993300dc1298f1899231ae411e4c8f82d20762027c04d009d3236065844102b6321e12b809c976b02045da4bd3818e2f4a027c04f062d320e17c87e7111a1f2c1354c7388b613742b0853698930fc45f9d0450bc12f4e220815b177300ec04c4b05880a00dc5828468976b00bc5da47838ffa1e0a5dacb0500fd2c1e0ab86f6960b209c3c3808895e7102c234407f881a11a203ec07d002e01fa548c5d304ee08e2547c6d109fd287e020910a90fb0be431d887d0fc90a260298289016921ee26f865a90eb463c22784511f8d0ffe43a814907fd21d66c181431d7d1fae17c88070fd521be3b3916d0ed11ea644a87a890db21b40a3814d1d7d21b678e813f1dd517562ea917a90d30c5c029827f017121168408844908f211c6be8d730282365a423c847027a052c76a48479e0a051475d483d8efa1e1e44a8786903731246258316901b0fa421e47fb9eca1b2c7b547f9805e04823fbc2e11fd11f5e4d789bb0e4a26da3eac84710ea203a3e9c7d31b7e051c6bd47d38286053c77a47a78d7a1c5a3c7c6d10bc51dfe01791128e1f2c145798725160d174681b829c89f70a0c18b435385c20e7c1a944218842052409f814d1af111ce1438fe6884310840a781471add10866c281431d8106c620f841d0da2) (ReplayFast.packedGroup 6 0x2294380516d88224a7495b5113808e3ffc40a916d01493fb605f82751fda026c00b801b1d8202d27f6c275085210bc7f691d484e7173404d801b047208f41399112a61b0ed4150530b89aa050408e4a8f829a151c2688a8ea61300cc20983eea60f3c4c8a3d14724f54a1601b83eea4ef20547ff804724ee028c2459284a2a3105401f91508bd310fc21d85e90a294c1602083fca5fb4bf47545303849a022a980c41f04a61782695c13b1a554bfe8029252a21f13fc887884aa5fb111c74f44fd89fa023297dc31f0201120e072887e820f13cc334848281ff041c17a80fea5f31aa437e52f786421a7290cc15924314bd6036833d022e0c44118411780da0cf408b52bb888e4aea91fc03f089a016484c923ea2cf0b0c8b352f3849e022a907d20f00b14bc6417846aa5df226426252ed88de11fa43ec2b1047115ce2b9887ca5d70ce41ed52e9a13220a423652e78826119a972c44d25b94b8e15e83dca20700e488152e188a649da96fc787104e4b762088468a5b705d478252d9849e023a96bc44102b6027296ac6630d394b4e29683a70e314b462c285831c31481e343832d01ba1f9279ac03f240e016a6cccf351b31468628e91a0a59f1fdc31052cda1b2119a965c41300660162964c03701154b1e22680a4a58b4b0c5db841518b94b0e208841717614b0606c846885030a041428316a57f086c57b4f35849a3cd295ec82508d129167fe8fff08ae291295dc7872573209c23452b78b0210441f852b58c4648ea845c32d2115406e1f8901b03f54ace34784c890f721ec81a5197806e465a077c0ef00554ac612f82389e6b09141278f349b33091c1218d98a55f146c43f52ada1862152955c58315c94aa620892a7880e3a5a952c40b1d114a8e28d925ea5434a849518d0f080e346a951c415081e3de2950c4110816105c686529f889a11a294ed0d908d14a6e7398e9122fe35a294cc66b06ee0ba436e877711394a5e2238468a52b11346ff5293887610cc948c6930d22185a947c031251b00fc02d528b882e00fc91e476f87ca1dba8f8c29d01b243a48f84b5b8b022e8c5ad836116a13fee7fd8880a513006400b80f6a50f170422587e6a1ef00fc87b8784a50b05a429b44fda05613f2941c4d108922072940c7890f0e410c41383ef08ce11dc2a085108a2f011c1fe45118a2210b428b527f827a09340464351869a0d4438a40f181e2039c03b527d806e484293dc07700f208148d751c58076471293cc6fb0a4943ce879808ea4ef011c1fd4c8f8a82323a93ac25b24e7173411e527188be44fa3eac7d50a0149be869846aa4db10148fe5139819a44e2935c04107f549a686c83eea4cf00dc044526580ee01e407388aca0a300ec8288f12a38b110c8e245ff88be3c4a2fbc5f7085e17fa931c60f0b494986102822a90bb1e9442e525f81be0c7c080879d0f3e414c83484910c6e0ba2104c02b21ea082418b525d81ba069408246b58d6a1adc21e525b87221bfa145c28b030a02da92cc40508cd495e220815b0a1d3fe601a85831ff1495635486fea4a719a4192925186d60ba2927c73b074a184c75d508b8cc60404845869ca49b1c8c925c38707854926306871897070e141e14b7d81ba04025bcc12506a52b9e5bc8aeb15ce169c5724b7996fa16d42d78b7896fb2e0c2d58b7ca48f0e14922c72d064e1a74921d0910785490620f923f905211a291ec44d08d220bc052523b8b8e17ea8b4c4d122d148e6065809ca46f137422d843ca3df00d48f75235806a094c0455233889611a2918c5831fed109e1f38426a45f20bc75f522d8a861192915c041244e3f6a914c5bb0ee22062913c815104a01fa912c54f08c9488e2df86c50bf548260aa9208a4431f9c43385e2a43f03140c381dea3e713748f9521d887617e290dc1572433138c28750fb8abe43ea90bc485090e172a90ad21321a647f2909c02f2423052c044520fa3f2119a906c15b231d482e089810b062d48260bf81d8a1f7116c87d5207a1ee1dea2e4c5ff0bf21ad42e4520588ba061c0595203a1ee2092417c79b105d48063f38824a3ff20947ff8f04a3fb154423347c78f8e21c2213cfdb0b82109a8fdc0312336224c8fcc783105d479e8f383fca3ef11948fac817105145762e3862504fa117c144915d0bf147ce22e8536a3e320b42344ff98bc23fe404551ef912647b6869808aa3d7135440e51e9830e3bba087c187021d479e2d59034a3cb3ffc3e747bb87ca1eea8f1cfff239947862748198a2cb174c8b251df87e2204440987c50f0607d48eec00d00b5476e35c83aca3b3091c8ec5149888645228ecc5c10fd246da8ebd01b03e9475605f825723a933d667a818d831a02ca8eac275013602d421780210471474e2bb865a8baf139c2eb47e98a7a1fa28e8c7eb11212b662cc8ad8a39f00e42c383f4a39b011c22980a2884f205c2135147a28e0e8c78951cb84ce029a8ddc03b2375405e22c9016a393099c75f8795102e3f6a1d0c6bf07421c528e3c45d0316451a8e2c0c92387097404d51c18ef646fe40a8fda8baf175c21e51bd84ae027a8ddc0c92373095c04d47ab902e1eaa8dbc587236146d62ae850ca36710fc2fc51b18b8217828d2c04b234946be08a810d062d46b626e902299eb02cc67a80b4a35745ec04751a9824a08fa8d3c93d0b6a272227dc27f09f5)) (q (ReplayFast.packedGroup 6 0x454e22e9152a863410c41492c0a85f00e4897542da1ea086c45b542b809611caa14c893284f43648a0541fa83e35a26c9d3811b255096073831684df092c137541fa83e363ca11c447284300e48b6541f96ca4902096c0b5086210d422e802b047e02c4076c0ed0259065e0cb92f6a483409c01c8587048e410c9208bf2a35317045f94c6f8a661d925b2cb650822101c6374b6596ca41462088d1a96cb1044a07804b080600ec05d807716ca0cf4a0e9051062208aa828c04b080600ec05d807716ca0cf49839051086a117427d80b104560c2c0f291a90329503e208940ea26f44dc091541d880e31b2a0dc5871191505e1de941721b514fe29f84a90a7548862e09220a833505c2f340a9803e11040ac86f70152026299cc441267147661f291d8a82f0a84a0ad0cd0fa1504e3f7876ca7d302149f4541187320f5a096c39f025a065268dc407082a346aa07c4071b514c1e02580bb00764c1aa06c3bd054121160a68547151e2114510540b8292396aa04c433085214542588512a77b012c9de418da056023a028c0510319501e0a493faa80b10644e3540388322302a00c42d087617ea9ffc27b016d4ff60bd81348bd310fc2fb85e90bf94fee72e814f1ca942d604790b507dd4fe6062827b030a02c2677c4d509a233ba9fbc5430a9e34f29fac03723db47b4234514f8b9a453a9f9c52d0a6613229f8c43f0bea10ec28653b988524ee29f7c44b08c94fb6223804123cd4fae9d79380a7d3135c3f353e789aa13447764cf588ba012c0618cf4a7cb173413a823aa7c70b941708136a7c3101423453df880a4a5a9eec23d09d608e2989c54b26254f6e86c846ca7b310b421d85fca7af209c98a53d5a4de02229e9c45d030e02da9e8c45d01714f3e21484350bf9449631f864f0b1d438e8719124a79b1a540798316a7970b3c1688337045d4f262e6917704794f1e33c858ea78b1bec53253c387e24f0686c922ca77f16149d453bd818602d28ebc03923ad4c6e060931aa1e70954879412b887604aa9b6c66726d92ed62268bb4a0c7068c83148058e5a2012987c457261d49b6223926c96fb0c7c5be52478cbe491a915c41724553fe61298ff8a03f00e480f50f9810243e29a1c56726854eee19f9260a28300e48a0461f8732187a569c0bd15a54d6e1c3935a8a2f114c28b5351871a4d42145c45f0515220e0bf888297e72fcc1f842ed8cfa0bb29dcc4350bf54ede1f890d9253d4ed620893b3a75e11a29d8c4071fb54ebe86c83f0a75b138c0ab8512a75715ac28753a3872e0a329b2c44d22d92ffe01b8bff049e4d949d153a988220fc49d3d0d924654e962089232a74700dc16d82d70b0a093c0fc53a18d0216229cfc411245a209c405912ea50b153c2354d2ba50a34ac933489b87ca226a9cec04125954e6e223840d26094e6612391b6a36b13748da539788964b348a051c9808e4722854c04b018242a2430c59910c14e56130922ea28f16645ce5051809600ec04c90510852451a9c9c02904714e462029026812f00ec12b80c9012d4e3e099843301654e3621f850ea45b112491651b38b9a46ca8b0c3e922c14e2e126888ca71302fc67653878062086402d538587ce134422787e6a70714b438b4427881e109a9c0c54b08d94dfe20b8466a663173411c5219843e4cc28ffc44d23fe47f2360c441243104be09786c0a3af475c1f8537d848208e29bdc44d23f94de62058fdaa6ef103c7ed53758096030c67652eb88360eb230fc1bd25d5186630f84350c314dce24c8536908f1ab436b44218842211a9b8c51d09054dbe34182eca6db0dbc2ee86d4a6d70cb496a53698cbe1a729b3c0f30335418e06e832520c62e0a9b2c7c50f1a022a9b1c7ed0fb14d8633582e8900b0c9c32f835b0d5a0f0c40286d4a6bf19f417752f78cca4bda9aec3a50e314d6e39193598d521c029abc183031244e287bc44d21ee3c629aac82f2315491632f9244a6a71e8407f53518d621c029a7c33120b94d3694b90d301194d2e2be91968087010c02287e4866b0cd433b82eea227114c88953498d06421a9a3c8c70055434619d874521a12b4e0bd815515a6026400f8429016549ee1d1927aa68b0a8481b808ca6871c340c4853a90a719cc352479b8f36214a9a0c33d062d479605391e505394cfe88e829ca67b0edc3678734a6770a1c2ff522fa45e224a7b3c29b06460a726d1cf670492368a99cc159013d4cde124814f0119463601a918ca66b1fdc29c533384864c32840d04704ce420295ecfff25794b6e22b92daa66300c498e532f8aa211aa52dc4390c41016e020840d00b601fa199c45d030e296a175c33305d54cb6066904ea657011c7ed5329885e08f278bcf1709fd4c9e21c802aa40348042324fed84ae3fb2992c04302de028a991c03f005e11a4413882510521e1c7ff90991e32028c02c813b02d203e40ed519b8062466a990c45126094c7e2bb859ca63b105c8e0c44d007e11a402dd1f900b5287e206807f23f2287a81ac041081e470481a531b8096089c11290e301614c66220815917714c5e19882ea9d7b116c75e53158a864c4e224846aa623112c2248f96a43b10b490e50f38da2170487947eb85b20e2c3f5530f82e63cd28f3c033104e2094414880b102a42648f383f0a56f112c235527788a649da94ec5c7087e48dc3d3843ca3ab) (ReplayFast.packedGroup 6 0x55e0ab84e327f93f6611190348edf1604203876e8247048c7ec5137880e3e92896c24d2259048e091824d1e6e44b6953888ca1af138c09c503989324a227eccea71e6f104479b4fb78cf216427d8c701255a155a7b8d03926053d862c291d69ebf410ca174f5b88d23d5e413878723193cde0918f37110a39ca7a5c03722d93cde091938b0246021c94d4d398aaa11b261fc2e105c644d25f9d2df01151eee95d808a89f701b4267447b8a96435a091c12309f611ec2018bf30f76346a569cf5b15a513ee091847b17e602f479b8c3f09f634e400b8f5b01663b2422f90270b0e091c77888111e2714f48d84d3989f611ec5f9812315a6392227dc47b17e602f461f8f370246021469c8017240a02c4059845f1eae13ec7a584d51e2513ee05e856b02b60764a1a81130216325464b84fa9a73021423d8bf31e6e048c1f2912d1a723d2c26a8f5f1cfa0364368824b24423aa27afc3e51ea63d14813900710113d2e7e094351e9934e623d8bf3017a30fc22f914c987f11ec0918c3f02f6392261fcc3f08f6061c79b81231a723d2c7abc3e51ead3d2ea1a8ea89a73005c23d8d3917e530fe23d81871e6e2fcc09183e5225a30fc7518f4b1eaf3d3c7a984551ebd3d2e26a8085030e3c4e7528ea908aa476261fcf3708f62fcc09182871e263d2c26a8169017a117c05a8021187e39b2789c28708be3c4c66c4f4ba25a3a8a79bc1231d4d3b2e82191029a0711740c380b8987f409c1238219287620240088ffd226d2fce0918d6290f700cc6b9822310f5048e2088122909321242f347bb807642a2091c47b289a048c01980bd07ca50f47a58f57187e005c7ad920517e6112479b87bb0b8239d23ddc03317e611241f287bb28ae340a3ddc0330f764b5a5f9c3e51eba3b3481385870b8220245f9941f04824b5c7aa4c3f9eae3d2ca1e83e515a644b461f851908923b2c79bcf370b8248b4a2a88249e6f13442a18ed11e6e1b440a384ff105740a4415922c9d970f947ac8ecb1ebf17049f48d039012409a620c63f27b930fe8968f571e9650f401980bd1ebe30fc2e08e710f7651a261fcc3f18823d7479b845d030e1594902805127a61b4402984fb0226340c3178f610de6153c5cb4f5fa25a3d547ac94690b821eee12087ba9eaf49047a5ce73287a02f47a58017240a3d5c224944508d13d6e00b8019017a05ec0aa938e9eaf511c7ec4f4b9e96112423493ed1d393d2ea1e80331d6a02f40c38565240a4f4ca348fb7007a0984120846923e220a41d581df21323dc2690d0270b0e0944a364d038ade458a529cee908c9048e23d944d0246340c52980bd2871347e2c083e114b9340e5298d031ebe461c5e98f5b1eae150c9f794271e95294e8c18cd08247048c5298d1f28e2461c01d8bd315a634848ee94351f5934864108fa928de3b9a68fccdf230e2f4c7d894631f55294e09180bd14a6460c14390eb27a6005c68f912d204e4f0468e4a53a3063482091ca53024650f4a38d43519c151a605e809b08522b4c0c38565240a008404d842d085e14ec11e86bf27b950f605e845f05160a2414390eb016e00840bd92eba26a1fdc9754f778d2a1a4429c4123817a012c8c3811100762f4c56980750426460c31682331eee048c8eed43d24593be612591dc8247048ca1a8ef88247111c04284d723b2135c22385851eea409c01c8247287620444049043001a004429e87c51ffa205441483fb0bce07ec232851d06c2048a7bbd469286a3ddaa37c4d5010a47647bbcf77204e161c123946d8da25102a34cfd30b0216641f08b9c9a7302f48754a539a7202f4a34841928da18b4529546da8de51b4699546f817a44b400b90eaa8d3460c316804b017a044401d8075230608cc5e9946928db509c916546b90164502a34cfd50b3251aaa33c0bd28cd34e605e94690c5a51b469c84191a7e48142cc80530b462e02a36c0bd0096461c088803b1fb201d42cc823328d70f842c28b9ca8d302f48c18d3928cf0a1c9e95183817a460aa26c411289a356a2ddc5990b7551962a7846ca8c748b4a30c827101650ba75dc73f1d75517e0bd8b06a8bb4614316545b9dd2179a960c39707b1454e1f0858114792d9634784cc88f72d948a992c108f5477636885e688f711ec7365097876e3c92288c6c50a211db684b876c88f7336423d8ea6a00f170422887e688f700cc8138587048e086440991d70f06477223cc47b08f2401aa2cc39b0e314b068a98b652581515e7aa93e91d95515673893e91c81514e9c08f54a5835154a2992c12896111c7355455a582514ca118cfaa8a74b04739544f889245b2960d44f288a4b02a21d4430ef913666088c0d09b2392aa28c24b2619507e042941ea89f490466f411f82d2047a411c46f10464bb2817c24b0da20534817544da48235a2a25c03322d95126019844b22d9511e9199445904e510e4059102a3cf479c03f543d904e202c8135153a88650f48a98d62a887454c753541f89aa4a1a8a9d41f287a454aa1ac5c128695106408943f8a7a179aa1ed33b017650e2a1dc58723ad50e61f0862d0b022972a1bd2cd204d46a62c391a881b7036c01554358072161c1238bf2a86712fc25c850ca863297499d862ca2a7507c5b291529f6f112c2238fb6a2a73984a1790431052454c9c088931f61454ea1790431052454ca1892331ebd)))) (q (q (q (ReplayFast.packedGroup 6 0x2c6682183f4846708cc8e28ac180d2503a26fc5510a86361a119d1a50072137c8e2806926ea11746b58d63158208cc2a193971ac12b0601c8d871b7e36b42a89396846700e46c282331b55137e13a937522aa163458c804b018602c412c93e50036078c8d2845d15820494a0484df0dd20b2c30f807495830e7c0ca80e700ea084c8eb857d279e1b8c1d64647a85e410c414938089bf084c7b04485889611246e343d188ca0f449c085551b910f466c5817d1b0d08ce2a5939681c32c9456085af165101a658d804b00d24fe48c392a9110a00dc061937502220384119824104ea2874058801b05c6060489c8c93195631ec6538ca30a864e5a119c0e116364aa44428037285e204c6f593f7011d0386034811100964fe406180e1048228748d28275004a006c0f284350162517c03a823b0302089c11940e180d215ac0888b1b00964fe48c392a901864dd48d28275085210cc21a80b122c63bac0c080e103c2142c1e88f130c560b4a1e8c04b018602c408893f9044e089498d93cd2565038621a8eeb085215ac1e883d5036e137c6698487090a191c35c905f03ca038258dc0690222012c9fc80c304ea173412c915501623bac11d801b030205ec1d686472271137e2b583d1036e418428784c909be126a52ac1110ade411240dc643210917a62b58b9888f741f40a1814f1c950fbe01b8787101602241f883ef027617a2078c5690dd21d9a057c433015e04e2035c8770c0901a6061804b2552221413a91a5086a117405880690482287400d81e500d6084c01b9375288a03c42c293bf27d63ada078c0370b0a398c4308e5880d7090411d839f1dd60b3c16580750672039c18b861f0c52093c627406984ea012c06180f1255201a4109806b025a078c7b04069a34a09d422e844501864aa4442804b00d201d400d915508f501a60788275234a012c06180b108ba11149548885097201a425f812d03ca206c1cc82cb04b211ea40dc11501ce00dc40d808f1ebe1e2240dc13b1a46206a50ed1a504ea3b02078c0f10096030c13a80b102f606048d2843527f242a4996801b044e089411f8233a0be0eb2078c27525524dd40788a1d0466030c02580b5086a3bac932863d0c921a3c2c78a5114aa169c5274b198186012c05a843504b23bac9328b1b0c7a1924347858f163a169c58c4a1d81e2012c061807900364552078c04b018602d422e8435088a02c4954888508f6090411c823b00360e7c0788195024a515c50e447b9d4e398423d8eb4a4cb012c06180b104b24f94998839f00364992a03ce59027a391a82fc64720bd3dbe937808a99a710cc2148d231ede144a40dd3fb280e052c40d4ccf99a6333aa36cb87170216bc5745469a3c204daa31c5952065407e023901ea8af3984a2ac1491d054c2e9858885285e410c414929f1d4d511e0ba8eb4a61722146f0400b82d6002c9855445849e39f292cc3f107de17a62be84770bd108362239258841308241068316a69710fc2fb94012696144a325c0370c954fde741814f1d5d419664893dc9dab0ca401f8ed5014607fc8324d37a7ee34c42a48d36a87f09642fd418d806e053c0c6943aa83f4bb406f941ea87b1e94080543b8d9e45a2a1cc16d1bd92fbe5f68bef0cb50b5612c82d4a86b112c71c542785760abc11c506581ba0e3c832541f906604029a5c13b26954f6e9ed83f08c97192c8a753bd9ffe4ef2a0ec26104260b3293cc45909ae05d493c540b873618729fec1491ba94fb6a058e7ca067174c81953bd84c2029a93ed37b21a649f2669c14919a5457e13b91349e071c2c13b8f028c97192c4134b67a1861c02325c80b22bd01f603e80c5110a100c5b38d1b00964fe40588181243e044499688ad0d2a18f4325868f099613342b58488a43f1044a0e50e3882a101c6924f1387aa031402580b1030205ec9de843527f24dd488a801b047e0d4c323864f1e2616741084f139dd60c5c084807500361a8c11f834306a618fc1784eeb85c20b8c11f4d2d829e050c7754b6784ea01f250dc0c527a609ec2b281871eee4814029845d2416438c1e8921e910320b491947c3818a09d49e9417d8a92119203ec17d23ba3aac9e08b67042647742c0807d04a600dc50d80cd022239f4440886b10e21f0c6f581f5011e078c09d814f1d462a442b582b703c122064408e7c96cf221420193c1265a286e8ee8cd880fb47747548f1323ba39f40be888504a6286c20185d9006e17042c08d2d19b2044431583e100fa178415b822710e22d9c6f5808f06d20dc45a8935f17454fa6a1f878c9437104c50d8ea89e27094c0be85d90c560f842c08b269a5b03340458d2d1e261e329e0c41511094e3e0a78eb2a5bf1b3453152bb8b0e510481352698932060c29c48818d9a179a0bec253110a346c9348403019a0f5401b85810822101c2b7811100fa07848228213044a089c09d808f0f1a1e143c487c51ffa410c1fa8477098e50740fa93cd002206240be8fa111023b8a94dc68f0d221da2944c44d23d9346e8ee8d1b1109286e2e08a1aa4d347746ed52218b8231228f8c03726c947762088884a3b3204c6f592c8a30749a423450f3829e43ca695c787101634aa853c487214d458e01b850d0a2611dc09d90b48bab1a24345860481c308fc2ea80e0a29b112c8f650dd8fee118a79bc20521b9048e79b81231cd9) (ReplayFast.packedGroup 6 0xec147830505f6012c05d88a121e9246e32b864500c628c42c8828f02460c1417d8a2907ae50a417082df18f2311c2c383b516922d4c48d8a469463018c6158c33144f101492048a187ae310c1da88be8cb31964031828f146a28a232cc06314821964147830505f60f5c18382290482096c513822305c20b7c5188a3306aa2282513cc43189a104c9204659851e0c1417d83d7060e08a432b864505be2eac5d78243076a28ec32c8a27148e17cc2c84a4180c60a3c06a8a35944a018c1478123180528be1da890294530c1c18282e305c208dc11e85d3051906860d081a5033e2a2a0d0ca710342299a513c2e105be290452183611495289617182e124e9246e1af80911519228617082df157a29e40488a348cb328d40f68a408a033ffc412889282bb1094280406397fa195c32986450cb2362c5fd8bd900c62fd45f78065104e202c9c88bea80cb195c32c86450ca6224c5f74063889a0574450816b027a018c12082e305c200d40448785277a08da031c15d114204f40468a29089a05ac3c28fff014600f43c38827060a0c2408c81911236018c0328a25057628ba031c6570c8a164416f8063144e28b40f68a2280c7195c322859105be018c5568aa903da2a8a031c91b00c60b0415e8a6908d606bc55a491b85c60b9448d8ab1058224bc0154ab1916a43d248dc91b21e928a6450816b02ba04f43c28fff239a43dc5d948a1914228a4023815d089a2ac43c28fff1752028a558cab1011a04ec7ed4ba982ba28a4632840526152abe2268fdb027602343c287871ffe209c051919f02d22abc9978c9e914328a4023815d089a0b8c170824104a6308c7ed813b046e00d413088a101112ac691a8c22955f0b8417290d69453057463c8c55243e22120aec6570c8a05745df8aaf14522ea4064803b156200f402390f518f21644a0d8c5495633ffc22682e105ca028c8cf8169156230748ab8c74956311347ff80a302d22f6c6118ab1104e202c9c88c1a97b70b841728139085a46ea5d4ca29089a2f6c600803f175130067ff82e305c20b9405180a502d209848ac813897b7057455781611fb62fe2514caaf14512ac66108c1d24da306a557cbbf02ba36245fc4a77888246ea514c825181e1134997415d860a0c2408c819102ba05ac51482e305c20b7c12b823705620ad46008aaf156a0d9c5584a2985c20b7c5148a2718020d7412b8a2482bb0c14184811903222f1c09f8bdb02d6046432b86450b2205745e5858714ed3f8617182e122bd2f667af8bfc978305a417082e5177a2f040b9813909d22f627edc30506120b84172813123c24f8a7b0d1e30f09319617082e502d205ac0b98c1b22ae319264fc2e105ca30848ab8c9e9ebf0b8c170825924e53c4e13091349d83022c725c78920861044a174d8b9c962ff46c58c031d82304c4428bbe9d830b8c58e4e4b9fda2ff213ec27d08be171c312861a9b1701a49614d8982b23622423c66b108d362627193e29b0f02440b34d858822344a004c009001e4a1a691c413110933d62e08ff8995b01a467a8d2319aa01a48ee8cac9a47324c744944919eb01a466c8d6327823a2a669c02f229920668d491b7000246fc43347c78d721bc2035c06b103107e63e381f899273fb46494ccf831602e258ccb190f1117de31485f6995715a4374843f27e2485c2fa45f78dd217da651c04126ed324e60a8069195a324c6514ca788ba46b2649c03500d2333c649808889bf094c047878d0a7a137a651c06919b1324e3c38827081648ca63dc4432385313e3c490432281109e0208451084d2ca60188b28982b00c410f903497bf01049d891051ae52f3e2cc840f043e160c91493209653094c592c08b0f122b0684c919a8c8f19f417843b387663f82034c64700d24dd47494a1d84b24f92430c143006a4b62323cfed0c8e01a46af46478c8e093c0348e788c8f01a46af886100d2191c744486180d23a2a42fc435085245d2323c40b089647b40008605a52e47d47ed45bb881616ea26fc583236112164a881ed12b50f4677491b08597217c41440699fda01a2119cc1518260c5a0c0c411080e3e8a028c45d00a1030e01c93be80d301a49ba8d6b15820b2c11981110096030c13a80b10302469421a8eeb0b0e4fe401c80691652090450e801b00ea44e41098861179d08ce11980691ad10b2e01c823300d20b2c109940f07a236e46d4858710c10f4603482cb281e089c109803907a221dc30243d180d2503c1198647059f4e9c81342cb95822c940348d63046601a402580c326ea121432390271652410c8d2827504820944414842908660b3c1658a1d08ca0f443aa801b09be01e403a94331b2d191e6c486471b892ca601c91a8964b11748d24233846647140349375164a2ca45ef8bdd04ea4c6a594c233164a01a48e2940f042600e413a85cd1dd64c6c43b8bce964b030c0258233222a006c58ec27522a92c6e1f5842b087217ec9e385f8846708cc8d24605979e2f3467a4233807218141098069238a503c9ba82331b7636a443bc58510c108ce1198069238a503c22e84450c522c6a119c2330482449c9dc86790b1e15e450e460584ea01a48e2845d26ea012c06180b102d208cc12082cf0c52503c2228b1d1b0636ec6d48db71b7a50bc2cc86fb0a9a20444048877109a18142128524963b111458dd46107a1)) (q (ReplayFast.packedGroup 6 0x3592573cae7153f2a7c2d485b70b662bf254fca9f0b5a16c457c4a9f95ea16e45cf4a81953e16ac5404131a8d204c25ebc029047d2f262da89489743455c7f18ba0825b13e427b89d480a70794029812c97032e0457d85a915d12e062d585b717012f0612a86d117812f166138bc517ae05345e44c27984e312c0a48c2e984f052c0a78c26a397104493e427980a609e40584da39b46092c1268d94983b08140558c1ca3871fbc3e451bf8816224c8fa92e0a36f174c5fa51a9808e4de28b4c6cb22d145ee0ac9190a1eb011c20590f526f1448e019917b2245469600d90ba8d6300ec05d809a81d3117c025828900ee01e435880e92681464e226880920863ffc40a8829239a4b8428e8466a303419c30c51759cfa45d48c08a471b29460673e9175110a35728bac40b08223d8a81cc27706f54086039833d055e08c264ec6bb0e25089e102828c844b117c810418982224cb41138225193a06240c193cd16ca22b264ed32d022203347bb81df193a0f2c03b9039115907ee38683a30a7507ce2e6823a800b07ec00281f299ff086c10f8cfea2cb135404284268cab195432784ee8bcb40b486685e4a2bf039c2968194a2b341341695157a2ae2bdc2d38afaa2af16d42d78b9c9e1b160c2c28f0ca27f05d479a5139889a002c9bd4b05888e2c12886d1cd105e0832882c551228944060bd913ea1ef011c842452b8fda14aa87ad1f5253d0f461e892b6989b010462650d78876444a02cc0591a561df2859c44d160b02045824c1ba8864a3236ec2a327750cc6198935e8db3081460d43c98db218d436e43c587920bcc1e250a98e823082835c31b20d6492a842d381105e467a83ed19f105e4c4a807c0310432403a822c14b1cfd301621f8c04908f0d844234bab864a2eaa40cc407103140fe0ce8c92a06b06dca08480587022012304c4590c112ece19d8bb28a570e3429540a9802e02a2616c063185940be22d903e8eff02143bf4ebd8d7610f20c5c4e903163af2800c16b2001401e0aa8096a003113401f920325cd3fa628e8e809fb7011c385845b0c3a185c130859521653dae2c18a3c801f115c0418fff0fce003c8cf4f0387ce401a2bdc287031615ea2ddc037080a1eea165c21b1126160c16585ba8017209c00588249dd7100c9964ecb8822518496e4e4b807210442c293da9b9f00ec8c84d8b806244326c4c25b0bf932a67658788993f02fc0914c7984324a3a63ac44d289531a60199099208644049464c3388be30ca632d0650bf93136223840d241d30fe1de8e86986b099c87f4435886a17d2619d0eb0ba60a1c0108023087a02dc0979134985711648e54c29889a45b4000923c984b1b2c3688e86984700d40454607a6563dac2cc85c108a2181a610c613074a1c5260ec3a30519306e1d193cc96c71c845b14b2b85560cdc9604b1196222cac3918b2c963300dc58c808e98270abc9304c0f81764c62602c6e923011ef637487bc980305548c94bfb893613225fac45b0c42186c385863297df44942fa400b8f523ffc0054be982fe2c1a5f2c18b0a752f8e22d8f0297b7159c7f44bd989ca139c21d845b0e16188c95a85f90c2e1b948e94bc78aa24cbc413902d219a40ba2bdc04b27a1082e105857b0b412f0e0b591cc978302343c6878b0a7a40a42f2d0010bc92ed617481510f5e1f7a5d9c75b21552eae0d18b82975309141278f3296a7050c6e740e981ce03a40594b498082111c20991e68d6302d41d180b28a571ac41a445278a56149c21e4abd887e1ba495a4ab584ae48e2558c06318b92abe01a92889553489c9cd4aa387360e543614a8d9466291e01a82531ff2107c8f64a339826291c5468a250ba228cc5e54a8d9ebe30da523cc131ebe291a520c155231d0b9627482e105ca2902545c45b22e12206874888094f3104c919882f208d29c60458787104e4b92534c5c7087e48da533c21b15c9292e725918c948f304c5128a47080a3012523cbfd285245fc5e64a4380d2048a119c307060a0bec1848232948305fc09c4a3b882e409251ac2610ba31734775426f84c230fa032c5b72511018e2e88c1300ca28a41378063051e1744032812319ea31aa519c26121fd09be031828f0ba20194091826f179528a617182e122c90196137806305c60b84514826100ca2ef4133913517b901962e8806314662f945fa824d00ca209c3c3808d24fe04ec7ed8be280cb0194519ca2904c2174403182e305c2099c519824d226a3bac61a85bf146a022c93f8001155e309251ac78d0a7a17842c38c6a94670b8c1709135195128a65fd8063051e28a41208a3317c2113451a8bb5014e1e343c390e9104e0a740d3846a946b1e4c3cc8fff0f0e43a4412808d053a06b42354a3380c60a3c514824104de2f0c5de844d146647941da8bc694672ef40b58bc0946300dc8cb808b02764a022e8c26f00c60b8c17085cd047e09842e890ff178d246e226844b17d20a1c62845d197f609bc2e88149177d1746518844700c62fec1da82e30b9a0b8411f8261123609bc2e88bcb267e4f822e8c91b0ba2018a518c06317f60ed417185cd05c208fc130891b04de2f340a485d18ba2023248dc24111430b8c17092728cb3111c582426f944a1964031891b185231a462a844711422fac63280470146310c3cc90e904de0b8c170826104ce44d463548a19852) (ReplayFast.packedGroup 6 0x517c0bd801f016118ee1db8243053915d633386ab0aea18ea40ed02d103a488c27f4beb84164b3a0c4c56503112f9e22d880921ae2eb2438c24d2362219c4388fff1bd6405c00093028c0b102c302485f84b2217c8114bdd848e399a5edd0650bf5140628091cc97971734221843c977f1d1438a4bbd8d5a0d2a5ddc22326392ebe2268eca975b1014404904324ee20a42a0820c974f048c06a4b9b882600fc6348795258d2df6111908096b70984592c25b2661218e208938a8c1315f489942158886096c358400984ce219c438853d0012218c10a882d0c120a7439492b695cb1b4495d4add88264af256cc03516492b3e2038884959b49ec0594ac78da2443a562c45b0c4645c254fc4f3034a1c847d84a8d89ee0ddc35747e18cc6309c3f0869c94bf0c9c33181a316fa41bc174491b8e62246a51cc33b2155017602e80d6945306b427b8c992499246e19381ad24864b52453c3a3284921be237848090d718d431c847e8fa3037c082470f839a361a07ec5230726309c9ac883f114d03d6192879f10023fcc07e40ef81ea03ba376c0dd034a4bea081c0df02051b5e06f846f092641c408146af8cd20ba43ef8777106a227423f86390dad193664e90a30bf5175622592848b2311342258d528b1701f4601445987aa2f6a171c58f0be901f603e845917f901f6604858b17fa018c03e826f05c651245d342e380c617641378bfd0cae194c32280cb04ae164496b86f52892038417082df16b62eba137cbfd05c60b842ea825704dd17562c58bfd1ebe08cc2e08c030c9a17545e8464d9ff208ca2c5d28f182d11667af8232846f1c2c437422f8b062bda070c0e1048222840708c090466090417182e1045e094401c8237123645b2137d329237508be1288c4281c309bc11780e105c62c74119423188ba15840c3913c845f176413780e100d2162c118862b045e3fb496185c108b222146248ba688b32f2c6698bb0845f09bc07080690d5e3172070c45904de08bc5e8825704de038422c822f17a2032401d82e305c24ca404d422f84de3d7c1198cf50b15038622c858b04de03845e88f5f19ea08ca070c45918ba08c4326826f0cae191418382fb0d5e42ac2c7822f0dda09742c280e08ddb1abc11982310bb218aa357c58b04de18a45db922104651756519806300fa2efa22cc58b1466160c8d8886710d6205482184592352315490f90268b1709bc11886570c8a32540318a330bb21abc5dd80cd0baa0aec2c58f6a8d5f08c464a86af17ba105c54646af846209bc3578fed17ed1abe1189219192917561188c951466018c13785d517ba2f4c6528c7d18a21b446358405257517560318eeb1519174656b870f0e461cb43978b9a8a4300bc7ec445997d620645f6429984ce116485b426f84de0c1c17d822a8087104c8e040098896170443388630baa21c410a8fff04ce182480b80a7053a3d9c1c380090a42010c35791d484df0a6410d826e853308c414c426f846209bc14cc299187509be118826f053328cc2ec862c84df08c43168231192a09bc32685d1114239f413085ef0bda1bb414c87d1153e1d6c56c8c6c8fa31f44405942f18b91bb617082df159a0b8416f835b06d62b12137c2310c5e17645198c9b18760c1417d82e105be22841ec8e7d0bde0edc5638acf06c22b72118cbbd144a08cc7f082fb060e09bc1188bbd0cae19143768bfd0b06086c2c58a388ddb0b8c17086ed175a30ec03180bd25162f9a376c2fb060e08c410d86450cae162c20c8583258a2b92137c26f177a4a0461b86ed14523f845f34a2985c20b8c7898a288ddb4a0411986570ca6191461c8c6d0192189c0318c7f0b162f4c2c18c710dda311c3678a5e945348bc7f08c3a84df2ef4514929f0bb228cc137529fa53e031c031826f98da011c229826ea53f0a3c01d830705f60364115826f007a50b2137c26f17994a5e46b8be18e4e234a514ca2917c12f3610d90b6977b4a3c514929717a22ef4137922f17994a2e789928aa52f09bc87f528f94523f8417182e118762f9c61c8f13245d4a062ec8625146630ea61bc069186d49fe2d68a00986f290c61b4ee9805e47b2288cee908d50fd63c683f50a7a11dc28885e6a4fb14cc1d380f30e2e194424d5275871e03743f15273882648fa932c54f0aa63c2291cc61b0e2942f61f5858e87eb00dc85e83f4a4530fa421585130911489e361916087130e241a4521787361d141ef520f9cae050472252038b063e428f3c0d71486034a8f2c399072e3ca28f1c1231e81439601d90e480bb034c02e80b8a3c30acc8aa51d788923b2a8e9c42b087217f28abc41327e93ec6354851f07263ec21a5c38b06953f8e28f839326b11cde39b8556953724340154a81920a00aa53fca7d15022a6a53eca9714fa169c53f4a978b5e16d454b4a5b8862296a794c04b01613bde86193509d87151c2a18efc9aaf227c9a84c4b98963a0c0a681471d85312e7418f29027e3bda617ce7d028e39223e9c429085a14ea138c7d31d0106f67438e810a9239f20cac1bd073206520f2c27103ca4c9c11f4af5885610dc287447b88f62bd46ae43ff87fe39f2613c52309052f2634786910ec12e965d287fb1d052e9636786cd1f212bf657e946d0b5a16e457d4b9f8bd6162257ed46d174a16c457f41318262064257ccbc9141d2bd623d8d57028e))) (q (q (ReplayFast.packedGroup 6 0xf741da89b496eb0a8c78d84051e1d0a8e1518e9516ea2ecc5c28bdf017a031c7198e291692332a5efc2a31d2a2dd45d98b851b7a36cc6aa80c1169232d25d9d0e3018e36f42028db2970b2e1473b82a31766031c20c822d043624f25d9cb751d2a2ebc6de4b8d8432010a5c2cb751d2a0a8c06580cd018a32d46aa8b7f80662ce25bace9505462dd45bf80cd170a45446924b85970a0a8c5bf80cd16ea3a548a88d2e96ff3aac5bf8b8596ea3a5421b842b21662e1409d84771d0e4eac9c74b85880a114c01b918296ff2dd47d3844d1d2a00dc2088a7323d92dd67508e9505462dfc0608b751cee404412285bb1a5d2dfe74a94291c652dd674a82a3019a03146658e2910ef01048ad42a390ee3e345bf940310ee3e0c5ba8e7700d238740238f8d16fe2e146d38605148e3e741518f9a970b2dd473b842b237521de5ba8e77085600748dc88771d562dfc5c2942e96e70aec54848779d562dfc5ba8e77003a008c01b8b8d16e64454034821310ee2eae2268037173b16149d948779c7a21dc7144b8d9d562dfc5ba8e77004644449858b73054710c421c862507d600740119115040e0a8a5c2cdb316ea39dc0118809102a2e146aa806919da32d46518dcc970b3aac5bf8db3086e10c48c98bad1b910a8e30d82a316352e0673b842b003a46e25bfcb7f21c63e0c2068d1896ff0074011910696eb2d7c5ba4b77a542500a5baceab1d2a0a3c4688633003a50a48a48db296bf2d7c7c68f831eae224a5b9d0e328052d7e5258c491f4d2d5e6d98cb51b9a2f7c6e54b4d9206264c1b289b89673087c20a8c1a963f037c196909d0d39288613b92ea8f2f113c023817301461e5c510417d889205f23f1cd5f215e3a3206dc7e301b605240a68d6495df28cc6044ab7862a066254ac68f0989225668988951ef929ce74382491ced18d631a8700939f2e045bd8af70b622e724e6c27517d9229e126829904ce00047b8489d8bde1d34379433d867a229a435c6b30ce21ce4377484f8a36430c829935905ee4aba419c337058a43223f1d3fb1ab11f6635c86f48f8f0d641b48b448db719cc2c446af92ee1cb44ba46418cbe491434e82f72119036e06d904519a6365a06dd3fb1af9013602680da89d313a422e8be482030da417487df20d21dd44008ff30201187e06e83850fc512062378103106612022bac65f0e561a72249c31f0cd60ddc83943c98ea228e21a0c10717662e2a10bc0df25f5041e3398b7f0cee2d3433a8b730ce22e3434f8341042e2d7c083837506c22c7c5ab83951fb207b457742178cee2d341a08a73063e19d45b9869f05ae19cc5bf8671171a085c1b592530fb21f7c3bb9053106a124c2538b7709e61cbc35743418cea2dcc1a08ab70ce22e342608b7709e612bc5ba865d216e46821a0c69f0682187c5af43418cea2dcc1a08671171a19dc5a6865d063649421a0c4af16ea11bc3388b8d09822ddc279865d0fbe1ddc41a889d08fa1a7c3398b7f0cee2d343388b8d0c3e2d7c1b583410b020f22083d081167219dc5a682d70ce62dfc5c6866914e60c7c17487d90fbe1ddc8298775106a22743208493094e2ddc279810710d6160436d449394e619a423b89cd139e2dd4263868d08de037c43f849325da15042ba844f09a2213c29246418cee2d3418f82d70c8236043768b8516ee129c5ba868d24ea07f42d04217a0ea2d3418f82d7216e0e140d190cb16e619d425984a10d4a2ddc5ba8aef0d1a14743e38b8d06d61cbc5d590631006085c3f247c7a4be0da41aa8a9516ae142c3e350cba0ea2d3418f866f25f61e7c83482e924a60d9c1aa8b8d163e2d5c33890a521be2bbc2f981ed16fd42de06e80e514e612bc5ba5081867628e4320867321022bbc1559260a1032dfc2d58b8b24c62e121a0c341098241845bb872f171941c60dc80ab01a541be3a99094a047024406950098a162b7a7f0c12523113f6619b82b707b13ec60e3916a9edf0cdc15b83d682bf057c98381909ed70cbc1eb4f678ce62eca7afc68d05f220fc24a4ef38a8a150c7794177823605da308c11b0c213bde80293609b031a2c10192749aeb07448044cc180e208b235ec88b25ed184606e81768be30b241cd87491aea42fc97181c11dee18c435e86130c2217c46604d7585920e6c3a48839217e4b8c0e090d11b021c5c77b8c210e2a17c42f78d7522fa17b4306825b1e2711ec53f4d8185921d2431945f1812617c46c04ef78d7e419c3fb8715226213a4013860b0be218ca775d0c52821083e30b820f0c39334e0a68d5c994b00d49794c9b841616841f5802a80171134005846a832b039c0ca4c99876a05249a24b179dee2152589cb13162d31f626390cb09992d9634a8b648a23153c28890da98e34d5498a484989aa051c128884909fd229e10288a698d711347b74b33a4de4632598c21b10ed01ae2cc806b19452cbe312923a962b13d45da48478e5613cc4234b13965e2c5438f8b12965f1c9c3918b2e962f2ccc58b872d166131a61ca8397047d314621c842b005208e4158839707ba0f5c62382ff256a0a32624c40722fd311e36f86e522c130ee21285de9873104c01991de986f096c2e6845f050e4cc411d8021005202e40978bca982f111c20691fc9807110404f40eb81d6126a0bbc38b218e05dc3dac7b50fe92ff61cc819897ef0e0c9224bed818a) (ReplayFast.packedGroup 6 0x16a44bf81f111ca04442608b5f138107c612080551d123a2c71d81f1088e47b42ff8d5e9ccb26f42d489d69c7b1a9433a865d20ea08b402a8023086201c403980b5116222ec4618e3b863e3a247458dd7090246fa671c98713ae23b44f2831f09010c7665a8ce30bde38ec2d585af0b62280c50089c320ea12dc4c389d7063a19ac20c84ab098601544f2848111d938ee4a285a90b4e24f44a584b71c4b24fc4a68437085612f4286894309e63a32671ccb519c638944a285a7129641d40f789389c4b16ac2d78a0120ea38760f4898699c7256c2d58936996b338c6d38bad0bda16546718da719a617ac1f5858f224a1974340867f196a16bc6e6c1e9131932d62ca82a3129a252c63d893f0e3e1cac2d6869b129e250c65a839b0e2e14a420c806f1282015424088dc9b9716bc2d889c89b2f13cc4854d7d80e21062671cce310a617ac2f68351054610e4014822d1b2e3ce46be82130b2a10e4215801d086218841308c13207a0cdc6cd809b018e01c47838d3d077a16b44db4d9786a208b467188530bd617b42ca82a3087210ac00e84311b2e18845958b131752026c0388d3d0b5a102c70e8e7c97532ea46ca82431b19365e21c80291afb184c11c4d3d9392272c38f89d099c70d4431846af8d5e259a1a8c0291a7a35f46cb8d3d06a217ac2f683eb19c616741518da71b9a31ec6698dcb0b5e387263dcc7b1299387650a836f136d2eb65d688b69b9b00a48f04dcb9ec616647b44d979a7a0d442f583eb19c616740148d9722a9372620c84bf00e9369e1f58d649b2f0a8c1f582b318363596339858e86a334f41f58ce30b3a0a8c21c80291aca27f46cb91d320ca08e411e8351055e0acc506894713661ca439385b713e6282425e89c49b2f0afc15d85ef1366251c60d8a0b0b6e1cbc4e284bd13e535f615791549acb10e42158d6504b217f26b2cd3d054610e401485ef04720ad415782b3249e35944a289b1140a16bc2d887291402270c25e89f09acb007401185a90b4e16ac49e894b1ab310646a1c4c300e935062d389c89a7b096458d4d2f941e281c692c5af1291338e671843108721894948842b07d633b467b82ff0d4216848b086170d660b8a2e4c42b07d60fa42c785c899ef10e42159061215619cc2fa4ced85f619148554ce388621894a31828f0b1610c421c862525220a8c1f58a07040e168457c82ff0616083c4ff8ce310f62d5c8928e250aca0f6a671c43908560fac21884e10d66423a60dcc1b1415334e4b0895d0b5e24da665d1af00e932d649e8c81939231fe2d789c498f724ec396894a9837282439689b297db26a44e4872d13952ece5098a0f0e4e26d25afd2651f0a15547854aa3887210dc19d8aa307b52d5e5088a0f0e5a26d243dc9f514221cac5074783930a1ca44c84659887200a412c823c8b77284c3918a1085473a5415187830b7632d47508b491b7916ee15190e30b7645fc73b45bb8b76196415190e3138d16ee32c82a321c616ec75083eb10f618942ce89c50b323f3c5a48d4290f73f345a48d408b770a8c2dd8e9521c6221232cc2a3083116ee32c85bb00522a443c18da7054617645ab46599d420a8c3c18e770cb2369c43d8cb48cb339dc15186591a322ecc77a46598546438c9c58e7685471e0c32c8db305462d7c73b42a38f0619646d98f8300d238a41518fb923e23e9a151c7830cb236cc7c182a31e3610c42158c7f07d610e46408bed09c23ebc0348e2923963e9a5f6c7831b663e0c01b85bb087210ac2fe8b2f0afa3eec9d48fa68cb31e0c6b68e9517da3a1c0a480810cb23aaa5f6c2a31cc92f96014801d0046009c9a345bb8f0635b474a8ea1048216ec75547dd8fba0ba25d9cf830f0e209c4498f8c975b16bc4694acd803a008c21880ab159914fe21b84310a7d2e165d98929035e24825bac2070c352d6e103893a8f073aac74a8b5b1cee00745ba8c7b017e37945ad8e7716ea471412e801d18f602fc5c290e3089a2eb4692803317ca202440990431ffe1e0c4148f05233206949734bad96b639dc5ba91c504ba007463d80bf170a2eb45f2803319c52eb68718047210a10dc21888091026410c5d68fff0f0620a469e91cd041a06949ce4be596b639dc5ba91c504ba007463d90e3087210ac1f583f10afa446c2fc82c70b3a106449e8b9b8b5627125c2d0e3054610ac78d8cf71ba200cc01f8b8507e215f488d86051e612e161518f1b086e10c48c98bad1e592e060b5850096eb2d6c73b8b8101922e1421c802917ca2e6c7c18d191c3a10340208b7497372fb45ad8e77170203245f28e87170a10e4014823904c209446a08b9b1c752fb65ad8e7717022f9421c802904720ad44af4be596b6095c73b4bdf97be25541ae897c97bf0d5c1aa8950976706940d189ae923f247c4cd81a511c12e065ad8b80970b10ac00e8023086202fc05a809b054a08d445f88bd1d0e0d6c1aa88d50c8e22ea5bac23904c248f25adc2a3170a3c3c5ba8bb305462e147878f1b088e00a49f088251ffe2d6c6fd8bdf042a33da5efc2a3170a3c6c5a48f0e96b7011c5ad92c6970b2e141478633003a4644151828f07ba3a1c1da88bf0122090c4aa4b85970a0a8c5ef8dfb16ea271c46880bb08312f7e1518f0f1e36111c5ba843908624f844128fff22262bcc7984bb3a4823cba005c55100152e1614782a31d0e)) (q (ReplayFast.packedGroup 6 0x2812899c1d3020e44cc4ff88c91e021212899c10707c124ee08383e103e20fac4d8913322b626e48b3893b040e35bc65a89b2a2cf07c44d881f122b626e40e98fb90a1226bc8b581f1020e0a8c33e83350dde26dc35987251375456e0838e9103e217744aa915b136e45c48b34227874a184c113517183a607c40838fdf117d456e0f8810722663a442ee895522e2456c49d5171866a45ae0f6897ca2cf16d449d4fb99f7207c48b391071371459e0f8810705460f844d892030d963a428adc2bb0c6544ce0f889b49f730a8c0838ba5220e44cc0e982a3142a1c9c50c81f116ae10e40148fb922a308e421c802918421afc11e513d804610c405980b50c264b4a7dcc2a303e22d5c08388d51e030244160825e9df73ee44fc8b571e023bec0e688d49e030ef41dc913d1ccd3bee7808efb227b0b0446a5133a20e4452898c3f71d11445608386db1406160c74846db87d61b6a883c1070de523e61f5858883a7074c08388f903a6041c1518f9d9d222ac63658e8c91f31bcc48a41d383e2240c1518437004610c401391071562244c39887271216245c48885050d22493c7f586b301c2241c05c813311f245843fb867d120223fc1aa8ed31c12297c0b588d91166074c7804ab183e2240c883810705462ac4485872910d6245a558c1f11206441c338868f0ad62ac48b083350d7223fc7ce8900a20f0a8c21b842b0a26245428a872d0966244a871ca0f14261c7c50850db8e4a283a86bc4370cea48a21cbc43908620e5ca0550d180522a42865c42b003a026415e809ea16f10e49c950af922a244c395890a9b4714b483347db8fc615ac3ed41f183e2368c799c2bf087200a415982389e370fac78d4da3820e18cc0f8487d975a232a0f8c8d107d621f415e8e950b42041c6d18a07087200a47998b2b03e2459a799cf0f0d4227fc3398a389b470af4319487d820e21f44afc2c90c6521f621c802910fa041c215801d217e257c04f8da31b1a3d0412a8f32a13b25344e585b7140542364af89ff0bba284257ccaf913fd42061f582ff066e16846975077a22a2dda839d07320ee27ec38f89f8a0ef1c943958a18a0e7285450b872113ed1846494890b1336184447550638cf61222822c96f03da2592820c3eb24c540f608d8ed2890b12140f481eb130d3fce7dd8a190e5227e27ddc72f0e4627ea7dcc72f0e6228522e4c5c9142a1cc44fc4d65887210ac1f58d650be93ebe3948949249e253a7cec3551cf13e6e50b872314293dc615185c90e5a1c8c9698a169eaf0a8c4dc89b70e3e1cac4dd92d3135d3cc677d8f33077a3c0277dc3b707723bea797c949066e26d2609c1cd11a5183e39589ae8b931cb439789f686a323cc39688e2867f10e401492c107b207c61ca823e820f0d441f581f1067e041c2e485ef0bd63c2c3078c130b6a16cc796c9c5040e24f2785c3eb141228044b0820703d6252a609c33f0b9217bc0f8835107d6183c2da8c131e163c6e306859c9e1710ac00e894712ba08b45d480710135304e1518e3d0e4e1a6477a89471826296c3184c13866e304a77ac3eb0b423a5617f90409c7b0fac5068207129d1a661f58b5b1365183e2f582a307d627f42ce85a10c1a0bfc1858a0507b21c9c4d845c9820e0cfc0f8835105460fac2e482130d3216742d0860d0c1e1a6c69e84191c7a16d4501871f140938f618582ff054600740118a15142e1c8c39089b713ee0f7c0eb91148d3716dc2dc8a008c1f10e401483eb03e20cfc08385c90d32167430785ed04711a661518a0914161a6c34c85b90e5627144f984bf083212c425288ef00aa276424089e68b93041c19f81f106a20a8c2e48a091836282c4a3871f0e560cdc50689f32192075c46545c987d617242ce4d2587d627f410389448b930fac103860d1296253438f894e820f0cfc1a882a307d617242ce82070b42183483b82ff06164184855810707b226e449d89b1137616dc39089a9097a26ba083d075054634940838a0303da263a083c2a30e5e1c8c4fd8a05097a16dc0834d25929a1c8c4a74cf79e663d8c73e821b0816389449e45c9a0ea0cfc0f889890b9217bc852895d03d2251a2e4d07503e226241518a0b0cd61724506872113e6130425984bd094e23bc4ec89c513ce0c7c744840f090117260f88a0b067e0d4421c842b0b9226cc7b385fd0be2232a2e4d075131219ac151831b0e5e0dac4f984c111de0ba43ef8e690eea0ef410b84a713cd0cfe0f8835107d6281c10385a105fe0c2c67b8af91d2a0f644da41f183e20cfc2e48ef503e20cfc2e486a10b2a0d444ff8a0f136a0cdc71e82a3087210c4508871f224a08ac509830b040a48e2350cd25141d172667b833b13690cfe0f882a31e161a3c6768cf7067e1a842e48f0f13fe25242f985b11422271c39784bd13e93c3e2d589489e1707c474a8ef58b4e283a74ace95141d0cfe19f8cf69d2b0eac151869716ae27fc71ec5f3163538ee5198c5c9a831a443599160996b26dc41cc5a713610c76595883914b507c61a8831d045a32d40f885ff00e223245afc5a711a517fe2ff927f138517fe2d48d4083e30d4418e8cb5087210ac6b785fd067e08ac1858c130d4a19d431f865d1ade41d411680550b2a0a8c2158023086218c452d8717236a38f473281f1130e17fc4768ce31c7649f405c45ff822213045af89f083e3) (q (ReplayFast.packedGroup 6 0x3a646088c1b080e165c5f68ea3094a111c26c89eb24021aac411415382760a8c2e48f9b1fd61cb41d581070d8e054c4c6857f0ad612d4258940711e62fb40d484051cb5054e15185c9075607c41b8831b26c21f7c3d782a30e5a172436384f102763e6c7f581a902a615ac2ae849d0926501c72f848f13d51b1e2db849d131a12d44f588f30352037c249462f898201ea10bc9ff07da276a0e9d075020e074c25e92a9042d074e09d87fb03a60dc40968e7e842f0dc4151872f138225fc260831b26c2129c47287df137e06a43ba82168b6f0fa434184888aff04ec15185c91f363fac1d58107086e10ac1f5801d07d214543419059134615ac2ae84b5096223cc5f681a91c7e427c08d80991262064c05d905083e312d41a841d38966435a083c2a3020e074c09d857f0fb616dc3fd8e9103e22ac450c41f1854616dc0f881d30c5e1c8c36341f183a604ec2bf85b70ff607c408382a31f3a26e2377cff3137626e439089ae8b6f18bc3ed857f0d1e074c09d81f1020e0a8c21c8437085600a433891070dde143c41b84bb09422e948b086b90f0635bc11f8ced22b616dc7d74ced9376264c4be88e3135a0d7c0d592a28f071e0c4da4ba581c21e0c7dd46ef974a15fc33881d30276041c21b80270dde1ae409b8e791c8a04fc72b4ba58ad6441a49dce791c8a050c6af48378c5e074c0f889af211226123edc1f1106e1f6c4dc857f03a604ec08382a30ff62e9241bc57f0ce21f8e6768d408fb71f6c0e9813b0afe1fec08387e31d211fee21b842b0a2612cc28a47e383a60dc43fd47db83a618bc363d089131d18be83a857e8c1f284439789f48aff1b1c0e9857f0c1e1b1c31787db1df60b7c33e8d408fb71b1c151802703a604ec21b857f026e07c45ab85c912761f6a363c62f004e074c09d84370afe04dc0f8810705460fac4db87e316ae26e45a68e911e361b1c365872b183626bc76d8921074e14b438b863f0b1232d23f1c1f1136e18bc7dd8d410cf226c42da85a70d3118be01381d3027610dc2bf813703e220dc4da893b0fc607c441b8f3112fa26dc15189bb0e3e18bc4dc4f31854607c441b89b5127626dc4dd871f1f7226e249dc1d30276041c215801d013e420c04c4837854607c43eb802703a604ec21b857f026e041c0118f9b106e1c9c4d38a1306b23a44798893b126a15742b5863322ea18ac9c481929e633bec1518727004e074c09d84370afe04dc79887e2906f074c2bf860f93460d6473c457f83a6041c151860f106e3e6c2bf8efb131a42261b48e78906f0a8c0f8860f020e26dc4dd871f137215fc4be862f0de51f5e41b87d68c1f07c415183eb07d2416484490df0b9226dc30789b8a1bf074c09d8107086e10ac33d850f0de542260e9813b1fd61fda76dc993027610dc215811b06963b6c3fa85150f5e05440cf903d896a238a7f5c437004e04dc6d181329f373e6c396872714313cc616f867d1a8204ec215801d013e0264160893b1e62070c49a4fb983e20a8c16f867d1a8226ec39289af004e074c09d8437020e15fc09b87da96b71a4435980e122c118be151810703e2074c7dd813b08560fac00e8fb913761c944da89af1cf20dcc1af8955132608d435c8879136215ac72b81491abe46f43178a5b03da2d6a7ddc0e113693ee63598691027610dc215802722c219ec2878feb1cf204cc1af87f713253bee15183eb07d21cc43938efb0cf61224282883713ea1a4435980e1214d3bee88381d302760a8c21b842b0a1e39e41dc836906b2395c4c8897b0ac2419a49dc35920791dde497811b134115fe33e90de8a0f015420c42bb87d64e820e9c2bb066a0aec49d8fb903a607c408382a3087200a4283872d0e4e15fc5ab8efb22a228622bfc57f0545141e15d893b1f72074c08382a30a0e15fe284867d211220da283c2a3020e07c45ab893b0b92074c21c802911a607347808f31056a08e215dc93b1f72074c0f8810705460fac1f491310afa15fc3bb8b570b923a4428386851f7628544c68f9b0bba41644b08f01227a07b463d843900520aea7ddc57f22621ddc0e98fb9054624ec0f88b57020e1cb47dd898e85770aec113823e9f7707b40f7894d1f76258a3bbc57f12763ee40e982a30a121ddc435c9f50e62283a3bbc2a3127615fc0e98fb90a1244c4083886b0e6226340f681ef0eee25847ddc2bb04be056c798486b93ee21ac5b9c5b5128521ae1f582070b4e27ca41bc83713f61c9c4fb48378e621ca450b477792861cc44a5457f92763ee40e98107054615fc28486710eee21ac35289430e52253a3c1ca130e5227d23bbc57f03a63ee428491311276041c15185b790d607b43c1457fa22a44c449d8fb9054610dc215857f0eee20dc7dd850d0b5616dc78d84b7138920de0838e91226217740e984bd106e255c78088c0906f16dc898477783da262a2bfd1310cce24ec151872f1f7213c40e9857f131627d4253850713d2276c237847d106e1ddc92984c111e115fe898866712760a8c3978fb909e2074c0838e910d8e2dcc49c894305ae141c253893f12821a34237847d106215fc3bc4b73820e00a43198b730c5544c649d8fb903a6041c15183eb22ce44cc8b586db1406251439789f1040e12f425389fd138644c44f2516b87c2280c3968a00a2cf0fac284915b1f6e27c43988a00a2b71b6c4f8872910d6) (ReplayFast.packedGroup 6 0x242c0e59346852717b41f0415380ae01744db8a170736054c19783d900ba26dc1518293077e21ea0a9c05d136e263433581530706244c86583770526244c4c68057142e01744db819d054621ec0e281d51fd624c447987f708f60c7c4d184f102362ed21c1c1cb11a50ce633f85fc82a701744db8057142e0e6c0a988f306720f620a9c057142e054c06e80df126249f44f5415380ba26dc4c6819d11a6072c249891280af017415186f900ae41cc87181530e3e26dc1c183bf83ae234a1c1c2a30e3e0a4c1ee435186961f743f842938592234a136c32f072a0f6a0f8c439086e0c3c1ca922682a701744dc82a300ae1be4871907303e2054c13641f183e2282c02b8a150b5e2532136c05d13720a8c02b86f921c60cdc162822a83e3015c02e89b905461be4871907307d616840a9c8d506160bfc16481d707bd015e37c82a3086e10ac218805702a6130c25e84b711ea12ac4fc907513be14344f68535131e146c06f831f10fe3ab442085532879054e6d3805702a6272a02bcda705461c840e489f1066a13046d38987097a12cc4eb88ed063e270c08384a713ca015c69283f7082a1b5a02bc01d0046084c03d805683931614083405d820e0a8c1d5805d0df21c8c3778f9b097a12cc6d389cb13be0fb4501405d80ba072450a82a3075607c45f6826d0b7231ea100cb57040207fc60d90410d5d09b650a82a317da0fac10382178b5a306a0f8c05d0392285415183ab16ae286478d8c1b0b5e31ec6be88d48393369c02e81070546280c0e481f10c1d072602e8a03020e07244fc81f1897a272c1f684b313bd072602e8a191e36282c3459075131e0b5c18d81531396072435284ab098618fc4f688f52152037c0d7897725f60e0c10190028393280c2d5894c82a7280c083840307da277c33a86a521390176151872f02a601740e481f11fe6183c610863f0d4a0d420f8c1c902a6017408384b31b4e07c425e90410712129c1d2861318424b4c38c863f0d4e1afc28c84c10d4a085c1368385077e24fc4ec88e713a60a4c4cb43bf87da25144fe88ed13ca2674149c3230402037c1fb82d91ebd085e49e89bd138623944df8995138a0c8c100866901be1a3423782d9070215ca0f8cda7020e085c0f841c982a6017408381c9052612cc1df83e3097a369c1c443e3820e4b4c25e8da707c6271c49e89c30c1a2e6a1f1c2170c1a0f8c1f6848f928a16c44fe43e39cca27621dfc10710a612f41c481d30c7e1a921c4c9d1140a0fb44f0429385461cbc08383eb1fe625b493e838313c61a34149885320ea1a9410389f1130a19d44f982d70636275410183ed1382130c47580df25fd0a4e151860f06a23fca0e4c15300ba0a8c39781c91fe6183c4b6892905260d461a88da713e10d464a18f1b0b5627ca149c38305461cbc08383eb10a641d4352820713e2261433a89f305ae0c6c4ea868b04060fb44e084c3071223aa0e4c15300ba041c1f58293097a07241208da723a612cc1a89075040e13041df85dd030207bc4bf43bf93ae25bc49589fd130e23b41c1868b04060b5c18d8389a4a60374802435182a60a4c0e4805d1b4e12f4083801d0046130483a807b06a241444e8893d1e362e6a1a8ce1d12890a4e02e82a307d60fa42dd8973125e12cc253838313b627a4346829313fe214c33989490982416419181ff052a23c44d081a305b20d6c30f905a8527041c1f681f1897a271a0e4c15300ba041c014801d0046009c25e81c911fa24141548a9b07da12cc48341c982a6017425e8023086202e408381c9096607c4149885306a2230c1f688c886a342c4163809123a618ca0f8c95703e22302154c5ed0db50a4e25e801d004618bc950426d92560fb449241c982a6017425e801d004607240e68077020e41444604269864a0fac30f8d8103fe232c10388b683730fac796405d85461cb41d580230862244c5ab85c91f3606e402e89a30d7e308405c81bf12c2304c46981f18582408a0dfc43900524df202ec1b905460eac39686ad06b606fc1a8805d06460c6c63d93171319017615183e30b920b641a283ab1f3607c4498838516ae01749ae852913d60394134896105520d243f887e504da0ef47334269887200a4120823c80bb0f8c2e481c905b224c41c283ab16ae0fac21886af11a601744b0829307121fc43f987ef0f9a20041df826903fa080c2cf8c1a84d31f940b7826887c717240e48931070a3e6c1d58b5708621804306861318361abc10188d300ba25841498389238609aa02ec2c1012201720dfc35b0d5a0b641d582a30e5a17247cd81f1037224c41c28b57064a068c06e81bf0fca0a36136860d0c26306c10186ae84db07f41518b5707d6167c60d820304021abc63d83a526ba0abc28c828d014205e43da834883e30a8c5ab83eb0d161a3460d89eb0c1a167c294830b0e3106fe151872d037224c41ad83850fe241520dcc2a31f3617241d58b570e5a0e9c0dc8f711b4614b493e92490c02184c4d189eb18362e443578b3505b21ab41ad820303e20a8c1d58b570b923e6c29683a72492306c10181bf01ce04640cc90c7014244f43f981170f9a31ec14a826c83e323cc19280df0fca1fc482b41bf874e06fc8af41d3874e4e0a0a9c13b05461cbc39683ab020e10dc21583e303a62d5c2e48f9b115e3fac0a9851513ba13e43348f1b181a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c1a044958bfe34944e285b31411124e08d875f0eb60cdc05986a90e3a0fac10380e107c600a400e8023004e106411380551196234c9a388b1065a15d4443888f21861dd41c18485116a22e41cc86d9118a1f440ce83d6890b180c92d40b38236121408d83eb040e02cc46b87410e8e123c1138340891f00a400e8023004e12d2113c073083102ce05988d702361d0411388d3117e22e45fb836b262e22ea1a0c8cb11820ce62d688d281670ce446b8431004602cc05a80e10d222b345bb433987c6123c2188023016a0814059811b0052007401383410832015446b87410e8e184c22c84c90c5a176419c822b0632124c24a84b5917e4d1c0d788b0892b12544d689eb100a266224ac7d111c6238440288f28927046c38e879d0f4a1fb44489369136e0d244d14339887210ac1f583e920b208d419c448f823612163a488d686931ab41c0835b0691116602e83e901e6126c2b18c6e80bb017408d89b880af046c02b8a18881318fc38a43e387c6234421c8029284d0f8e1f188d307b72ddc00e802307b50f8e46a811b11a21a5c1f586270b3a21f21edcd4300f10f2628e89ee877f0e041ad83c083e30e6c0f8438b8e42213a18fc62708b109fe18f82e880a709fc02943838e423f8a1b2c33b242d0d06102902085f30ab460e42b78ce20f22157c39b1d75046e362811a844f0abc11342b380364522152c4531fb50a362168bd884db067465641d5882244da0a9c11b00ba26e402b8a19020e0a3c03e81531421074e1f58206838f046c46a415387361a44014802305920acc162860d0422054c95084191395054e00e80231995046e0a982a303a6071c43d811b0592075208dc15302360f720eac029003a008c01388d30e564d1a0e3c1d5097e0754136815302360074011828d1066071c1ee428d84da054c08d805707ba0b2446b41c78592071a136c0571426054c08d839b07b6074c8408152840310e4014821683ab074c0ea8201141d085e15e8238840307540a9811b00ae284c1cd805d138e0f6c2dc8f2e83ab074c0a9811b00ae0a8c1f581d51066081c50b8d3d0b5a28320eac1d303aa3c6c100894b127a16b44a342019e36320478d85b90b6228220eac1d300ae0a8c50b8d3d0b72253a0e9c1770966054c19d868f0236015c0838aa307b60c141cd91610ce612f41c441c9890a251449c81ef126d071646488c107da230a0bbc11b02a60cec02b8177038a284a0bbc1530236015c1518437085610c40bb81c913f60d0425b84ab0a1a278429a84f31cba153475641c98676432441982c911820b2400e80231ab1071e03a841882ef054c19d840302ee071c6d380e10d1e054c08d8057020e10e421b8389132219d41369226838f054c08d81c587360f6a0bbc40302a6046c6d38057020e05dc23b83ed071220cc78d848e82ef054c08d805714720b9c2018da70676041c33a8389219220cc15f8485127d054e02e817700ba26dc151811b00ae26ec0e2897d0cd62d5c190872b135e071c833899306c207240a98bec839f05d471f41c9894a15c44d684f1096226ac17492ed106a1f7a0e3c05d054626dc39589af038a25f4190866b05ae015c4dd85190a5214b44d6892101ca071c4c9836103922fb40e9887f039d074e02e89b706421dcc41d41cf896226aa0e4c05d136e0b5c19081c71326039434382a3039221043f582010b5a1a620e4c0e5020e101c24a41c781ca01744db868705462d5c02b89bb07d60fa435f90590742308430686af18360e3c10182f9107e169c43f89b10cfe26aa0e2d07500ba0a8c5ab8057137607143408f1b196a306a0e2c69105be45845ab8f1b1836449465a41539e36085a08dc05d0236054c0bbcda7039226c20a9c11b086e10ac0a984b3039e14540e78027003a10ac0eb8099086e0714099854108f60dda0a9c11b00ae10dc1f4843102a60c34182839b07320e540f889fb134e24d429d8677093626444f783611fd1054e0a9811b06760f620a9c15300ae3ccc50983cb02360cec00e8023004e05dc5df8719038e079482f41c7886e10c40c1937282ef10e486882a517ae054e15180571e66284c08384370052007401180270fee419c1d0827717d205fc548915502660af415b81c700ea50140a986cf0d9a34cc2048faa82a73a0c73e86cb080a104c68e411b8546054408d81d302a61cac02b817717c9074e16481d710f5046e0a882a302a61cac02b805d07d62d5c4dd89af02363d5c0e9860d0c4a18fc60d85891071046e02e815305461cac4d7811b00ae017414689ba82a30a8c0a9872b00ae01740ea89bb135e0544146c56520cd054615181530e5601740ea89af02a2070c45f415180ba075415181530e5626bc08dc19d0236073445f411b80ba24844c986ad05461cac4d78903169a0d2c08d87f10fea1ebc0a884f9135640f41c582d900ae01744dd82a316ae0374146920683ab0a8c0a9872b033a015c21b8029003a008c0138377027605dc839887b268e0e6c2f881c11aea2564494813311d60de43fb899b05b21ab41c58bbd0c221fc428c920728b2492430989f3040625b20bbc2a30e560ddc09d819d086e009c0e281d703aa04cc45a88d7116205dc3fb88bc82ef03741cd88d105b21ab41b2838b069605dc3f88519240e516492486131196080c45c437786ee073c0eb88b286ef00a400e8023004e) (ReplayFast.packedGroup 6 0x74011841900ea081c5af88ca858b26dc65a89b10b6a1a62155c8d10dae01da0f0c07900ee1d4c46840eb85be19f432d407980f222fc014801d0046009c9a380eb00ee172439885b081d703ac03b82c50a16230c1f583e905461b9c37081e111760c6c1558355117a0b847f090590cb622d446b86950d1e23143f088d2855701dc07586e10dce0aaa162c0eb00ee10dc21588b30a1e19ec16282a30dc2078445d83690557185c306426986ce254a0f0c07701d61b8437383eb07d20b7c32d830326bd04664ee89d90b4e275a075c077003a10ac075809b013201e421b802907d2008c2188027117e4d1c46885ef113a4254469871d0e761a1c08c88bb05560b5c97b86b91fc208d44439009116a14ec45c905311864dc413488c5116212b444c411981d6234403b842b003a026404d90950e76235c03c88bf113a234c38e85ef0052009c01193470cfa0bb41ed86f51162230c353848f26d503ae468833f0546078408c80770e9a1cec36386ef0e5603aa39bc6030e5f4bdc34e8663130103ae03c8077086e0fa421882ab1fc2077c29d860301d6234c46b88b511861c7c46242ab805200740118027268e234c46b88bd055622ec6ab92f68e570cc403b471f864e1f82377c1e1003a008c83b46d787d62e7a247c387110e430c1558700867f01e424788bf067e231a31bc86b1369123e03b8671058b172446341e182ce046603c80770232123c0f08637058a19e437280db1e1a2432162c63700f2046424781e1185a01dc21b84311a82231c45988d7058a0aac88b8c30858b0fac1f482c50cb518de46382a300f204640f0848f00ee1b1c39886d70b621ca461680771a82245c31b89e08daf0a8c03b867b0b911b1e03c88be8c6f13d472e461781c223422e4c079117e01dc39488d109db2d6c46b433f8e62234a08cc07900ee10dc014801d0046009c19f811927c613b445f88b3268e06b42e488bb06360da4306865d0cf62c54461460d8052009c00e8023268e01dc21b83eb07d210c46a0865b11ae445c1558e808b9300a4013801d00464d1c03b843707d60fa4218936f0cfa230c6a0865b09ea235c88b82ab1941141606d8a7e867f11ec45942bf935a146c4dd4115822a253a0e3c47b120d01e603b909b00ee071c461867b057e00740148023004e1084282934700f2183417e833e80f300a4013801d004601dc0e388c30cf601e42108505268e13c445d819d0e3a1cfc46b82ab0e6e1722306c077038e230c33d82bf05460f6417d833b1a82234c39288d688430fa4244407980ee071c461867b0c1a22cc15f842b003a02641f583e907ba0b1418e865b05f601e218ec303061e0f5a15fc077063a0afa162c437004e1ae4370813708410afe1478077020e01f430b867b1a82235c31b88d1058a0afc03b82a30e4a234c6d386afa136072231bc637118d1aae86d89f48cef19c46a0463780ee0fa430b850520c5185e0e388c28c1b01dc0e388c30c0719ec1ed45c980ee0a8c97b875111a50f6e1f4850b09110e5e4c681ed14010abe1f5857f0b39071e0e38077072e0abc1ed88d08b6319c446943db80ee1acc348821307d60fa4070860d0cb6232c3388bac872f235c468807707d60e5c33c8b9e872f11dc1cb83db118e041c0e38213003a008c6e481c487c7041c6d384bd03890f6e15180770e4a0adc469439780ee0c763aa88d0855717242d841c7916e071c4688077058a1d5431841c7916e01dc1f581c7040e1d5418e41c7916e15fc1cb81c7066e01dc39f83d8838f10e41f58431058a0aac5ba41959426180c50341158c2e147c48c40b386260c1c6234079860a0f5a03bc077116e234403b8b77003a008c03a8079097e130c0e380b30eca3c6c43e40b380ee00740118b7700ea01e425681150222130c25f88d5038e1c7446883e30e920bac059863707b610dc218853506561a74443888910ca19dc0ca89830716264233bc9e313f603f4a088928832b2a344238195133224241ca8fb0832b414c9b8838b126a269c48b8125032918de03b801d00462ddc03a80790972230a317ca010b5e27f230fc9430b5627c230bc5190a3603cc4a0461192ee4104505460f8a32147c28d893301e627b22eec94b0b4e25122e4c5190a3603cc46245bb806e46aa1edc3db11a516c628f88b48aff10e400e80230862009c1078c9b0c2d0f6e03b83da8ae7238c4db8b1f1359154e4aa836b12a1153634786910ec514fe50789e9163e23c2296ca0f140e169c4ff452987d6168226cc681217901de468807711a912d606f879d0f4a414c44884910c6e0cf2079c3e901e6126a0bfc437086205fc29d434187d6197432f86670b12280219ec32d0d39089e1968325136d02ce335865f131901de08d871d00520074011802701661be41a08077044e06742b78765096e12ac9a388c3118a146c19e43f782361c744d789ab067b13cc1c588550aad089e03b8227068202cc37c811b086e10ac014801d004610c4013833d0eca4d1c24784b70956143446188c50a6a13cc28d8f26867b01dc11388b10832015408d871d0eb2129446988c50673197c58f407781660fac10380e10df210e400e80230862232c4608b7700ee0ce41fb833d0c4222e430181d509273e042058f8a87ef232c37c83e9116a14fc07588c507ee148c7be84111f410ce634783388683046c1f582070eb6)) (q (ReplayFast.packedGroup 6 0x147e4368e7c85db01dc2b7876503a2072c176450ba552039a276c02908723242265c30f060a311a256c30503e112a64db89ab135a26ec4908d790fc1127649f89ab052a25aa247c437004e08d409b43e38692283a1e0c2fb060a0f021edc91712261c9c48143c98d56284a1e3c53b09350f1631b876905450efe1f5869b0bfe125469282070b66252a1c6c38d13f60f2449a438d871a24a428d8926871b147c29189e286af27ec47b8935065a4972075c3eb07d203aa1a4c3eb0b7216b41a4894885cf0b9c1ba85528693081c50342ed899e0aae21b867f245106ee04891e6837302440e441a78cf23502073c2ab138206e44d489c701ce06ec4e48731064e0a8c176873b1396069c1a48803111615d21a4c029003a008c01383bf078a3f944ca837112461afc5bc8a80834f272c4d489c9064e1cc4014801d0046009c0d681a71502248c2ba889120f20efc4ca833f8d7e2de2055c0ab04710bb64d489c10376272439882a3064e00a400e8023004e1d9419f81ad034e06bc540892311ca0bb47f0897f0e6e26548488874867f27441c389c113921cc4151832701c201dc1f583c71006222c96a89bd0cf60cfc1a48695188e399c163858907190d263ff90c31006222c4e489bf0a3618d434e433f87b60cfa0ddc9a9022e0d5c4e8411781c2045a073c9c701c206e415583df01ce045e3a0867700b9039e15581b9138e0f7c4d489c113921cc419382a30e76272c1c083e30aea221c44887ed20f20d24073892317060dac9b7897e81cf0aac4e081b91352271c1ef89c90e620a8c39d89cb07020c9c2ba88870fda039c03b81bb022d0d2603b819d034e248c0738117822e24f414b829512ae25a411a834913290f8e4e489cb13520c9c4e08731137a13cc96a888f10b20f8c0d3892308b213121f1c9c107d2155c28c92ee8703133c4d489c113921cc4151873b13960fac1f4838106d60d6c4bf89950d0641621c0c9c1139226a439882a30e76272c32f88e5067a224483c81af064e01dc1f583e9248e2fdc1e1892312d20e04876899505f2416433f838c87bf03844d489c107d62744394838705460d5c4e48765064e0f7c1f188e5099e06bc33d83c310062d944458c47067a19842c489c287c727044e8843708620f8c4de84a30a6a26fc28d8e8087c70c9c1c3872900520074011802725aa246c4438891150241e492581a712463f84295899487bf27044e8835713920c9c39480e1086e0fa4218833f07b626f496a888720a60f7c176897f06aa26547f0853b1246226461389be87bf10dc2158029003a008c0138a810a1e0da41b6835912fe255c4ca867d0bde1f621edc029003a008c013860326de2a041b4897e867f0fac014801d07d2008c01384cf0cf62d9432d86b9132a0d6419f43578e520a8c3a689cb06ae0dac19a897e86af1ca4151874d13960d5c4549079114621943548ff1137a0f7c92681af07b50f7e19283db897623921abd35b0706146428d892301e626fa0dcc2ab00ee06e4100835707361cfc6ba89c701c2350433d8671099d0d5e0dc82ab138227444e3875505461c9415b89c885d7027c8f34201840201da10bc2b1042d080615882008373272c08d81b90e92271a100c20100ed06e64e5811b055606e449e835705d627121abc3571396046c1ed89d1138226fc28d89cb0d52046c38e89c90ec20cac820857512d2221c1c88b6686af272c4e886a902361c744e08357138a0f6c4e48761065641042ba8969110e0e44861870107061464079892287b71d6c15743579396046c175cdcb0eb6271a0dcc9cb13a21aa408d871d055627041098337138e03843ad81b91392197c1ab82eb110e430c242838312d21b6449142eba5ee0cf44bf82eb11c90d5e4e4811b0e3a26fc28d8357114a222c97b85ff269e25fa1abc6a902361c7403b848506ae4be44b489230c020be2155c2ab138d0f0603e828f07bd0d5e1c9852326b10cfe1ed8a8085570f0449e835713920cac1f1871d0ebe1d4c3a389a9139627441c3865f0d3a224483c91a713860cfc15543e387820d5c08d89cb038a0e364e4893d0b6a270a1abc93d00ee03841f583e90d1e1d6426084a7023623944df89cb0652037c34686711a82196c4e886a70d72265416c838d07c626a41ab82b5058225a44ab81ff28263fba1abc11b13961a3c07083eb07d219c432d86b9132a18cc2f78957052e0d5c73343e380ee0b240eb83dc87830f044e487591ade046c4e543c1842606e434b83890236272c0e285fe8713084c0dc80770e3a1d7c3a987471352272c4e883270cbe1aa41c3869d110e2224861906926b61bfc242860112d20be44918523137e12a424e88e5137a494c98b897e867f07144e5811b0ebe26a414a8969208231fa155c3c106de0dac4ab897f0bda0aea0f0c5d92095071633c86d680f3244c1b4898c80ef078403c82ab038a230c46880e100ee19ec6a086c703c24a5c15142ab89660f8a0e2c47703c2041c1558079067e130424781c4867f0aac03c833f094e12b424784770d8e078408382a311920e241f68727139112b60f0807900ee0fa435990ac891f1b1c0f082a317c2234403b867909d90cfe155847703c201e41f184ca855701e425e84bf00ee0cfc155867911910aae36388d103c20a8c03b83eb05561c9c5cf8a008557234407080771a820aac502433f87d6) (ReplayFast.packedGroup 6 0x35e43978887111e430c3ba835726a2397c8ed891e861f10dc0138133061e38fc7868dd102ea24aa187c2b7022a152c28f8a9712250ade48588eb035226ba13fc50b00ee01bc05581a7004e079452180550eaa1c740a0817f086e10c429a827f056e0e3213fc437086214d40138e8104fe0ade0c981370d722b7c264427f804e10dc099827f0cba18fc2b983ad06b109fe1f487d909120d6425441998a1618f436b80ab060607940bf81a705de10dc2189117061e0c5434a807704fe327c0cc838d191650a463b427f828201dc8f382c1039107960bf850b08560fac00e81e501c205042f785eb013e09fc15b86e90c46311c2ce8bc514fd0ade13f850b03ca05042f785eb0156069c15186af0fad09fe28581e5028217bc2f5874d20ea07220f2c17f0156069c0f2827f05460f04291878284ff1a3c0bf84370dd21d44623807d27c630b4031851f145e39f20f2c17f0156069c1e283c905461ba426581db188e0c748658bc51221076e17d807d051e0f5a0bfc50b00ee05fc0cdc0c7083105fe055850b02fe2bd425b807702fe1694066850b03b6142c0d380ab03360a8c374807700e22bd433d81e5060613ac9af825f0391066e0cd87d683cb10e421583eb086213848b086e1054618cc1e441db80ee01c42a9419b8e3a0f240708633087210ac1f5843109c20c0c18783d882ff02ac0d3850b00ee05fc151819b03a2130c3eb419b8a161064055850b034e05fc0f2819b03b610dc0138133054601dc03880cd056e0f2436b8ef51e25066e1518077086e10c401381c10f061f5c07090ab0bfe12ac20c830105fa1ae429a80c1026e066a0f2c0ab034e05fc1518077086e10c433887d7038214ec03b80ab034e0a8c33883c90fae0b2433d83e90992126c180830d07b105fe05581a70a1601dc21c802903ca1d543a6827f083201bc06681db062618fc33d825f099203cc0bf93dc862710dc013850b0156079413f87d9026e1b5c0a0874d08f6244c47d85b5121909fe3a680e100ee1b9462384190d2a01bc21084c883cb02ac0d381e500ee10dc01393e3026e04cc35c81c10bfe0f120f2c47b122105066be80768157191c05540d78b6a2812055c50b0832142c03b80710156142403b83eb0e1e4f1c0e440ab8a1612fc2e480d701561ae4258890711fe240c46c866f0b4e0c6c13f87df0eea106402a8103094a2422055c0d7015610ac00e835102820a8c370847b013e095c7208e67028e39ba0a0c3510a1612c406b86b90d4e18fc05585c90a82069c03b855703ca12f4189834b0abe070c3068e6b1ca6390488681411ba639bc37181228c1b01dc160860c8aaf01dc7368557058207922abc2691cf90d4628584b101ae1ae42e481a70aae0a3c28584b101ae1ae435385c9034e01dc3a984bd05460c4c1a5855f03860d441ac83bd1ca90d4616285eb0c650d2e1a889b712fa264c471866306be0d2c9b1827e86a30d6453783510e4e264452f88f686a326344d1866f06a1157e49889210e4e24d22abca13131626d42ab88f113b619bc0d4906b03cb12f45d940d7815601dc06b81e501c2157c6048bf900c6070c3bb455f81c224420f2c50b0832142c03b80710b92069c2ff81e505462ecc295887903910c4e4f089dd0e4e26aa0f2c1a70ea615fc2ff80d700ee007401180270abe0c4c8b08c470cf218d42b781e5174d18d63a9850b00ee01c457c455f8abe169620c850a8abf0fac2cf87530bfe142c31a807689d719e485e40d78156069c21c83eb08620b842ff80d705461d4c275861d075a0c3c18591610b3e19e429640d7834e0b842ff85c917661c7405580d709d642da06bc52b00ed02ae2e481a700ee10dc01393e3026e04cc35c839f038617fc05585a501ae096c09186370abe0a8c2958bb28abf01dc0e186e70abe2adc8b04637804e142c03b84370266070c9f181370d7202ac2d285ff01ae096c5d380710b7241bc57c40d78a1601dc06b91e700e217cc2f78af88b4b17fc03b82c1057209641edc5b915f102ae21b93e3004e04dc35c85ff00ee04cc0e1843908560fac014801d013e0f6c30b80ab22c219e437382391522036c15685a514fd02ae03b8437004e04cc0e183db0ea610ac00e809f27c604dc35c85ff0a161a4c05580cf0c6b01c469740ab887201dc21b8027026600a405546178856007404f8437004e04cc03b8439005218d21edc42b003a027c21b93e3004e04dc35c85ff00ee04cc0e185c9034e10e401482a317660f6c30b86358156034a30bc63d00ee183616386d703910f6e2e481a7054610dc9f18027026e1ae42ff8bb307b601dc09981c322c210ac00e809f00ee10e401480db04721bac15a91e68bff1a3c33891608b9301dc21c802903ae1d5c971823905620f72134cbdf132609a44bd45b987d63eda2d9c2c9217d16c64be8939052a25922d6cfdd00ed0d662d388ff06b225ea2d3c36906aa240203cc079136d155e3e389b4834f01dc21c8029034e1cec927852b0471141606680c902ce1412295c5ef2105069e28580771afa14ac2a981a715f1154e00e8023004e0c1c0708c9b1a5d14ae33887390fc50dbe21b84310e0e14d2153c2a7047d0b9e1b789b905ce25f21b7c36f131e0d9c4b1436f86de154a1e0c5d9054610dc03e83c1146630b49f18c1f077a240c09f8e7c8a471a3c33883eb07d2196c35c865907b9))) (q (q (ReplayFast.packedGroup 6 0x74602b80f300f20aac285807d038f12dc02b415180ae01e40a88a1502a712dc285415180f2015c2858141129a05440a981bb8b6a280a0a9c3e921dd054602b80790a1605044a683eb090e16d42c78a0281e7015c258850a81b7416411f409f89924fcc0794057813e015c03c80db0e96046c0a88a10825b04b44ef891509ea27e206dc057013e036c0a987450e9205de1f0807c825b04b46cb890682a70e6c03c82a302a221ec1b28a3902a610220a8c95f00ed036e03b81cb086e009c0e0813300f210ac0eb850d00ae036c285819b08f642bc15187491221036e03b81cb086e009c0e081330fee075c3a281770375027e02b807900ee069c04f81510be23594215807900ae10dc03b81a7013e05442f881cb004e070409981d103ae14340ce83ab0a1621ec0cd847b22de236406e80da8337066c03b41bb886e009c099842b0a1a277c0dd891482a301dc0e58437004e0704099842b03ae14340d384390bf617f43a487f71ece0a8c0a890af13be06ee4d289f9212624ca0d3c077087210ac16482bd0bf5027e285814100ae0d9403c809f0e923c6c08d894d142a16bc505409f80ae0d941cd83eb1a5e168417f83d680af01e403b8057013e1d743af850b1afa059e1578d2e813f142c03b809f020301bc20c409f80f210dc215850d013e02ac20c40db922623648458906813f106403c84370856143408081a7095a01dc02b8761059205040708403087210c4843831d07ae458418082ff06321b0c0e3809f01b602ec0dd848f083618b42f68166837701dc02b8761059210dc1f484311dd606ea0b3c01d00f21c7401180270bb2326c0c88119033229fc27a89392532253206dc01d0046009c06d81671226326c53e409f80f201dc21c842b003a027c8f381670bf9071e21b83e90862058409281ba834f01e421b842b0a1a04040d3832f00ee015c3b082c9086e0fa421883d7061a0e640ddc53b17f5069e03b807900ae10dc215850d02021d8416484030d0a059c05d83e100f21a1431e807701c217b462841a19cfa50a473d41678afa01e403b91e701b6059c2f6891511fe23f48cb83751ab9040603c8057083202ac34f807900ae10643ad807700e20cd4080833b095a0f5a080c07900ee10e421582bd0bf61b6c0e440ab875601dc21b8027018e072c0e0813308f6071c1bb916f11b2245c54f891480fb0fac296820715f101e603b81a7015601f403c82a30fae1e0c6b78da720ea14ac0e4407980fa02ac080929b00f217645778c4680f302ac0d3807d02020f140988079087200a411e8077087200a415385ac82630b8435c85fe8203142c20c850b015601e409881a700ee10e421b80290862040429d81b51fc208f40bfc2c10375040628580ab038a1d340a081a7003a0fa40118027020205fc24d8311193604560c88115033318bc2da85ab141106464f88b7313ed05fe285807700de01e405586030991040628581310e9a142c03b806f038a01e4055801d07d2008c01386030992126c18083111936290c0d38077087200a4218810104c2188431682c104710406285814100f2100c080813b00ee0904048817f1b6e22347e2417f82fe00dc58292891c4505fe6e28c291aa104c60a080e1188e17bc2f5830302034d7c0e4407d80f201dc080807d0eaa16ca080c07900ee072c285807105860cdc5d383dd09960f5a03ec07900ee072c03e828f07ba0c7408084cb03b6311a080c07700f2072c03e828f07ba1d441ed407d80f201dc0e5807d04020f7418e8751188e0f6a03cc0ab034e01dc21c802900f204041e282170156069c03c8101078a10e40148c6900f2244405581a700f204041e2817f07ae0c0403b81e5063a142c5d380710246064409886b922c219e457c4131886e0fa42188027026e04c429d849b071a3a0472f813f1c99064605581a700f204041e2817f060a076a080c10100f207940bf80ab0a1601dc21b80270ea206441708309060a01f49f18c2d00c6307c1478ba7024601bc5f88131056e24440b581ab11b5064608081e502fe142c20186c5086e009c2ff86b90dc204dc0c8824103324aec625419980f224420c8c4ed0bfd040603c817f0156069c2858077086e10ac00e82a307921e0c97184b7013e143c06d891080f307940d380770862038403c86710e9a17fc855862b0c660bfc15a841a80f307940bf80ab034e01dc215801d00f20a8c3eb92e305920baa03cc1e502fe02ac0d3850b00ee10dc0138199083201bc521807901d61ae43708137086e0fa421885b726be132418090c5078d01e60cc80e101560fac03c8af50dc2429a03cc50b00ee01bc1f4875502fe02ac0d38437086201e4186810107460e740fd849b071a397c740835903422482080c0790616142c03b81a70282009c00e81e5004613ac64d8a5b0a0a18b203cc50b00ee01bc05581a702821d541a18027003a079452180e107d61c740bf8403087210dc0148023086209fc24f84eb061e146429d849903224f3409887d90cba0c4c10882390b3a0b0430080791e1a28044c389b1153623b46bc810080f30adc1a580791cfa3a0c9208e6680f301e418a8d79113e1cba1a5c917035a26ea18ac703075e0e444b3431382fe01dc15a82350c2d0c3e00e850b034e02ac24f807700de009c0f28a4300aa05fc21b83e9004603cc24d81330622326c1878e8100f2) (ReplayFast.packedGroup 6 0x19d4250916106de3df42a589f481ff102c07b40fd80ae041c21c842b07d61b7c17140e780ae039c08340f780ae3a2a07ac057020e0fa433d84890dc24582073c7050afd037e02b8c59138e102c62f405780ee015c2d280710a1501f61568f3680f3111c106805da3ea0ff202bc11500fa4aa40738057097a2be202bc07900ae017403e854d022a0fac3b587670d3e027c2d0859d060e1c148b0409f93fe3c3c503407d80fa054c07f805700fa045c34780e1022a01e402e871d0d3e458435380df01ea027c4f089d7127e277c4d589070cce0c8c08c409f80ae027c06f80f501fa01e402e807d0eb204b4070868f0a161a7c8b086a7086e045c21884ab0a6a10ac286871d020619a407b89ad13de2424192811986e228a2081ca190c1e3ab207ec1ab035e240a07bc0f501be038403e868f00f2015c02e850b0d3e4584353841900aa12ac04f8759022e1c7407b89bb057e0fda07bc3250fa21e743cf838b10ca245c1b88ff081eb01e402b805d00fa1d6406f812d0a16106402a84ab013e03e438e89af13aa0adc4fc89e3121619a4237837108fe428407a40df80f210e421b805700fa045c070868f00ba142c34f91610d861d6421884ab0a6a1064215850d0e3a040c06f816313f627e44f180fd1251037e03c805700ba0fac03e81170eb2027c21b842b0a1a142c20c8431095614d421c80e10d1e1a7c8b086c3020603dc0a8859d0c4e16840fe9263071a046407f871d13c224fc4d589d3093a25ac344832301be30f456d416380f2015c02e83eb00fa045c3ac809f086e10ac286850b083210c4255853508720384347869f22c21b0c08180f702a21674313860124c60e3408c86a700aa03fc38e81630dfa26ec50c894f12f213cc14a8f5482c74d4c4524151925a282c50689d9153e27ca07bc0790a1601f4255805700ba1d6408b84370856143420c84310a6a10e4070868f0d3e45843618103071a009c011809f01f203dc08c86a301fe0454014859502c6066c0a885fd046a084418b834f02c9054603b80790a16106408c8027004601f4255809f01f2015c02e8759086e10ac2868117086214d421c80e10d1e1a7c8b086c3020603dc1c68163019a165435181510c59058e2ca807900ae017403e8759086e045c218850b095614d4351868f01c210e478a85991e5605461408620820701dc0da8102823301e421c843700ae01f408b80e10d1e0174285869f22c21b0c3ac8431095614d420c842b0a1a027c03b819d170a040e09281930176058a07fc1410a15027e03c805700ba01f43ac8117022a1c7428584c3095612dc47a88eb11ee23b447488e70cd213cc1c586a9112e1604369407d822a01dc2858141083201bc0bf8057022a0b1428581410206015c03c805d0eca3c6c08a807d035e187c4f9407d813e142c08a807d093e046203ec057044e142c20c805500ee01bc07f807900ba1d940d0807d02a2223c4f187750fa1068608a81b882a301e402b805d0e3a01f4320888f06b60dc43ba87d124ba2664484833f124d03fe08a807902a1027e2858077083201bc02b807900ba1d9423b809f00aa045438e81a1170a03fc447936b037306644a540ff8eea03fa0d0c50b00ee1064037811502fd040e2858077083201bc0a08115020605fe47988ed0b6a2372081c50b00f2050408a810302a325340dd8a148207142c2588141022a040c4eb89dd0b6a24fa081c057044e01dc285814108320154037807900ba1d1c25884a50ad205442b781150e3a05fc4db8a01142e27ac0d081030d520e1c03b83eb0f3a1e7c861886524aa4db430089610b3a0b040488a0920e212144ba41a1922606a427c8e5c82ff142c0a084a5022a05fc4a085b513c905fe28584190cd201e402b805d00aa1c7458f4151822a05440bf8057044e01e402e871d01ba06840d181050f4a22440dc89dd142a285c07e89ea837301e402b805d0e3a4dac03e89de834301e402b805d0e3a26ac4d689b901fa26ea0bfc92b126216d448c415180f2015c02e871d11ce23cc47188f711d21c7c46d411b806649ca08ac07900ae017438e83eb1b4e163c285865d022a1dac25f84a50832015429f411587d6163c34083e100f2015c2f682e7034103ce0618d6a80fb01e402b805d0e3a197c19e869d064e238a02bc3eb00ae01f433f858e80fb01f403b81510236142c0a084030e9203cc02b8477086e10c424f8535038e04ec9a4889b022a05fc0dc8db682ff045402b847702a2046c03e850b080601dc0e3813b11364d240e580f3086e1d24218849f0a6a05040e480c302fe02443118dc6822b01f403b815102361d6c285814100ae071c0e5849f0e9203cc08a41c782a2046c03e875b0a16106402b849f01e612e40a0874900f210dc2158513038e074408ac38d022a03cc21b8151023601f43a484310a16015c03b849f0a6a0b241f585a10b3a0c44311812317f90746079843700f210ac28981d102a2046c03e850b01e610dc3a4843100ae127c29a8fa928523ef20e8c0f302a2046c03e875b0a160504014801d0046009c0c884f712262a6c2da88fa838f10dc218853500aa1c7403b8027033a0704063838d026609c4484891311b20cb425a87d080fb142c0e3807d00ae03cc285807703a2072c03c81510236071c3b0839b03b60af47b783d705fe41b469741db887210ac1f585fb2095)) (q (ReplayFast.packedGroup 6 0x10c46238d410d2a445c50689e70a36319a06fc0db0166015c0838753140d02ce0248057020e02cc29440ab8092015c08380ab0eaa02cc06f81d320da2be206fc057020e02ac3aa80db140d02ae024807b00ae041c03b81a701561d2406f8cc11a5d037e055842b0872012402b81070e9217ec3a58691086e0fac00e8023004e167464d8705060e4584092850d01ae01dc0e58116815701ec03b81010156012406d807b00ae041c38e83eb08320154258849f0ec2188c2ce8a09141623bc19c89e68157012406d807b00ae041c21c842b07d602ac2fa81410c4616740cc8946815703fc02b807b020e01dc03880ab0ebe059a055c04901b6015c083843708561d84286862301563a34745931f1cae15444f940d7825a3a32024c3e102a205dc03d80770282015c0248419020e0fac2ce8627023201bc00e80270046326c18886011e36410434980e10e3a0fa406b87550ea6037c082825f0b5a16c406380f525ee1324443849b1cae39e4861851903220c541a5410582ee012434980d7208210e4014917301d5035e06d817700f6050402b8049020e0fac2ce86270232035c08281150c21041606f817700f6050402b8049020e0fac2ce86270232180478d90410e3a0d0408288a511161a7419382c4820b015c083871d020a25e44b3838724a9041602b81070e3a0434354925a81bf05dc03d814100ae012408383eb0b3a189c08c904101bd035e03d807702ee012420c806f00aa0074013802319360c2c02b810707d6167431386011e3641040a0871d0ebe035c4a58a1511e627dc50b897506521aa492d88a50f42497449881c11ed60e5a06bc07b0282035c50185b51299035e03d8077083201bc02b810702821c7432f80d70d3a0cf419588dc81af05dc02b81070ebe0124820801d004e008c03d8c9b01b601dc20c83eb0b3a189c037805505fe0c443008f1b020a035c71e4105911e1dd444390c300ae041c38e83e90d52495497c925b05e60bdc1c9851912da237c082891d0936146c0d59035150905460bb8049208201ec06d8141037e0f8478589370b6a256a08cc0571cd1012602b817700f601dc06d84030232257416080491e723cec2238aa908d233e441288150a2e0ff46fe800101761eec6c6404981b628240a88a0b0cbe05dc08c807b0282251c195868700ae100c083871d086e10ac0a983ab0ebe1d244f98a0d02be243c28984f71ef63e14630844708d220b441290e9102a0a741fe869d03fe0e4402491d082bf01dc08c8f0112b9054e06d815100ee05dc08c895d058201ec0a0894713660a544b881530c2618b20a9c0db1366282c504807b00ae041c5068765070e12fc477815303520dc4922415380f612fc477807712ba0b042018057121e02440e69071125a068c7848f07269a35fa0a8c17701b601ec0a08947038a066208cc07b0282251c1f081eb13f903fe20c807a81b7046407f80db0b2a01ec0a881410bda334a0a8c07b00ee2c6c35082b91981049621c842b0cf619fc2fa411987c203fa08bc077086e10ac2868d86822b253414a89b8821b253c14a89ba81b7036c07f410384a22f7207fc59500f606640a085dc81b70fac06d80ff0b1e1a046e640ff8b5e036a07bc057020e310c6228c4681b7090403d8057020e1c7403b83eb07c22c6c0a081c5083225344a5806f0cbe237419e832d111241a42c7868112720dd49b0407b81b6015c08380f701fe01ec3ad875907bd01ee06d83eb00f6081c1098495038a01ec06d80f71392015c083838901ee272403d821301b60fac1038495052613644bf832112ae272c1ba865f01fe27443548077058e015c083871d05da1a74444886525ea1b540f084ce81ff03dc06d807b00ee0b1c02b81070e921d043a3838100da08b207bc057254a03da03dc0f700f603fc20580571d1103fe06d8057020e1c7449e89c91b9616d44e289c320823c6c98f896913a2180431183910b720aec4e5897f24aa1af4452407b81b6015c083875b022e1d641ef8057020e036c3ac875b022e1d3434780f701c210e421b842b003a008c21892a1081601ec34f8111021a12ec257916109b614d43618f7b1efa04b41c68125073e057a07ec69f22c1037e4a58975052a26da004c5c10012178206dc9c707c6054c06d89c700ae041c03b8439086e007401180270d1e1a7c35184c1094e1d0c3a7916125420abc2bf86c300f6040c08a820505f20e743d140db81be015c083815102a603f40b1869f22c2036c38481f10ecd036e1f580df02a2054c02b810702c61a7c8b080e70b3a271c081843900520fa407f80db022903fe06f815102a6015c08381630d46271c9508077003a008c07f91af023201ea07fc15301be054402b810702c61a7c8b083eb01fa039c2ce89c725420074011820500f635942c480fe82c70f8c4e34153938e015c62a840b18b9054634a8a9481fb271c07e91610bfe19e41df40fd80ae041c1f58c47138e01dc00e80230c7e1acc07e8a0f0d464a842c4857f055e03fc03d8103022a081408cc2ad045504560ca89728207015c24940ffa54201dc036809e81fb0d244e340df938e015c07f8c5501be0fac00e80230692045408192a11e0e283c088867500f6458410380fd140e412c2d489fe822b015c07f8c5501be0fac25983bf0cfe412c07e91608207015c07f834918aa037c0838f79141e) (q (ReplayFast.packedGroup 6 0x96c2e682b317b50b868fd8cbe832f160c10d930d000a16f4150866506420ba41de819683ff0bb41708419045a0bdc05e8163043607fc16f42f7843628da104c82d21d2086c999820885db37f49c38cbe85d743a499942e784ee40e43fb861885c705ac10f8f3482cf160c0b3821b054200142de832705ae3bda170d1fb19f10b7e20c8d1507c24aaa16ecc371eb10b1e65d812319f10b1651393871a2105c622e8cce81f7048c7c840799d2615440238083080a49b403c910d210a209c412868b02de05c44058fff102a3afc970820301f63382161c03327d50afe0348d3484fb1b4461d827c857b110c7c842bb8332290a15bc441017630ca13fc27f1a290abe0648bb8815302a49c442ad8ba606a2155c21926650aa61028e770772399a153cc931a2d0a963918a6485474ba46c5429584a21b440a685e4844b161c1124293a37639ca13fce1900d23d0210ec58107c21064527419f982e20947ff8ebf102a4e6c101868b081a111c93588292132209c81691ff02de05c40239085010615441f38031251a4664073821d033e134a13ec6d1227509a6345868d07f108ae22d9293222d089e6638c931a7d03ee1f38033189a4c2407380fb09050896202926d00724eba100c45b0356080210bc44304ba02fc8ae421187e208362be82068413085470442078886173480e4205876a30fa100c45b2522406409741ff982e47e402441fd904a3ffc7c98f3d15e6085470a41fb8d8a4052074c03b017603a20f8c08523d507ae208912e834f116c0d341e5806e2fca0f0c54f27a9076e22d81b8809b05a4130902e803b007402640ef803a03ba0e9c01d1795074600e8224839300748ce41c7803a329a0e2c01d0a4d06fe00e91ac8377007494e41b9803a450a0d7c01d232906ae00e86b48353007491b41a7803a175a0d1c01d2025068600e860a825f007421e402b803a00aa02bc01d0b8e012c22f8225050e11cc09791350416186c3108623074e14c402b419b8b8e09dc0114199803a29a20cac627206506467fd910a82ff189c5f141778da2059e449858328b505962a4863b223a11aa0b1ce592852395a0afc82f27bd004e00984232171054e2058e670da2111c2348827219a040c67541418b8e05020a8c6d128b5050631182a482631754367854f1e2d04b689293ce81ef160c10d80f6824f00743fe8443044a049c5dc412589a2150c27f411980722cc208bc5cd17b5045613e820b1639043610f8a1e820f37dc2a48dfa820b137487d4101876e0a8207fd1f9245903f636885e30362294a07bc5e7000a0dac15040f58b1a2c72075c0c11e51039e16d82dd0029037e00e885e81b71ba421f934b0482458c51880d788761822059c6d1109102ae2089464813f3cfc0918e0280fb138c9c6407b803a0e84534906680ef3a549d1405d803a0e941044057803a1e9c75e8716809310348074029888e0174449402788a64c948e68ebf02e2320a011d1770471007602b810700f6012400e874d096e369c014401d8046197401385d911f20072014c0230052280c33689de8053008c334866713ad009e011865d00921a3c03d8057020e38ec8b0802713fe23e436f84b7142219a44ed40278046012403d866d096e276a011c04900ae041c01380230ea21d344da4023804e012403d8057020e01dc21c8437085600a403e875d0e8a15fc25b850d01ae072c6c385fb0db6008c84680db1efd01f601389b900520124347807b00ae041c21b842b07d60fa425b84bd0d3e12ac28689ab135e1d9c4d6846f09e64164346847d1ef6318c630899310624584356877901ce165c2ce89b28053012403d8057020e10dc2158431097a1d6c3a089af137212dc255850d13560afc29a84f31f1d009e03d802706460c940a0804900f6130c46e4027804e0124098807b00ee10e4014809f00e201f204fc04900ae041c39c874d055e0eac04f80490ce204c43478057020e23e436f80f70be603ac1344027804e0cd40244027804e02ac05940db982a3e62059c07b028202ca055c04900f601dc06d81410582106402a84ab0156250206dc049003a19cc6b288f8803b01ec03b8d7d003a027a013c07b0a0e009a03ec07d047d009e245804900f6015c03b8027028212dc05982c10156389206bc4370856143402b80d6815701ec024814107d602cc15480ab24c6411414a8118816701246d381c8815701ec02484b700ee015c20c806f02820aa467185ab141626241b58cf6804f012403d84b70986015c478848113b5008e00e802300f618fc47c805700ee027c0388cd480470124347807b00ae041c03b869f11f245845d88071013d0076024868f00ae041c1f5801d0046009c1578c9b0b3a0c1c38280fc809301ec07a80b30156015c08380ff0ec6129406d842b087201242fa80df0d264c7c38291610cba12fc20c80550e3a14fa07fc0db0092015c08383eb0c46167207ac0db016602ac02b81070ed63c6c3b240db816602ac06d807b00ae041c38e80771412282c4d9865f064e03d44f984190d3a0154037888f11de1dd40d7925d0fa224b422c89e681eb036c50480ab13660c9c02b81070e3a02cc505865f00f612944f3869d1112428443784b113b1037e02485d900ae38ea059c0ab0092036c07b80b31366037c16f82e113120d544cf40df81b602cc06f89f30092015c08386e5086e) (ReplayFast.packedGroup 6 0x47f44138829101642648a0919b1fda32fc8e292d11c320a54704407980b600140248155231e2b4c6f0942300922b4c6eb405b800a0124223805b00f2058c8fe817702a6065c10a8264832f209c405914104123a420a9c19702a505de22391fd104e202c8a0882d21d237f410d93331c1101e62238ad31d96375a02dc049088e016c569816323fa209c414880b213245048cd8cd480b7111c76582ec800b00140b1805b00f2067c0bb94291e7a47247c9419f800a016c0b18079008e0124a1482bd1f2207248428f8e80f3011c30281dd033e01e48e28eb8833f077422391fd104e202c02390850092067c8a08e91088607248e28d1283bb111c8fe88271016011c30281dd22823a4a0eec44723fa209440a85170b2a3ffc75f8261105a43a4413880b008e4214024914103ba110c0e48f3f04364ccc74041dda36e3e520bbceb1182a0c0a02dc00502c6016ca118e8c80b7224c41390cd205a1544112858304fa39e2002c04700920554002918f0c0a05dc02d8eb882ef01240aa80cb231e18148fd90c1012e087468b405b80920554860800582ee016c449882d21d2209c3e090cd008e18140028a27048e03dc7b44005808e016c0148595247a09842808169112620942ec804902aa00141628c01018e10a421791130c4218cc3a4874703b9001602380290b3646fc3468893105a43a441387c1219a48f4280838f01ca067422382470436160c07b82a1000a144418d83c305ae164a0bbc05b284639a209fd4291f31016e180804902aa464400d9395164901268fd81770092016c09f81f1042e11048dd8fed1971085e2208de723f6224c2c18ce5104e1ac415b90cd048246c476841f1a3f607c402d8177088246ec66641f180b601240bb81f117a647ec67241f180b6012402381770882058c84286051d9a0ab4768413f827e016c0f880410c0a39420f8c05b1c9e057c024805b1c8104fe09f81f114ee05da0f8c05b027e33c40af8cf3018633a20afc25d0c4a42ec10582e6827f05dc024805b00fe3b3c672804902ee016c0b1813f042a379a09fd0f71d9a066476880c31d8901fe5e9815b19ca463c678405b80fe016c0bb844123763fb40f8407f80b601fc2ec8049027d016e5c0817702c62f4c0af80470c0a224c2808829237e05a40ba90990916466c02d415f82ee056c03f85d90092110455a813f9ba6048c734407f80fe057c09f804902ee110410b829319bd085e1848bc315821e5203fc15f238a04fc0bb807f042e3fb4161ccb72456378a10bc25d238a110410b81992236375c65b8ddf0afa0b0a03fc15f238a097409f8bc30f2a3ffc40b88252352145c2ca82df00fe338216fc62505cd057e09f804905be3d04132815f17850b7e09f804904e605da153d46b0f2509ce73480390186161473a93eb033239c209fc13f02c509968f18e04827f01240bb813f02ee056c024844104ca2ad4739413f9d2248347344049827e01240b18197888e11a4416877121d2209c3e08247032d088e1478419045a0bdc5d3821b05bd04fe1398049088e0a9c02a84191692058c111828f00aa08b451b8e79027e29ec04882cb84862afa139c273088e0c441658ecb1dbd0b2e024816302ee111c16582151d9637a2165c447008e472484282cb03323b2c77042cb9d963b72153cecb1c8909ce139828f088e0b2c01d830f01764524153430fa852375a139c0491702058a02dcce118e63372024c17717a606742788273088e11a4414909900b60122139c27302ee2f4c147830f19a90c467658ce884e709cc180c4471d963a42139c28f02ee2f4c1168419088e0b2c5a48223146e02f41398dd685973b2c66a426582ee4f7c86c9191003600b412d85cd04c90a9e0918e9084e717340bb815b17a6464412d802d003608e41308ebf0f261e544059099009209968329258846f069c11b417782ee50a474641f1a3f632da0bbc1f1285205da11dc5831a2905de7488e7904a205da0f8d4291c8a135404281f104ba47142219429088e0f9c11d8163241e15448fe9139104e20a440e90990c4a466c1538cbe8477097422180cb04e507fe2a8816283e350a40f881ff02c608ec73494291bae0854132423b888e47f441490990476466c668423b888e08ec8fe41ff83e250a473481ff2296099674882cb04c907fe0ff831119a2374c60a8300862308ec44942659d264cec6eb423b90524264024c04919a907c622381f102c647f489c882d1c8243a410d93331c8507c6a148e6903e2011c3028893237e48bc01488250d1a098410182650b2a3ffc8e680e50476059e123816684774734063803b0476452c8db8eb884774524a238e4e83e308ec0f891fb19a107c644988292132011c0148595247a098441385010bb2181422383e7062205d40f883130b7e2fd49c38ce0847708ec90c8cd08477011c302844707ce224c8df922f0052209c4128829091609842ca8fff213247340b4831103e2442c2df831304762fd475c423b84b62c9411d801b056646440e693348627486466e431198f23332187ca2719a10c267f68de0860b106451b4191808e0642181ceaf238a336a110c5bf0351059e2238469105a1dc487488270f82433407b816680b700cc020844700fe016c8c193b3104a20a4110866d102a4264935941f25950c0661b8e748423202c10842f984b617341598c6485d3))))) (q (q (q (ReplayFast.packedGroup 6 0x7f40e2829f0b5e07243478673025644940cd41c996260a5c5b78b6316e10686221803b0bda026c063862302c215c4872813b20fe01bc2e380051cfa42fc0e282010342008c2e8867f00e213ea0e2cfc31e4a3f242a38796834306841488b1283433afc3ca88170a2e16bc59e8b430e422d020b0c443007617b404d80c721ca07240b0406f8c46184c037906704b60dea037c06f08861c440e4861304b6110c2e385fd23b60dea037c4430c26188c01d85ed0136031c037906706f501be2e38623038a06842f6861309ca14bc037820121de1312037c06f21de1324100c673004507160e285708337195427786430b1d065e0cd819683e343a4a06419b83e2066a0fece7d0552425c77e41f1986e067a0eed125211d06be10f821b19f9067e0028d62833700147534197800a376a0bbc4430d6105be0348dd682cf053c73c40278d921712002c893000a009c413880b2282357a0a9c43f0b8e189413b8259229e4cc45978abd0cf2082c0f3815282bb05ec938410d819a05ba013c10d004d054e13b90390402460207ac2bf1c6d00a60628152804f111c2058f5b01ea0574013815d0142059c01480f5081605dc0cb819b22824c2c40991930c4a37ac5f38ca51d01066e8f7824f1a0d065e68b8d352166053c685417782ba059c07a8111019a05dc749816f0816291c74841778816111c8a090b31012410c09d8fff10524734647846682df189413b8259152240e4168820b07960f54819861908b61afc38b40e78416186a014c0350816111c5ce91ef049e059c2058a4701ea05dc741402782c6102c0239085006a291c040844707ce224c91791bf00522094101868d0b2e3ffc0738027264a0bcc0b74177887e09047b486252476446c375819a82bb47bc1278167006a102c2238b9d02b905be13587cb0f92173c248863908e2207c3f34167a3de04d6122813481eb102c91988270f0e1814000808901ea058c0a490f5018646347348c931c1103d62059233104e1e1c915859921ea18040618a47231a059c13f8dd700d2031420c80f514a1059e8c68e6882bb38240348d0682a73bbc888828b0512117c0bd8021144104fe12c80c5143a2c7413a8021016a02c49dc817b231104d61278e668267437442d410ba5064f5a05fc113021621a2054c6d102ba43e2051c283030a03aa04cc78508b6011c7ff8815014a473413081690c3610046394079829e50ea026c5c71589012612280350a9e31aa016c0471ffe2054052804d2399001601680050882028c1578079013201240548133026a089c12e809d017e030c664413596920122099c0a90092028c016800508820abc023860516923382054c005088200b405180fa8093028c04c8079005a001422080a9009202fc649809d04ba3e62024c0a9000a00b4051840b08820abc0248133058502a6002802d0146102c22082af009204cc05482e08267138c2208135027e1e548e68169026600648de413f902e4cac7494135888203ee8d291bc814700140ac840b00910266a1180790bb20f8404c840b009200b40028441055e0b840548c9323f6345a04cc893104a2054002840b0092138c0168441055e1064280851702d2165409980191806026416082b9139d01e60168c87000900b62058005009200b403c80fb014601e473a922b19a1028e03c802d000a012405180fb981e374a051c079005a001402484e30882028c0e88dd2814701e401691fb058d01e6002804900f2303c016830e80f3028c002804902b2138c2208079045a03ec3de863081f7106410d8ae880f3028c024807915a6088c116841921e1028e01680050092028c607830e8147001402484e3088201e456981d123f6088a03cc02d270e32da016c0050092056403c8dcf000a0124050807901f60014024815900f2373c016800500f2028c1398162814701e40248005088207240168159008e138c2238c051cee08b420c813f104a3ffc40a80a3014a145c0b482610b2a04cc09a90e720ce18642f785ed0a2614542598ae6827f4f7c23685491e7d00b6002804902b201e46e7802d000a01240ac80790142138c1168419043628dc57480d5180a18c207dc1590882096c07d815909c6096c0e990e717d21182016c0050092056403c8dcf00f201240028047088e02840ac844104b600b407dc0d5013900b60ac84e3180a2f4c22085c7025e072412d919125ae439c016801b0dee4cc40b481c30c2a028c28791b30f261e547ff84770afa202c84c882507e603ec0be8d8b1a2503ee6c58d1880f3001403c8bd302c603ec739804700924724842813f000a1104a1481af1f2903ee002807917a601240ac803b180609040b180470882224c3029085104e43340a980fb00f1054e73a8e7104423fd207dc00517a6011c014859b237e1a340b1850102de48bc1c7816680f30c0411691fb285210641f0823b14ce508c67c40058816001202dc4d10a863c5c98a4005800a016c03c80fb00d2377207dc07900b600147f691fb198501e6024800500b6377403c80bb15a6054c07d8127238e058ca1481fd27023e3a0a9c0bb0bb2160c1f0943080f3016c66d804900b600146ee8ad302c601e467f919b182a1e0484c90e91052054c16e8d3908da4ccc2a58f751d0e062c74041539a723f547eb846d0a96062c7e84079858a39ba02dc005088e016c03c81630aa2) (ReplayFast.packedGroup 6 0x475c6d6404d821a05740f8801d00d2366c79c918d0f1a43a41228163003a43fc10d940d04c201347c141f1803a04340ae81f102c505768c2810c805704342bd81fd02ba043401580390b0a10440f58813208637ac414820122fe4fac8708dbe840310440349453242210440348d9283fb04342bd815d021a00740f8c1f11b3646343c3882726263df20f8c0691e710576086815d02c502460488aac83a3104401c858503d6086c9f5881105d63a020e7c5511c9504f6208813d0b0a465a0e4c24518d5071601c939e837f15542a58fb4821b04340a3c01d1d2d0436086801d02c6051c7088ecb1c9611140698551037e38820a3c10d038a072400e844d039e00ec8c8813b04b6058c10d8ecb1ec6090c98687cf21d220b49978f7b03324ce40a38f7c839f3b2c79c41c9838a04340b1801d039237fc6a5821b048a326470541c9839211340b18ecb043604847b18ba9193107266c78035026a022c3c4904303d63ce20e2c62504ee096481c91550416079c819861908b64ee489390670dca163a086d14b021906ee124818c835735246a88d55034300e40cfc58508224ebc0be419b882245fc6e94197849207920c8c14f27a905b601b8a7082d710445d54161975e35120a3ca451dad043600e8e97003a04340908e89006e04d476041418f12410c0f54129882245fc73541219a962ebc6cd40e7803a3582069c449089a388a068c5c708b60a34097407ba81e3672036cb531ba9015e201904e805710fc27181d08047110c12d802302aa0272011c44305d10076011828f0b16054c00e400383222914001912a804f051c6bb4023803a009c002843f0046015c27181d11a9a00ac03640578046009c00280571b2230dc7004057804e008c02b807b000a30dc6ed407b887e00142e38d4d196600c40d48db7081e0484227877b102a4c142ca845f0b8e0a1c310861b0c4601ec0dd83a708c5015e0118027000a015c73e85c7087e06a45e9821504b637d46f681931c5a2af40b6824301a5015e0028d4d087e015a036c25b02b210fc04e812901a9008e0028e6d0142009c002802301ce08b40d780d102520354036412982b206bc11684e30ad6495c2438419254239f41788ac914f60dcc09540d1800a06bc11680a101a201b2073c19f007645ea011c43f0b8e06a400280e7035e08b405081290326035451180b9004504a60028ea501ce00140d7822d004e171c07681292542106453d81410482300c00d82411cfa0de48328aec8283001409481af045a04ae12d92a108322afa094c005196635dc8cd879125b5039e21f85c7035202840138005024e064c0948eed1b6e3c7c0b58e7d0486039a094c0050252090c73e4129800a009c09380b9239a1e4c3e087a90142064c09480e78076039c8c841299aee36741ff8d83201a00448d1412797a6358a08bc15b020310fc12d91910036045a076c15b1ac5034e0fe83dd14562aac12d80d281cf096c01d9149157a42fc0fe8aaa817305cc0e7406f82863922013c005004e39b2036d2a10609009e1228027000a3a2a033cc0b1812196a030cb250036464202fc5451b7900ae6ed8d630176049a013d1d92281008e22980051a523bb478f8031081e0b8a00ec01d00be009a00ec023003a043400293ed0055008e00e80270046017e0028e8b000a2dfc66c4023800a47146b1401d803a008a015c03501121e2482191411d15009e00e85d9032e008c0028ddb1d1601a443b8cd880470014736401d800a3a8c002806f00ce00740cf84530106176430080051cfa09240a7808d0f1a1e148748fff102a4734970851704d2165c8bf8c5b006a086c0808f8d02823e1c2689385091a147427e910f0cd2009a00ec28f000a02e401d806d0886171c12d8a25040e45248c8923b224a19e42c793c900461bc432485770af24f7400e8129050200ac351805f00c22bf2036c28f000a01b405cc419254208b40d78e7d00e3096c165406d80ce0a3c002806d00df101c745406780ce17640cb8005080e46343c2884d0f1a43a410d812b1c26039c950804b08be3e142e3829b0336098430e80b50172013437c80c102d23e1c784844f09a2151c2924067825617640cb800500e2039c3fc816100ce45fc7c24067800a17640cb807108be04ac2e3804b10b60a1c8c2942b21d6186c037820b0e161c1411f8b7901da39f4015814f00ce2a4a073c45f0b8e090414380e7266104ae09585d9032e00146ed862308be066e203800525423e3402582450436463487f878d04c243a405a940d01823c22095c5d9032e00140958e7d04921fe40b0d17f1a1d04ae2ec8197000a04ac8c280708257188c2ec8197000a01ba038d17f1c2501be122917f231a086c7c68f0903e21e32036c06f0256068412d8161000a39f4311803b0886171c872809b0bfa04ec06390bf03fa15c40e281f30d721bc487e86430ce2086c56b8071113201b20b0c6230886171c023845304c218540b0812f0356066c9ec406d80e201b463e41a1825601bc31184430b8e116c0d3816104c218841058b2482c3001402384531d7e1e643ca90e9102e145c0b0819b84822f320b0c03b0886439404d85fd018e42fc37881fd0ce20a7c2d785ab16d104ae037862301c200ec22185c7000a17b483f90e5013604ec06381610ae2068413086151d7e04bc3cc879521d2205c28b8e7d217e)) (q (ReplayFast.packedGroup 6 0x36b207acda10a9236846d286fb087e1c740a985e8819b0334752871d00e2033400e8e7d024a093c21f81530df603d2092c01d1d5103d612c8b2c819b007403880f50266033409281908267007403880f5024a3a0412781330896455c6c28aaf198904ce69d92191c71049621f84110c9605f207ac0f5019a064407a8549026604920a9cc9d0e26428c5f74125806a386c7b4824f18d503d607a8d132432385a07ac4490a9200d407a824f18d632fc20b90d481eb341c90c8e0880e301c409280f5003a36dc6dd81338df604ca092c0f51d4a03d40a981250df639f4127871d003a161412c8b2702ea2cb2099c0cd02662992092c15301ea00747e081251cf9054e07a8f8502a639f207ac071003a03d409981c91b8e030c6d041c9819a4f146d281c51b8503d603880cd003a04cc07a81919d02093c12c8a3e82ab153c0c840f5819a4f1402a8155039205ac07a41c9824a3a12099c0cd0e3a516438990a326ba18fc09986a505a505567c98f6902a732948158078826f4b6c3cd9278824b093c0c64071824a01c473e813702aa3294127878904b2410c51f910303ae349c6948545164501c638e801d044e392c03841258e3a00740928e7d026e161412c8155049e2c9c0a98175a24a1c4a0aaccb316fe35320a9c71d1622077459341379f0a36740af8f870d9e134411081c8824b049438e801d026e1c64389830b209a193c892859f174104de092801d00e2104420c821680e31c74113931108d6209c41487872132054c01a8ca5026e01c4683928d1c11054e0d59219195d04de652821f1a0d049600e871d040604940a990a505a9049600e871d04060a3c2c583350d1e089c0928155103619c483090a50b961bc417f864f0d721adc2cf8175047a00940e68223026e01c40f4847b097a2a4a0e6c1cd03d105d638e90a5066a17cc0ba84bd139d05d65a78af103da2e4a0aac155097a10441124125803a1c7410183350d2e089c988846b104e20b43c3902d10a2049412c81750d8a19c439986f10d72088c74086fb1ed105d600e871d0406055425e92a10449049609d81cd02ea05545cc86c50df604947c942279a6e08242a4854f16fe38d20f4cb23169e07a4578422597122d743918b8a8447088c5418b0906be2c2a111c22306e60d8c5a2422395120d745434221805e00dc68741e18a9e0884887841d03c1088601780371a0e33bc0988d16842f2d745c38727171508262a785491f1d080e38c871305fa18fc8554201885210d20fec28f020501ae228806a81df006407740d3888e034a02cc02f00b107de346847883e300e480d41cf849232620e4c14f221d010e0198042834f058c788419989861a8c824412b876e04aa077c47501dd01367d38db31f0601347da40ef81de126a05cc0b9287237d20bacd131e3236820afcf850a8a3e1a0aec15d0a8a153c7a7415d9eaa15247a6415597322e5c3918b6082a729241528a62828f0df473e413394c629843968a4882572d545a5836116d501c60388e7c82533e349648dbc821b00dc85a40d1a79a4d9c299820e804f39f469680271b69017e6da805f1b6d01c620b84111a0d00ae38585670ed1007600e802b1d2d00f68738b06805700f4038802b003a043411680d11a1233ec121821b02550346015801d00e204341168199006204cc0698129043e105c06880d31e923b1c89f8dfe8253007401e8071033204cc06980310056043411684e302b2087c20b814701a33b2c068801d1ec61064121812915d2188c7c14147882e3d246ff930f251a058c84c8c05105205f473b40fb80662eea068c1471c4501c6038801d0056335a038c03d0bb228cc03880d1026600ac00e803101f608b4950841902a6096c0aa8219059505560188b391e71054e7088dff01ff161410c8243187103ee7058bbb1ccd034622185c708b604bc0d3862504ba4a440684071826600f4015801d01fe03ec038414780623d245c68f7c80e308b401892a10832051c10c807081f7007409980d3007a03ec7d48e210062105c10f8f35261e05d40b18a411dc903ee07d815f007903ee01e844304ba446c5978625003a04cc07f857d01a600c481c8277152203ec35c8fe103c6082c0aa908f0c32058c39f873d0aa20b340a9821303ee07d41b38dd91d3605cc55941538f8a20b49bf40ff9eda382c07f8e80828f3d1c79c939f1e91034606885f9211e5002099cc37007904564158124807b051c015801d007a32c401a811519f646343c4904302b904a61db8549223d00f600e8d61082e00f40948449021a04d47744129807a00740cc8e9a822b00f4086c5d91466054a032c03f082600bc89180651079039e01a81c8807b00f400e8e98807b039c086801d022a04a40f880e70056043408a81cf08be007420b821f03fa15442a781630266091487f8f5b107a098420e803d101a340c7f38ee702d205143bf41339e9239dc0c388830c4604ca0fec1fd231a434c8a241fd803a3ce20f8c0e70056043408a81cf003a112420b8f5b1cd5073e00e8cfb231a1e24821803502bb07ac686413d829e39ea086c02b021a007490c8dd8821b007466b40ff807e28ec20b80fe805700ac0a3404d88920792015c10d042a073c0268039005605048c6402b821a01a40ae8163039e0134015801d027a3b1a0e7c04d021a05740b1801d03e20aec0e78daa83e3) (ReplayFast.packedGroup 6 0x50c78c406180323a9401e806115a600646b3801d007a006403080711d0201dc0028fa880ef00dc2a786cf029e055420e910e80e32b4c6d08f8f1d02059c0388f3f266e434c03b407195a63684034889480c300647528019007a007403080a500e236fa052c0611d6e01c474082711af613540984075827e3cfa030ce81010e09c403a8249000a02343c3882700ee01842ea8fa880ef4c449428f8e80eb3a0403a805f00ee04fc7aa4079827e3b3203bc44b006e055203ac08704e23a0479f8f8f00d21b3c0f0406181563f4a02fc13f1eb9006602f8019087e018403b80a50df600f438e801d15a605ec0ab83a11cfa0edc5b68d63072a39f400e83a10492039c11a8fd901d62c0c10c8cd880bf017c00c80a501da04046b1405f80c201dc052871d003a39f40928e7d076e1bec5b6806f01ca2a8200cc077014a39f400c80610df600f438e807515a636d402f933d115640b40a3943a80eb1bec03a80711b6901d673e8545267a22ac8168c2f287500660308077014a1bec01e871d003a021c03c8e7d076e0334124818d01f604940bd8c891cfa09241478b6d165a3a547cf90111a4e012c060910101d6479411a8b2b021202bc00c807481f739f41db86fb0e3a007407d81258e3244a4a2c871321460bf431f82ef025503ee043802715422db4072c1cb14c901e60308077014a1bec7c2815f1cfa4cf403c902d115501de05280771cd9029603086fb007a1c7400e8549024a029407d871922521c4c9ae830d06fe061432886a7093615ac07240a582660494030803d0e3a007407d871922523274851935d014a061409b85490df6001495b8d1d105a214499e8d0881cb1c740ba8b5916762ae45c783b707760b64131868d01ca1db209bc4550066104c9d9857d040237ca07dc133024a018437d803d026e03ec37d8549173200145328d0903ae0edc5b6413780aa104c20c8b8a8267049438e801d026e10fc099871922523274a2c90a305fa17d4002905d02563d8a09bc1250a92018422a86fb000a3dec942882d10a24cf47b14133824a018401e85490df611540028a65017a2ccc6cd4125824a00f438e801d00ee04cc052800519f504ce03b812500c21bec01e80fb19a10496018819f00ee001479c40a58182029207dc0c114c9039e3268b2c814b1c649ae81851e5101fe1bc836d0e6901860928061007a00742a48449166606840388da480c300f400e8061027e3d4a030c03d003a018203bc13f007901c605e802280c3068409f8f42807b00f4752803d00e21c7400e80e700fe1bec052807702b639f41db806102b64d7412d802302022db487381c10ded01de37d871d02661c7400e8e7d076e03ec9ae807716d903ee59f9459166d039e01e80e71bb503d665290370c75039e01e807f014a30d46b140cd990a06ec5e840a5807a01c4736407f824a00f6038801d019a00f403f8bd31d02029407383b701ea385c66282430826086444082a081eb2ebc689824316f9039e2258f3f01ea3402052cf971eba38e407d8d3a80ff00f403f80051c4501fe052801d019a00f403f80e72296112c09b92852466104c6984137904a3ffc8238cdc81cf099c2258f8f250a20b4874863b1d010296038803d02ba392c79f407f800a3eca01ec0cd0e3a00742a4844901ce1bec0528bd300fe00f40a9813701ea32f20a9c5490e3a382409bc3b70ad605d201ec4490a92099c09b846b104a3ffc615918b02d205945e9815b19ce096c01e4137a5e2411a03fc0cd014a2f4c038807f1bfa32ec01c841302fa0844413407f819a0294073801d026e056c37d84490a92110c38e85d908d6209442692790322054c03f413780e21c7406680a517a6056c07386fb0a92110c00e8cf9026e3b140a9c25b0046054c87381ab83862c1a052c0e7019a02940d586fb08921524221800508d620b44288e0b076e07ec39a41ab8892110c7658267089205941338f6518e24c54769882518023ffc8238d06814b01c46e98071019a039c05281910046031c6684191889203d2052c4490a92110c38e8f3d262a20947ff884d24f23b146008cf9007e04cc05240e788920334038801d03222f4c0738e1b199203d601c81aa81cf00745e980f501ce2f4c2a48d17007e105c15141ab882608349d940f59e86381c07a8d0483230334038801d1cea112438e80051ee60594099c2610886096c2e682070bf607cc35c908e81cf03d467040cd819a039c6d08baf1aa1039e03880cd003a039c09981910186385a0c8c44b0e3a099c8c68b330f1a43a431d81bc8267030c79f40e79f2e2ebc71c40cd8e3a01c400e85490892039c0668b33026606aa0bacb9928b22d82099cbaf04ce15242248b3302ca3652066c01d00e20334073843f0266351c37d84490a921c742358825109a49e46b8856b02a72e6485193ac826701c4224854908d6209c3c38ca51ccd039e2248549026615240a980e7175e36920a9c1a11e850336038801d019a054c0618f5d1b8e3f4c0248e3882a7068406641339c0e2ccc6a940f58a92104c01f82a31ce90336038801d04124c4423588270f0e033479f918d1b41033600e931100e20824066846b105a214441387870df62ea46118d9f1b2a4cf46c640cd9e86369470d80491f2501c603880cb004501c60668d63019a007403880f500721c740d581a11b8e07ac40488152352))) (q (q (ReplayFast.packedGroup 6 0x39a40018027011a2f4c38e8e670de61b340334027804e00ac001808d17a6031c38e80051f563a0c37986cf14c5009e04680030056009c5e980c70e3a3e7409b402794862ebc123802717a6026436592ba81334aec3668e0c811b0234739808d1cd202346ad802b23e20262055c58127b5026652180051bfd02462238405259a4e42046c08d005602440028f7e812300ac048808d819a357c04680fb00550236431802b9cda00ac5e9808d1f7e000c38e8e7d0d9e2f4c37980c714c5023601580c700062f4c38e8e7d0de64b7a033c58107c22e8a015cea71ac6000c73e86cd00563a2a011cd630b0202ba001c003230e008c033807b800a3762013c40b004d019e033802280e7001474f4067800a11347658e88804f104470840239cda009c0638023004e2f4c001918700ce3efc7158f851f3e114c023807280cf3a2c74b8e7d1d4e092c36884072575009e73680271ac501166a68da9003a36ec03d91c8804f009c00180450276019c26e8c051d55019e0a38045804e000c73e801d230e3aa401a8249011e1e147ff8e9715e6376a015c5810155009e013802b1ea236447a98f451e76094c40c402b804e000c8c3802b1b7235346d48dbb04ce01ec303402b804e000c8c3802b008a38bc7d18f8903024722022c24d008a21c4453857d042603b2015cfcb049a00aa022ce1f1032384a015cfcb1f4a1dbc7c54027811a000c2e98027011a000c8c38e771f9a3f0c7d38dbd1c66093422980990251009e2e9845b230e1c2c4418a8b041e0a140138807020a125c01586450ca6195c033402791061c2c2b28fbf1b6a3d346428f9f1c56009c06b824d0fa605a4022402d88a600b2015c1830aca08ac22d80d1079e1a8c01540d78aca08ac385823707a649a418b408d800615948c38ea71ac639b47558e971bb60934385888308a639240a285d3011a00b43c240038002000c053c0c70045028e226943480af03ec6b1404d88962cca01bc13503c9000e01b800301de0014539804c806f0004001812b006e03ec2b7801d10e6104406d4037807a03ec00e8873006e001402b80a30a86065c74040a3827a4f5202bc1971ed9000e00080031cee3e347d3801d1f9e00962038118800715bc012843f0dd24eb45e4801d0bb239f402b8f3b1c763e2c7c38f79127632ac2cc8003263e2a74060804b0146449438d821b01e2042c57d40579cda39f46b1856f087e1ba49d68bc902220074037824901ae100c90f8cab014e15f4060804b1632015c23b850d099e10cca0086dd0169029e20380a681af1ba421f916301ae16ea012c0250249029e70f80a71f410496745847b1ac639b473e8249022f3a5c01b8c4f011d0096745856f02220074092811702f6012c88081df01620f4c0998e6d028e39f46b18433049204342dd84770afa08048938751046a132401281388267498402b4117828e045a092c1470182045e08b940f1b2236ec6d491c91a99045e7368e9724ce1e147ff8ddb15e63aa2085c3d3036e498405840039e7636747bc8ed91c26092400140a7a4ce1e147ff8a451d923b8c5798ef0808b3d84046400f88ae151c2688a8f008a210c2e0800e808b05cc2688a8f029a210c4258fff109a003c3d9919f264a029c29285c30366011492d839107650426224944a81cf00f473640b98816104479c40018172000401e40b9800239b2057c3f5259100060578001025502be0008e8a81230014208917f1b5d00060a08ea700f200040578eab0ad2048c1f085810212039c048810b0882138c360851308ee1b14a2091ce812305640c980b9012228b2085c19301722aea057c13300022f4c8968d628143312470f400180023a440008eaf00f207147538001824a054c00080051ef5000603c812502a6045c08580af262a209400284d10002028405d88cf119a4a1c0aa4001889200046f88bc71c11000698a88270f82058c83e81fd0001042e03c8125022e042c05741559f024cec708410b818e233c466810b0a8629641f08a5d0bb6298c2b786f282a704940a0d1d700f104de3798a62826706bc11683e10b022bda092c1251d1501ce2c3824700aa0f84203914101da086c5bd92bb102220240f880730ee220543358a750b7a2c7c1fd41259d4639f4368824b0b0e0f84076821b024a2c9c5d183311fbe50645a88369153104962c08a5d14c645e47db4117822e04940954131800a366a095c0051d11049608b812310c6001409041179ac644b47454109a3ce347a080c0051d3903de12580f681f700146b040018436160c006800103e903be0028db281db160c95f40eb82e62112073c24b1cf903961a683a8804b009407740af843602ba066cff90b7e033203cc0791d49033687f80ad04c2078c95840af87c208b411740ad849a086c91840098b0e00e4004939905ae0b6c0fc4009848e161c00440ab806e09349f49302814b086c0e74079800a3a6a03bc03308264eca03ac1631e3d01c60ac84e3087e439404e90e701aa1bdc05681d280c3001400e8e9e80bf007473a403d800a39aa00cc0191d4a006401e805f15a6359c01e801d027e006474080711ce1017e030801900be045c6b3405f803200f400e8e8100be01c6124800500e24b243c38827274a3eca038c0051ef9017e7408075006e017c038807700d23b340a0886080ef04fc6804071882648cc41380790f0e) (ReplayFast.packedGroup 6 0xcc9b28dd2803300647f68019004604ac01f801d038e010c002887300b206fc97388270f0e0154933814901863dca02ac005003a030c6d8404382c6031413a82590b9a273411c8a1d009200840f380b5086615ac8c4843f0bfa1434243858e807f04ac00c803f0086104c02a8d691d6a4e04413878728aa499a02ac1091a46359a021c10102c6031420980cc807f00fc002812b1d3a00142098d23014e05fc05585551b6500fe00c858b1436058a00cc12b2432006400e80a8803304ac00c921900a9006603d812b0046006401f8c8d09ba15740b1825d088200cc20980df0086056499c807d013a006c23b8b2526120ac415a880b015d010e0028e471d421554800403f8256008c00c803f09ba11040ed8072807f51240804019804604ac209803f00b64c2c00e804316fe019400c8df92702209c3c392670292383a00cc4132616019400e801900664ea49d2857d104e20b48ab878710a2090493385f700da4ff46fd8def0df601fa036c54b020d019600e8df71c724e94413878724ce0524740404388264c2c00e8019087e00cc02184692306209c23b878724ce15ac90d806c8087104c985801d003206745ff8add0ad6010c0328241087e00cc20993a9274a15f441383ef1a56140c050921c80b310fc045403f804604ac209805b2616001400e803f1c4e104c21f84dd274a209c2ae8d2a807f104c985843f09ba113401f8add1e0a0304067855d00b2058c20c81a514990306209844d261610fc26e85611a564ae202ec69100b9008e0118fed018103362ec821c81971b2c912841f0bbd031e2a78b948183030400e92191bc248640958033018e513c6ef40558066377c2248054818f04ac01180c1018e486406680cb003a00cc20992d107e2410c41494651bca189c68f40cd8256104c019801d25a20fc4821882928ca44140bf8dfa818f03040958ddd003a31d475740a98186378a02ad16d1bc1008e095841300aa0074011930b015200a40638ca92425031e00e8d231cc102a6002801d1a463eaa011c12b00aa031c01180a9000a007401984131b5a4f0c2c38dae815300740198dc1289e36fa011c01d1ad2008c8f480a902c502ae01984130155031e02a801d0256031c6b4802b2895031e02a812b018e00746b48033082605fc2c283f1208620a4a3293651aa9031e02a801d025600cc6a793651b810156060812b0826162c06380550186033406180050066286c9cf8fb2819b398c97e9214818f03cc09540c1825602c45bf8de280871134021811b18323b52058c0c3025502be01f877d0f264a34a0e92c6815335cc86c9104814f00141678db0814709447fa408b8dd218a404540a1807e112c0179233247e4c8c41280f905923ffc3dc81d880ab001474c400f829a01540074099a352102c8fb408d800a335a045c5cd287d01be01790f280b748646a240558d96016a024c275163a00840584045a46a1e1c413878d0a7a160c980932e806f00147c040358faa473a011c0051b55000e01180030079009e22392948047000c73640198892028a001c01900062f4c6b1813100322f4c01180c1009643ac00180991ad5000e001812b1d16000e01191870182012c8758873006e00640138003009a39f4124843f0ada1ba49d6806f022d009e024802380322f4c0118027006a00146cd8e11186a3e0201ac0190046009c01a8bd30b223b2a01aca4b004f008c00c8bd3004e36747c582451c26086c14c80471ef1009e00c8023008a049a011c0190046009c002801d1d222f4c0668d9a804f008c00c8bd31b3a00d400e8e9126061e343e290e90a7a03dc73e4023803a00645e980d900463b2c0138db88047006400e802317a63664045402380322f4c01180050242008c00c8bd3003a366400e80d903c9008e011801d1d4d008e00c856b02222f4c00e8d9904be39f40018055003a13c40ce804d07c2008c2c0871d036a072c5878a6d16422ab41d8855b10ba497200cc08d018e00ec8a480030032012c04680c721d618b200cc019025600640028baf1bb1023600c808d025502660128d60811b023400c9187024600744108eca811b02346af808d1bae023404c8c351d250266046801d019a3a42046c08d02c20062046c01902d6066a045c25f22a5006600c80c7007645247458e7d04863a8c73e8ea7254e2b92026c633003a18c2024d45d000500667458019003a01246dd80251b51012600c8245003a4b243c490430092009474b4049a2823e92022c08d1c62009470f40198032358a013c18122fd006673e80191f123e1491a85830f1a14f477c40199cfa0914964878d0a7a009c0a78019008a3be40c09196808b0fb48bf40278f8a43a429e80f71f7d00660a792c90f1640a408680a90301000e0018e6b000a39b4001c027003a000c00c8049008a2f4c8c38005009a352c7088e271c16112c0cb404d809a00145e98d6104ce001409a803501161e343c290e90f8a3ffc14e9017076e00348068f62809b00145e98db11ee63e04124816c8093009c0538045000a000c0138019230e00740248d4b1c42389c2a7804c809301140028003004e00746b080050132099c02480f51ed902660248fac808b01140538026808b009c0018019230e0074022808d0142384a046cc351f1607548bf406781fa06c42128f1708c900ae22684491aa1009e0138e73004e)) (q (ReplayFast.packedGroup 6 0x1dc03f8015005b00dc56780a0802b005402b80350142000c073803700f601c412385d30192053407583b500f200e43858563005a219c3e787bf01ed00e606486f307ba02643db403580ae000c01b8071008e174c06d8079054e467a00ac0e900ae02841f2808300da00dc03d80470b0e00e4203942f10222024407853d102a40a48dd90bb012e145c970842903c6082c09d8597002a065407180730d9603648b484250b8607dc01a40e994ee015a06dc4410351026636686d10131036636585de81af160c81282950ef9004e60a804a800f001c00940d584aa023a002c005028d034e00281ae81a300149f340cf800a30ba066c005176d032e0028fca8193001473e40c7800a2f42061c0051b7503060028db88173001463640b5800a3c8a059c005181102c60028c94815f00146c140ad800a36f2055c005192d02a60028558814f00147d140a3800a3c82050c0051d4d027e0028f52813b00146da409b800a321204cc0051f85024e0028db6812300147e4408d800a3e22045c0051ef101fe0028e8a80fb0014754407b800a3a8a03bc00519b101ce0028eaa80e3001472d406d800a301a033c0051f1501960028fc680c700147e04061800a3f3a02fc0051e9d016e0028f1c80b300147244055800a3bc2027c005183d012e0028ee2808b00147d2403d800a3e8201bc0051d2d00ce0028da8805700147cf4027800a3e9a011c0051b3900660028d90802300145ea400f800a376a005c0051be90026716800581620184080800923ba008c004800b001e375c00c804b000a093467a8f81231a016c02290ff043602b47fc878d0f0a152c2aa8e8d04c2004421290e91ffa3df47c1880702e20a840b48ed7035a0472011c00f00320a3c02a400f801600646eb80691cd1002e004844d1e9604aa004c009001e009c00584492841002e0058411004600ac01c93648057074404f40238032000c9208efe8017008c015800b089210440198543286d00ce22484111cba152ca1b402b8b02104400c8a43006e377a011c3e1082200ac224801900762f4c0648a43004600e40cf81eb286e3a1c4048543102a095c7b68e0d0a2e026c02f859508520652011c01917a6290c208801904ae025c09d80230b0200e4128819f00ca2c9c3138eb28057104400c8e8117a634847564027801e161400c8a43001200ac02c400f8012003c00c828f0006058c0028f7d2626209c41690cd0f8243a4013400f801204c401980051e72001401e8e8f003201a40b18e1118a6315c7bd800f1ec500f600c8003200e3a3c01e80190006018c2c1804e80c700640b78002809f006403480d32376095c04b8429085e04ec0278a9104ee01c2027c04f00c63d8c0598ed680c7102c04c81150da23a12027cf7b01323e4a01ec5431d1900ce002800b1e71009e07b807280471b4408a400b94ee0062004c0230012002c0918033082249040138019000607fca1b400b87c20064011800300c600240988e8d02c607fc01e84030172102c62c82470436160c1e894171f023e0c07485631c222c8452b85d30016024c0d1403d8032000c0ff8163020601cc368814d00cd008e01180fb0012160401e804f02c607fc2089027208620a49bd9027208620a4408853d003201a406593ef012238a40bf8e26809f00641f08581019200ec0888565241201b412b809b085210b42179119009e309437980c71d0d013e088828f04de06241ea8a552686060c9ab88ad0042013c0cc834318820bc2036c0190192094412b8a3c807b00640118069001200ce2088581000a00dc710400b8016001476b4023803201a400480051d1a008c0b181ff2212160c2358827052a3d8a011ce8d000a0064147826f00d2062420191091ec611a42c1825102a1002626e800908b6008c019944d026100ce00c8a77006500de01c93b6806704c400c8069007200149b28d4a801300cc0368009006e048c01b8005175e389a004c07702460014081803d0012376203bc5c102c600147b18f390436028ca0a945080e700147b1406d803229dc098940f014d00ce036801900060a3c1378bd3000a366c01980a680e32fac81c406d80da00640018bd322ea01c4a0792bb0d8a1b3418f8d6c80e300645e98d5e80db00645e9825122e901967468eb11bba407c74c405f9eca383480f8f7480b73fe420f8b3280ab000c0b140338806062200dc0bd24090066095808d006600645dd801a804711040dc401b80360064147812300f5006e061801d19c2018402f801900b601cc011828f089601dc2be801b01aa01b200dc44b00ee15f40b1843f000a0a3c2e681c704b6019403886eb0dd2419417883dd040a06fc00d8c030a122c340f78b468047001400e8055004603fc7b940238066104c22592332306209c23b880b004501ce00c807302c6001400e807d1f5a07fc00e80051ee60ed4121912080fb104c919882d21d2058c00282ab1cf501ce030801900be01cc0028a791bb101ce002801d15a602f474f844b00ee15f422182f880db10fc2e6825b05660194038906480cb17346c4402382b610fc2e6825b23224b5c011925880bf030c02d801d1ad5016e00c8005003a3a7c0198413048a453202cc0392769010e3668251257500fe8c48353025a402a000c62d0001008e873801b20ca06ac90d40198032008c058805e804704ac00c81231ce6) (q (ReplayFast.packedGroup 6 0x26401c8056800b0244000c07f001e0004091400381ce00060078009005201f40008059000a000c0a180c88007001c006800f0012000c01e84d7018a001400587ad0f162184064400d801e01a460a80768017003c50e8049068a047a003c00f00fa0024001887300d201dc018800f00d201dc10f8005010200045e785c104a6160c01e804b0bc2001c26b87e88013003c005806d003a0024051400b80160074008807c8017002c0064011801e0014043826d01b5002e007800500d201dc00993c100fd0026007800500d201dc59481a6800b029402b4001814a00140088001003a002a000c00f00d201dc05280050046105400080ad0192010c0604005800a0074016807e800b003c0348077005e02940008015000603140bd89cd04f2001400b862b04ea4f2c120808f0f1640a40044017801e00fc00ac00f00d201fc950888501b50046007817b1dde031400180a5000201a403b80ad0186024c37d80490029002e041800e80130284039807922d201ea000c0a500ae000403f80a1001e01a468d40018002138c06f4001801e029400080110016062c00b8009001e01a403b840f006600ac0d380ed0296160c5e080c8802f0004008800b0027007405040098012003c034801300ed0026007806900ee087c0044013813a02bc01980e90082035c0644009801e01a403b858300110046007828f0b1603140bd83d50ade09e494d81df0026482a005c00b001b0294006400b81c6003a000c00f014a189c31480010006002a000c00f019218a431380a500d201dc00280170002025c03a802f01aa1e2c814801121e62a3c05a4011801e016c13680628003003c05286290c4e03140bd83d50ade077c03d800f00d201dc00084d100ca01bc0494001801e03140bd8279051e162c03480770002004400a920b0df209ec0724001801e031413c828f0b1601a403b802f21e62b1c055800127fe482a00bc6290141004e007806904f60f348ac400d801e002e03880a104da01f2004c253005e48d47fb800d0f11000e00780b3001600240c3845d00260e842b28019017a006c02893d30006007c00b802100ba036435d823d022602540ec4019804e00cc00480c300461f0c0128018804f00248c380770f86009c04f80452022019a013c7c301ce461c03b8521006d0056061803300d60302009c00b0f8601343e1918701a608c40c38565021e139c27487c3230e002c0ce8519045a2a9c5788b0300262c0483d8acb002a02a401a885715a2222c8ed92f705fa418457f40158e4a2bfc33886f080271c841c192ad0151002e00a82410026461c2c58009019a009c02383330015011e2c5828f04bd009e0668a25146a40ec06340158026162c00a88a1048e08ca00ac013230e0bec183858b051e08a407080530199004e8c38027002614640ce81870e3a159c251849f09421f0c069822d25422bac5528a6b15c60cb406e80a910ae215444587b125ee15d400a8ac915da0e1484d8ad4804f1f0c2b3871d230e061c0ce8519004e034c116841925422bac5528ae315c202a442b885511161ec496a82f305ea0052013c7c30026061c2b3871d230e067428c84ab095e034c11692a1154a29ac57180a910ae1e8437683351591004e0c3856708ba004c29b84e523e6461c013869f08321224263402788321332009c1870ace14e4386845d1eee02fa005c2e50162013c04d80b922ca08ca004d467003a47a40c384730042097c1a340038e2a063c0464001816e000c00080090a8e002a000c0b7004e000c05d845f008e0002001c00f08be000c03b80270026032c018cc15014d004e007801300622b4c067403189e20012009c00f016e00c400980d109a22b4c04940138062000c03b800f08be009c05b80bb0026017c43380550b820184213803280c33fb4081878f019101560618fed0246019a009c45f010a004c0618ad300a9004e042800300ee0184569801280c3000c03b8bcf0065017e02f80331e06030a02fcfed000100c600180770062003c22f80890f12426402f919b0089017e00180770062137a001c08b0005009e01380b700c2026407680eb1d86017a076c03d0a8e069a075c0b700c2007407480eb00ca148401d40eb80c2151c038406180c2024604c805680c300dc01380e7003a01f401380030a4201da013c00f003a02dc05d808b013201dc50e834500c2011c062813f009218a40b48091004e02b40bd8ef3194605143d59030808f011c2a3806c80c3003c00e80b70176019403085470c5204fc03640bb8a8a01e405bc45d001d026612d800f02ee0262052cfed001d02361d280b6811701a4007403b807601da029c2191585005600a8178801700540054009802a002201dc00f00d2000c038803b00ae014c05280c880a7003c03480e68077003c01d8215148500ee00780eb00760854046403b801e01a4001803b0176014c2ec808b00ce0f8431685830b46451a075d33b001d03a605785470125038e034809980ee007404c807c81b7028401b801d192601f203ac07504da0192007c015001d01ae2e0806a81b3139c35d812e8133305401b4015802a01f403f901f006d025e05780c104da030a041c0c3192600ca036c0b51926069a023c07500ca40fc01e403f818a096450e8b1d009200840bd803e801b0034867403995b200da01acb170151005600e807f16fe) (ReplayFast.packedGroup 0 0x1d80030002091400240018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32780 : (runProg 6 (evenMask 217) (s32780,get4 s32780 0) p32780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,(R (R (R Z6190 u10 10) u74 74) u94 94),Z1791,Z1791⟩,⟨Z2806,(R Z7110 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3840,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1187 85),Z5085,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6600 u99 99),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2981 121),(R (R (R Z7243 u10 10) u74 74) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4144,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),(R Z5413 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z6824,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3234,(R (R Z7434 u94 94) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z755,Z4436,Z755,Z755⟩,⟨(R u27 Z1554 27),(R Z5779 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2553 52),(R Z6937 u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3357,(R (R Z7739 u98 98) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R Z4764 u8 8) u56 56),Z1006,Z1006⟩,⟨(R u37 Z1881 37),Z6270,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2858,(R Z7139 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5189 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z6656,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z643,Z4212,Z643,Z643⟩,⟨(R u27 Z1398 27),Z5488,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,(R Z6853 u99 99),Z2398,Z2398⟩,⟨Z3267,(R Z7465 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z781,(R Z4500 u56 56),Z781,Z781⟩,⟨(R u91 Z1592 91),(R Z5857 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6996 u98 98),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3434,(R (R Z7771 u99 99) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z4827 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1940 101),Z6488,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4012 u8 8),Z384,Z384⟩,⟨Z1243,Z5321,Z1243,Z1243⟩,⟨(R u108 Z2268 108),(R Z6739 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),Z7301,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z675,Z4284,Z675,Z675⟩,⟨(R u91 Z1430 91),Z5584,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z6882,Z2435,Z2435⟩,⟨Z3295,(R Z7649 u98 98),Z3295,Z3295⟩⟩,⟨⟨Z811,Z4564,Z811,Z811⟩,⟨Z1628,Z6038,Z1628,Z1628⟩,⟨(R u37 Z2703 37),Z7024,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3489,(R Z7806 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z174,Z3799,Z174,Z174⟩,⟨Z1148,(R (R Z4898 u8 8) u56 56),Z1148,Z1148⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6545 u98 98),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2948 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4076,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5373,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6762 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,(R Z7360 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4360,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1507,(R Z5734 u56 56),Z1507,Z1507⟩,⟨Z2465,(R (R (R Z6908 u10 10) u74 74) u99 99),Z2465,Z2465⟩,⟨Z3311,Z7687,Z3311,Z3311⟩⟩,⟨⟨Z829,Z4620,Z829,Z829⟩,⟨(R Z1658 u94 94),(R (R Z6102 u10 10) u74 74),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7050 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1822,Z1822⟩,⟨(R Z2830 u56 56),(R (R Z7118 u94 94) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3859,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,(R Z5134 u56 56),Z1193,Z1193⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6608 u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R (R Z7248 u10 10) u74 74) u98 98) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,⟨(R u91 Z1385 91),(R Z5439 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,(R (R Z6830 u94 94) u99 99),Z2371,Z2371⟩,⟨Z3241,(R (R Z7445 u98 98) u104 104),Z3241,Z3241⟩⟩,⟨⟨Z760,Z4452,Z760,Z760⟩,⟨(R u27 Z1564 27),(R Z5784 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6943,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3375,(R (R Z7745 u98 98) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1036 u82 82),(R Z4772 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1889 101),(R Z6310 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2900,(R Z7144 u99 99),Z2900,Z2900⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨Z1231,Z5209,Z1231,Z1231⟩,⟨(R u108 Z2256 108),Z6702,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z650,Z4228,Z650,Z650⟩,⟨(R u27 Z1402 27),Z5496,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R Z6858 u104 104),Z2414,Z2414⟩,⟨Z3274,Z7476,Z3274,Z3274⟩⟩,⟨⟨Z789,Z4516,Z789,Z789⟩,⟨Z1603,(R (R Z5962 u10 10) u74 74),Z1603,Z1603⟩,⟨(R u52 Z2650 52),(R (R Z7001 u99 99) u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3443,(R Z7782 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3747,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1109,(R (R Z4855 u8 8) u56 56),Z1109,Z1109⟩,⟨(R u37 Z1960 37),(R Z6510 u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z391,(R Z4028 u8 8),Z391,Z391⟩,⟨Z1247,Z5342,Z1247,Z1247⟩,⟨(R u108 Z2272 108),Z6746,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3168,(R Z7335 u104 104),Z3168,Z3168⟩⟩,⟨⟨Z685,(R Z4300 u56 56),Z685,Z685⟩,⟨(R Z1469 u21 21),Z5602,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2443,(R Z6891 u98 98),Z2443,Z2443⟩,⟨Z3299,(R Z7655 u99 99),Z3299,Z3299⟩⟩,⟨⟨Z816,Z4580,Z816,Z816⟩,⟨Z1632,(R Z6060 u94 94),Z1632,Z1632⟩,⟨(R u101 Z2732 101),Z7030,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3538,(R Z7811 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z182,Z3811,Z182,Z182⟩,⟨(R Z1169 u21 21),(R Z4933 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6558 u98 98),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R (R (R Z7228 u10 10) u74 74) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4092,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1330 u10 10),(R Z5378 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),(R Z6769 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,(R Z7367 u99 99),Z3198,Z3198⟩⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨Z1512,Z5740,Z1512,Z1512⟩,⟨(R u108 Z2473 108),(R (R Z6914 u10 10) u74 74),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3315,(R (R Z7695 u94 94) u98 98),Z3315,Z3315⟩⟩,⟨⟨(R u18 Z894 18),(R Z4636 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6126 u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2781,(R Z7058 u98 98),Z2781,Z2781⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R Z4716 u56 56),Z985,Z985⟩,⟨(R u52 Z1830 52),(R (R Z6211 u10 10) u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2840,(R (R Z7128 u98 98) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨Z1202,Z5146,Z1202,Z1202⟩,⟨(R Z2193 u44 44),(R Z6619 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7254 u10 10) u74 74) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4176 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1390 91),(R Z5460 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,(R Z6842 u98 98),Z2378,Z2378⟩,⟨Z3257,(R (R Z7453 u99 99) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z771,Z4468,Z771,Z771⟩,⟨(R u27 Z1571 27),Z5829,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z6974 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3382,(R Z7756 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3707,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1040 u116 116),(R Z4786 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1894 101),Z6332,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7150 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z347 u69 69),(R Z3976 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1235,(R Z5243 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2260 108),(R Z6722 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),(R (R Z7281 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4244,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),Z5507,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z6869,Z2424,Z2424⟩,⟨Z3283,Z7488,Z3283,Z3283⟩⟩,⟨⟨(R Z798 u8 8),Z4532,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1617,(R Z5990 u98 98),Z1617,Z1617⟩,⟨(R u52 Z2657 52),(R Z7007 u99 99),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3460,(R Z7788 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1113 18),(R Z4863 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1970 37),(R Z6526 u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4036 u8 8) u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1251,(R Z5359 u56 56),Z1251,Z1251⟩,⟨(R u37 Z2278 37),(R (R Z6752 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,Z7341,Z3178,Z3178⟩⟩,⟨⟨(R Z694 u10 10),Z4320,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1493 85),(R Z5639 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2450,Z6896,Z2450,Z2450⟩,⟨Z3303,(R Z7664 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z820,Z4588,Z820,Z820⟩,⟨Z1649,(R Z6070 u104 104),Z1649,Z1649⟩,⟨(R u101 Z2740 101),(R (R Z7038 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3546,Z7834,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z186,Z3817,Z186,Z186⟩,⟨(R u85 Z1175 85),Z5005,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2076 57),(R Z6578 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2973 121),(R (R Z7233 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4108 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z5399 u56 56),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z2329,Z6776,Z2329,Z2329⟩,⟨(R Z3207 u94 94),(R Z7375 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z732,Z4404,Z732,Z732⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨(R Z2485 u104 104),Z6920,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3326,(R (R Z7702 u94 94) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u18 Z903 18),Z4652,(R u18 Z903 18),(R u18 Z903 18)⟩,⟨(R Z1735 u38 38),(R Z6138 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2795,(R Z7072 u98 98),Z2795,Z2795⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1001 18),Z4732,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R Z6227 u10 10) u74 74),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2854,(R Z7134 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R Z295 u69 69),Z3874,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1223 u56 56),(R Z5179 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2203 108),(R Z6625 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u52 Z3063 52),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨Z1394,Z5467,Z1394,Z1394⟩,⟨Z2382,(R Z6847 u98 98),Z2382,Z2382⟩,⟨Z3262,(R Z7459 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z775,Z4484,Z775,Z775⟩,⟨(R u91 Z1585 91),(R Z5849 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2600 52),(R Z6989 u94 94),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3388,(R Z7766 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3716,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4793 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z6458 u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2924 57),Z7165,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z352 u69 69),(R Z3996 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1239,(R Z5294 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2264 108),Z6732,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),(R (R Z7290 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4264,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z5550,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z6875,Z2431,Z2431⟩,⟨Z3291,(R (R Z7643 u98 98) u99 99),Z3291,Z3291⟩⟩,⟨⟨Z807,Z4548,Z807,Z807⟩,⟨Z1622,(R Z5999 u104 104),Z1622,Z1622⟩,⟨(R u52 Z2667 52),(R Z7013 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3472,(R Z7795 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3762,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1125 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1974 37),(R (R Z6536 u98 98) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7193 u10 10) u74 74) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5368,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2294 37),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3182,(R (R Z7354 u98 98) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z706,Z4344,Z706,Z706⟩,⟨Z1503,(R Z5689 u56 56),Z1503,Z1503⟩,⟨(R Z2460 u44 44),(R (R Z6902 u10 10) u74 74),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3307,Z7676,Z3307,Z3307⟩⟩,⟨⟨Z825,Z4604,Z825,Z825⟩,⟨(R Z1654 u94 94),Z6082,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2753,(R (R (R Z7044 u10 10) u74 74) u99 99),Z2753,Z2753⟩,⟨Z3563,Z7846,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1180,Z5077,Z1180,Z1180⟩,⟨Z2122,(R Z6590 u99 99),Z2122,Z2122⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7238 u10 10) u74 74) u94 94) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨(R u27 Z1377 27),Z5405,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R Z6819 u98 98),Z2348,Z2348⟩,⟨Z3211,Z7386,Z3211,Z3211⟩⟩,⟨⟨Z749,Z4420,Z749,Z749⟩,⟨Z1520,Z5774,Z1520,Z1520⟩,⟨(R u121 Z2523 121),Z6926,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3341,(R (R (R Z7733 u98 98) u99 99) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u18 Z908 18),Z4668,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1786,(R (R Z6170 u10 10) u74 74),Z1786,Z1786⟩,⟨Z2802,Z7080,Z2802,Z2802⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R (R (R Z6194 u10 10) u74 74) u98 98),Z1818,Z1818⟩,⟨Z2824,Z7113,Z2824,Z2824⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3841,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),(R Z5098 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6605 u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z7245 u10 10) u74 74) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4148,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1382 91),(R Z5414 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,Z6826,Z2365,Z2365⟩,⟨Z3236,(R (R Z7435 u94 94) u99 99),Z3236,Z3236⟩⟩,⟨⟨Z757,Z4440,Z757,Z757⟩,⟨(R u27 Z1558 27),Z5780,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R Z6938 u104 104),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,⟨Z3359,(R (R Z7740 u98 98) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1008 52),(R Z4768 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1883 37),Z6282,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2887,(R Z7140 u99 99),Z2887,Z2887⟩⟩,⟨⟨(R Z322 u8 8),Z3882,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1228,Z5193,Z1228,Z1228⟩,⟨(R u108 Z2253 108),Z6664,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z644,Z4216,Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z5490 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z6854 u99 99),Z2401,Z2401⟩,⟨Z3268,(R Z7466 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z783,Z4504,Z783,Z783⟩,⟨(R u91 Z1596 91),(R Z5858 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6998 u98 98),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3437,(R (R Z7773 u99 99) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1106 18),(R Z4838 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1941 101),(R (R Z6494 u94 94) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z385,(R Z4016 u8 8),Z385,Z385⟩,⟨Z1244,(R Z5323 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2269 108),Z6742,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,Z7304,Z3155,Z3155⟩⟩,⟨⟨Z679,Z4288,Z679,Z679⟩,⟨Z1446,Z5585,Z1446,Z1446⟩,⟨Z2437,Z6883,Z2437,Z2437⟩,⟨Z3296,(R Z7650 u98 98),Z3296,Z3296⟩⟩,⟨⟨Z812,Z4568,Z812,Z812⟩,⟨Z1629,Z6042,Z1629,Z1629⟩,⟨(R u37 Z2708 37),Z7025,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3491,(R Z7807 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z178,Z3803,Z178,Z178⟩,⟨Z1155,(R (R Z4899 u8 8) u56 56),Z1155,Z1155⟩,⟨Z2016,(R Z6546 u98 98),Z2016,Z2016⟩,⟨(R u57 Z2949 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4080,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5375,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6763 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3192,(R (R Z7362 u99 99) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R Z721 u94 94),Z4364,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1508,Z5735,Z1508,Z1508⟩,⟨(R u108 Z2467 108),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3312,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3312,Z3312⟩⟩,⟨⟨Z830,Z4624,Z830,Z830⟩,⟨Z1659,Z6106,Z1659,Z1659⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7051 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1824 52),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2834,(R (R Z7119 u94 94) u99 99),Z2834,Z2834⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3860,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,Z5141,Z1194,Z1194⟩,⟨Z2170,(R Z6612 u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4164,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R Z5450 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R Z6837 u94 94),Z2374,Z2374⟩,⟨Z3245,(R Z7447 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z765,(R Z4456 u56 56),Z765,Z765⟩,⟨(R u27 Z1565 27),(R Z5785 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6945,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3376,(R (R Z7746 u98 98) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3692,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4773 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 Z1890 101),(R Z6314 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7146 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z334,Z3888,Z334,Z334⟩,⟨Z1232,Z5211,Z1232,Z1232⟩,⟨(R u108 Z2257 108),Z6704,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3110 57),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z654,Z4232,Z654,Z654⟩,⟨(R u27 Z1403 27),(R Z5504 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,(R Z6860 u104 104),Z2416,Z2416⟩,⟨Z3276,Z7481,Z3276,Z3276⟩⟩,⟨⟨Z790,Z4520,Z790,Z790⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨(R u52 Z2651 52),(R Z7003 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3445,(R Z7784 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,(R Z4857 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1961 37),(R Z6512 u94 94),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2937 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z393,(R Z4032 u8 8),Z393,Z393⟩,⟨Z1248,(R Z5348 u56 56),Z1248,Z1248⟩,⟨(R u108 Z2273 108),Z6747,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3172,Z7337,Z3172,Z3172⟩⟩,⟨⟨Z686,Z4304,Z686,Z686⟩,⟨Z1470,(R Z5604 u56 56),Z1470,Z1470⟩,⟨Z2444,(R Z6892 u99 99),Z2444,Z2444⟩,⟨Z3300,(R Z7657 u99 99),Z3300,Z3300⟩⟩,⟨⟨Z817,Z4584,Z817,Z817⟩,⟨Z1640,(R Z6062 u98 98),Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z7035,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3539,(R Z7815 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,⟨(R Z1170 u21 21),Z4942,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6562 u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R (R (R Z7229 u10 10) u74 74) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),Z5379,(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R u101 Z2320 101),(R Z6770 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R Z7371 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z726,Z4388,Z726,Z726⟩,⟨Z1513,(R Z5748 u56 56),Z1513,Z1513⟩,⟨(R u108 Z2474 108),(R (R Z6915 u10 10) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3316,(R (R Z7696 u94 94) u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u18 Z896 18),Z4640,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6130 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2790,(R Z7059 u99 99),Z2790,Z2790⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z4720 u56 56),Z989,Z989⟩,⟨Z1831,(R (R Z6222 u10 10) u74 74),Z1831,Z1831⟩,⟨Z2841,(R (R Z7129 u98 98) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨Z1203,(R Z5153 u56 56),Z1203,Z1203⟩,⟨(R Z2194 u44 44),(R Z6620 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7255 u10 10) u74 74) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4180,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1391 91),Z5461,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2379,(R Z6843 u98 98),Z2379,Z2379⟩,⟨Z3258,(R Z7455 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z772,Z4472,Z772,Z772⟩,⟨(R u27 Z1572 27),(R Z5839 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6977,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3384,(R Z7757 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4787 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1895 101),Z6338,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7151 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z348 u69 69),(R Z3980 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1236,Z5261,Z1236,Z1236⟩,⟨(R u108 Z2261 108),(R Z6723 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3132 121),(R (R Z7282 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4248,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),Z5508,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z6871,Z2427,Z2427⟩,⟨(R Z3285 u56 56),(R (R Z7633 u94 94) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z801 u8 8),Z4536,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1618,(R Z5994 u99 99),Z1618,Z1618⟩,⟨(R u52 Z2661 52),(R Z7008 u99 99),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3463,(R Z7789 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1114 18),(R (R Z4864 u8 8) u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1971 37),(R (R Z6533 u98 98) u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4040 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1252,Z5361,Z1252,Z1252⟩,⟨(R u37 Z2281 37),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3179,(R (R Z7343 u94 94) u98 98),Z3179,Z3179⟩⟩,⟨⟨(R Z697 u10 10),Z4324,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1496 u94 94),Z5657,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2451,Z6899,Z2451,Z2451⟩,⟨Z3304,(R Z7665 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z821,Z4592,Z821,Z821⟩,⟨Z1651,(R Z6071 u104 104),Z1651,Z1651⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7041 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3547,Z7835,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z187,Z3818,Z187,Z187⟩,⟨(R u85 Z1176 85),Z5020,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),(R Z6580 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),(R (R Z7235 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),Z5401,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z6777,Z2341,Z2341⟩,⟨(R Z3208 u94 94),(R Z7376 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z733,(R Z4408 u56 56),Z733,Z733⟩,⟨Z1517,Z5760,Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R Z6921 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3331,(R (R Z7703 u94 94) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u18 Z905 18),Z4656,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1736,(R Z6140 u104 104),Z1736,Z1736⟩,⟨Z2797,(R Z7073 u99 99),Z2797,Z2797⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4757 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u37 Z1878 37),(R Z6254 u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2855,(R Z7135 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5180,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2222 u99 99),(R Z6626 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u52 Z3070 52),(R (R (R Z7260 u10 10) u74 74) u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z621,Z4196,Z621,Z621⟩,⟨(R u27 Z1395 27),Z5468,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R (R Z6848 u99 99) u104 104),Z2388,Z2388⟩,⟨Z3263,(R Z7460 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z776,Z4488,Z776,Z776⟩,⟨(R u91 Z1586 91),Z5851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2604 52),(R (R Z6992 u98 98) u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3390,(R Z7767 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4802 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z6462 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2929 57),Z7171,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z380,(R Z4000 u8 8),Z380,Z380⟩,⟨Z1240,(R Z5299 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2265 108),Z6736,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),(R Z7296 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,Z4272,Z671,Z671⟩,⟨(R u91 Z1427 91),(R Z5568 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z6876,Z2432,Z2432⟩,⟨Z3292,(R (R Z7644 u98 98) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z808,Z4552,Z808,Z808⟩,⟨Z1624,Z6022,Z1624,Z1624⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7014 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3473,(R Z7796 u99 99),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4887 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1998 101),(R (R Z6537 u98 98) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2945 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5370,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2296 37),(R (R Z6758 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3183,(R Z7356 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z712,Z4348,Z712,Z712⟩,⟨Z1504,(R Z5694 u56 56),Z1504,Z1504⟩,⟨(R Z2461 u44 44),(R (R Z6905 u10 10) u74 74),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3308,Z7679,Z3308,Z3308⟩⟩,⟨⟨Z826,(R Z4608 u56 56),Z826,Z826⟩,⟨(R Z1655 u94 94),Z6090,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2758,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2758,Z2758⟩,Z3564⟩⟩,⟨⟨⟨Z191,Z3833,Z191,Z191⟩,⟨Z1182,Z5078,Z1182,Z1182⟩,⟨Z2134,(R Z6592 u99 99),Z2134,Z2134⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z582,Z4128,Z582,Z582⟩,⟨(R u91 Z1378 91),(R Z5408 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),(R Z6820 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3219,(R Z7424 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z752,Z4424,Z752,Z752⟩,⟨Z1524,(R Z5775 u56 56),Z1524,Z1524⟩,⟨(R u121 Z2529 121),Z6927,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3351,(R (R Z7735 u98 98) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u18 Z909 18),Z4672,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1787,(R (R Z6174 u10 10) u74 74),Z1787,Z1787⟩,⟨Z2803,Z7081,Z2803,Z2803⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z4692,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,(R (R (R Z6198 u10 10) u74 74) u99 99),Z1819,Z1819⟩,⟨(R Z2827 u56 56),Z7115,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1189 85),Z5107,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2144 108),(R Z6606 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R (R (R Z7246 u10 10) u74 74) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z590 u44 44),Z4152,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1383 91),Z5415,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6827,Z2367,Z2367⟩,⟨Z3239,(R Z7438 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z758,Z4444,Z758,Z758⟩,⟨(R u27 Z1559 27),Z5782,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u18 Z2557 18) 52),Z6940,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,⟨Z3372,(R (R Z7742 u98 98) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R Z4769 u8 8),Z1021,Z1021⟩,⟨(R u37 Z1885 37),Z6286,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,(R Z7142 u99 99),Z2889,Z2889⟩⟩,⟨⟨(R Z323 u8 8),Z3883,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1229,Z5198,Z1229,Z1229⟩,⟨(R u108 Z2254 108),Z6666,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨(R u27 Z1400 27),Z5494,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R Z6855 u99 99),Z2406,Z2406⟩,⟨Z3270,(R Z7467 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z784,Z4508,Z784,Z784⟩,⟨(R u91 Z1597 91),(R Z5863 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2646 u99 99),(R Z6999 u98 98),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3439,(R (R Z7774 u99 99) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1107 18),(R Z4852 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1958,(R (R Z6496 u94 94) u98 98),Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R (R (R Z7178 u10 10) u74 74) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4020 u8 8),Z387,Z387⟩,⟨Z1245,Z5340,Z1245,Z1245⟩,⟨(R u108 Z2270 108),Z6743,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,(R Z7333 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z680,Z4292,Z680,Z680⟩,⟨Z1447,(R Z5594 u56 56),Z1447,Z1447⟩,⟨Z2438,(R (R Z6884 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3297,(R (R Z7652 u99 99) u104 104),Z3297,Z3297⟩⟩,⟨⟨Z813,Z4572,Z813,Z813⟩,⟨Z1630,Z6044,Z1630,Z1630⟩,⟨(R Z2722 u21 21),Z7028,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3495,(R Z7809 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z179,Z3805,Z179,Z179⟩,⟨Z1156,(R (R Z4900 u8 8) u56 56),Z1156,Z1156⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6550 u98 98),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R (R Z7201 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5376,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z6767,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3195,(R Z7364 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4372,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1510,Z5736,Z1510,Z1510⟩,⟨(R u108 Z2468 108),(R (R Z6911 u10 10) u74 74),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3313,(R (R Z7691 u94 94) u98 98),Z3313,Z3313⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4628,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6110,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2778 u38 38),(R (R Z7052 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,(R (R Z6209 u10 10) u74 74),Z1825,Z1825⟩,⟨Z2837,(R Z7122 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3861,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,Z5142,Z1199,Z1199⟩,⟨Z2181,(R Z6617 u104 104),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7251 u10 10) u74 74) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4168,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),Z5457,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R (R Z6839 u98 98) u99 99),Z2376,Z2376⟩,⟨Z3247,(R Z7450 u98 98),Z3247,Z3247⟩⟩,⟨⟨Z768,Z4460,Z768,Z768⟩,⟨(R u27 Z1566 27),Z5788,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z6972 u98 98),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3378,(R (R Z7747 u98 98) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4778 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1891 101),(R Z6318 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7147 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z335,Z3891,Z335,Z335⟩,⟨Z1233,Z5216,Z1233,Z1233⟩,⟨(R u108 Z2258 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R (R Z7278 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z4236,Z656,Z656⟩,⟨(R u27 Z1404 27),(R Z5505 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,(R Z6861 u104 104),Z2418,Z2418⟩,⟨Z3277,Z7482,Z3277,Z3277⟩⟩,⟨⟨Z793,Z4524,Z793,Z793⟩,⟨Z1608,Z5982,Z1608,Z1608⟩,⟨(R u52 Z2655 52),(R Z7004 u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3446,(R Z7785 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3750,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z4861 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1962 37),(R Z6522 u94 94),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2938 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z396,(R (R Z4033 u8 8) u56 56),Z396,Z396⟩,⟨Z1249,Z5350,Z1249,Z1249⟩,⟨(R u108 Z2274 108),(R (R Z6748 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3173,Z7338,Z3173,Z3173⟩⟩,⟨⟨Z687,Z4308,Z687,Z687⟩,⟨(R u85 Z1487 85),Z5616,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2445,(R Z6893 u104 104),Z2445,Z2445⟩,⟨Z3301,(R Z7661 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z818,Z4585,Z818,Z818⟩,⟨Z1641,(R Z6066 u99 99),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7036,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3540,(R Z7816 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z184,Z3814,Z184,Z184⟩,⟨Z1173,Z4960,Z1173,Z1173⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6570 u99 99) u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2954 57),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5380,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u101 Z2322 101),(R Z6771 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3205,(R Z7372 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨Z1514,(R Z5749 u56 56),Z1514,Z1514⟩,⟨Z2477,(R (R Z6916 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3317,(R (R Z7699 u94 94) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u18 Z898 18),Z4644,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1726,(R Z6134 u99 99),Z1726,Z1726⟩,⟨Z2792,(R Z7060 u104 104),Z2792,Z2792⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,Z4724,Z995,Z995⟩,⟨(R u52 Z1834 52),(R (R Z6224 u10 10) u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2842,(R Z7131 u98 98),Z2842,Z2842⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1206,Z5156,Z1206,Z1206⟩,⟨(R Z2195 u44 44),(R Z6622 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7256 u10 10) u74 74) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4184,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),Z5462,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2380,(R Z6845 u98 98),Z2380,Z2380⟩,⟨Z3259,(R Z7456 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z773,Z4476,Z773,Z773⟩,⟨(R u91 Z1580 91),Z5841,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R (R Z6982 u94 94) u98 98),Z2594,Z2594⟩,⟨Z3385,(R Z7760 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3713,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u85 Z1070 85),(R Z4788 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1896 101),Z6342,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2915 57),Z7158,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z349 u69 69),(R Z3984 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1237,(R Z5264 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2262 108),Z6730,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3136 121),(R (R Z7284 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4252,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),Z5529,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z6872,Z2429,Z2429⟩,⟨(R Z3288 u56 56),(R Z7640 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z805,(R Z4540 u56 56),Z805,Z805⟩,⟨Z1620,(R Z5996 u99 99),Z1620,Z1620⟩,⟨(R u52 Z2662 52),(R Z7010 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3465,(R Z7790 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1115,(R Z4865 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1972 37),(R (R Z6534 u98 98) u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7191 u10 10) u74 74) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4044 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1253,Z5363,Z1253,Z1253⟩,⟨(R u37 Z2285 37),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3180,(R Z7347 u94 94),Z3180,Z3180⟩⟩,⟨⟨Z699,Z4328,Z699,Z699⟩,⟨Z1501,(R Z5659 u56 56),Z1501,Z1501⟩,⟨Z2455,Z6900,Z2455,Z2455⟩,⟨Z3305,Z7673,Z3305,Z3305⟩⟩,⟨⟨Z822,Z4596,Z822,Z822⟩,⟨Z1652,(R Z6072 u104 104),Z1652,Z1652⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7042 u10 10) u74 74) u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3550,Z7840,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,⟨(R u85 Z1177 85),(R Z5043 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),(R Z6582 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7236 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),Z5403,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,(R Z6784 u99 99),Z2342,Z2342⟩,⟨(R Z3209 u94 94),Z7383,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨Z1518,Z5767,Z1518,Z1518⟩,⟨(R u57 Z2493 57),(R Z6923 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3337,(R Z7721 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u18 Z906 18),(R Z4660 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1737 u38 38),Z6158,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2800,(R Z7074 u104 104),Z2800,Z2800⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1003 18),(R Z4758 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1879 37),(R Z6258 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2856,(R Z7136 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R Z297 u69 69),Z3879,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5183 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R Z6627 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3075 u44 44),(R (R (R Z7262 u10 10) u74 74) u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z640,Z4200,Z640,Z640⟩,⟨(R u27 Z1396 27),Z5470,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R Z6850 u99 99),Z2389,Z2389⟩,⟨Z3264,(R Z7462 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4492,Z777,Z777⟩,⟨(R u91 Z1590 91),(R Z5853 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6993 u98 98) u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3432,(R Z7768 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4807 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6473,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2930 121),Z7172,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z381,(R Z4004 u8 8),Z381,Z381⟩,⟨Z1241,Z5316,Z1241,Z1241⟩,⟨(R u108 Z2266 108),(R Z6737 u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),(R Z7298 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z673,Z4276,Z673,Z673⟩,⟨(R u91 Z1428 91),Z5569,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z6877,Z2433,Z2433⟩,⟨Z3293,(R Z7646 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z809,Z4556,Z809,Z809⟩,⟨Z1626,Z6030,Z1626,Z1626⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7015 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3475,(R Z7803 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z172,Z3764,Z172,Z172⟩,⟨Z1137,(R (R Z4890 u8 8) u56 56),Z1137,Z1137⟩,⟨(R u101 Z1999 101),(R (R Z6538 u98 98) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,(R (R Z7196 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5371,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3184,(R Z7357 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4352,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1505,(R Z5713 u56 56),Z1505,Z1505⟩,⟨(R u108 Z2462 108),(R (R (R Z6906 u10 10) u74 74) u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3309,Z7680,Z3309,Z3309⟩⟩,⟨⟨Z827,Z4612,Z827,Z827⟩,⟨(R Z1656 u94 94),Z6094,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2771,(R (R Z7047 u10 10) u74 74),Z2771,Z2771⟩,Z3566⟩⟩,⟨⟨⟨Z192,Z3835,Z192,Z192⟩,⟨Z1184,Z5082,Z1184,Z1184⟩,⟨(R Z2138 u44 44),(R Z6594 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2979 121),(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4132,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R Z6821 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3232,(R Z7426 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z753,Z4428,Z753,Z753⟩,⟨Z1526,Z5776,Z1526,Z1526⟩,⟨Z2541,(R Z6935 u94 94),Z2541,Z2541⟩,⟨Z3352,(R (R Z7736 u98 98) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1788,(R (R Z6186 u10 10) u74 74),Z1788,Z1788⟩,⟨Z2804,(R Z7108 u98 98),Z2804,Z2804⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R Z4696 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2829 u56 56),Z7116,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u85 Z1190 85),(R Z5123 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2155 108),(R Z6607 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7247 u10 10) u74 74) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4156,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1384 91),Z5417,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,(R (R Z6829 u94 94) u98 98),Z2368,Z2368⟩,⟨Z3240,(R (R Z7444 u98 98) u99 99),Z3240,Z3240⟩⟩,⟨⟨Z759,Z4448,Z759,Z759⟩,⟨(R u27 Z1560 27),(R Z5783 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u18 Z2560 18),Z6941,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3373,(R (R Z7743 u98 98) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4771 u8 8),Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6308 u94 94),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2894,(R Z7143 u99 99),Z2894,Z2894⟩⟩,⟨⟨(R Z324 u8 8),Z3885,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1230,(R Z5204 u56 56),Z1230,Z1230⟩,⟨(R u108 Z2255 108),Z6680,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4224,Z648,Z648⟩,⟨(R u27 Z1401 27),(R Z5495 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2411,(R Z6857 u104 104),Z2411,Z2411⟩,⟨Z3271,Z7474,Z3271,Z3271⟩⟩,⟨⟨Z787,Z4512,Z787,Z787⟩,⟨(R u91 Z1598 91),Z5954,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2649 52),(R Z7000 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3441,(R (R Z7775 u99 99) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1108 18),(R Z4853 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1959 37),(R (R Z6498 u94 94) u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z390,(R Z4024 u8 8),Z390,Z390⟩,⟨Z1246,Z5341,Z1246,Z1246⟩,⟨(R u108 Z2271 108),Z6745,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3160,(R Z7334 u99 99),Z3160,Z3160⟩⟩,⟨⟨Z681,Z4296,Z681,Z681⟩,⟨Z1450,Z5601,Z1450,Z1450⟩,⟨Z2439,Z6889,Z2439,Z2439⟩,⟨Z3298,(R Z7654 u99 99),Z3298,Z3298⟩⟩,⟨⟨Z815,(R Z4576 u56 56),Z815,Z815⟩,⟨Z1631,(R Z6058 u94 94),Z1631,Z1631⟩,⟨(R u101 Z2729 101),Z7029,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3496,(R Z7810 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z180,Z3810,Z180,Z180⟩,⟨Z1158,Z4910,Z1158,Z1158⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6552 u98 98),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2951 57),(R (R (R Z7227 u10 10) u74 74) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z6768 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,(R Z7365 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4380,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1511,(R Z5739 u56 56),Z1511,Z1511⟩,⟨Z2471,(R (R Z6912 u10 10) u74 74),Z2471,Z2471⟩,⟨Z3314,(R (R Z7694 u94 94) u98 98),Z3314,Z3314⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4632,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6122,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7056,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),(R Z4712 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1828 52),(R (R Z6210 u10 10) u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2839,(R Z7126 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,(R Z5144 u56 56),Z1201,Z1201⟩,⟨Z2188,(R Z6618 u104 104),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7252 u10 10) u74 74) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z608,Z4172,Z608,Z608⟩,⟨(R u91 Z1389 91),Z5458,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,(R (R Z6840 u98 98) u104 104),Z2377,Z2377⟩,⟨Z3251,(R Z7452 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z5819 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R Z6973 u99 99),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3380,(R Z7754 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4780 u8 8) u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1892 101),Z6328,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2909 u104 104),(R Z7149 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z346,Z3962,Z346,Z346⟩,⟨Z1234,(R Z5218 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2259 108),(R Z6721 u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3117 57),(R (R Z7280 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z660,(R Z4240 u56 56),Z660,Z660⟩,⟨(R u91 Z1421 91),Z5506,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,(R Z6862 u104 104),Z2420,Z2420⟩,⟨Z3280,Z7487,Z3280,Z3280⟩⟩,⟨⟨Z796,Z4528,Z796,Z796⟩,⟨Z1609,(R Z5986 u94 94),Z1609,Z1609⟩,⟨(R u52 Z2656 52),(R Z7006 u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3456,(R Z7786 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1112 18),(R Z4862 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1969 37),(R Z6524 u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4035 u8 8) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1250,Z5352,Z1250,Z1250⟩,⟨(R u108 Z2275 108),(R (R Z6749 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3174,Z7340,Z3174,Z3174⟩⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨Z1489,(R Z5634 u56 56),Z1489,Z1489⟩,⟨Z2449,Z6895,Z2449,Z2449⟩,⟨Z3302,(R Z7662 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z819,Z4587,Z819,Z819⟩,⟨Z1642,(R Z6068 u99 99),Z1642,Z1642⟩,⟨(R u101 Z2738 101),(R (R Z7037 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3545,(R Z7817 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z185,Z3816,Z185,Z185⟩,⟨(R Z1174 u21 21),Z4988,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),(R (R Z6572 u99 99) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2956 57),(R (R Z7232 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5381,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2325,Z6774,Z2325,Z2325⟩,⟨(R Z3206 u94 94),(R Z7374 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨Z1515,Z5750,Z1515,Z1515⟩,⟨(R u108 Z2480 108),Z6917,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3322,(R (R Z7700 u94 94) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u18 Z901 18),Z4648,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1734 u38 38),(R Z6136 u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2794,(R Z7071 u94 94),Z2794,Z2794⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z999 52),Z4728,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1837 52),(R (R Z6226 u10 10) u74 74),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2853,(R Z7132 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R Z294 u69 69),Z3873,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,Z5178,Z1212,Z1212⟩,⟨(R u108 Z2197 108),(R Z6624 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z612 u74 74),Z4188,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1393 91),Z5463,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2381,(R Z6846 u98 98),Z2381,Z2381⟩,⟨Z3260,(R Z7458 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z774,Z4480,Z774,Z774⟩,⟨(R u91 Z1584 91),(R Z5848 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2597 52),(R Z6986 u94 94),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3386,(R Z7761 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4789 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z6454 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2917 57),Z7161,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z350 u69 69),(R Z3988 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1238,Z5276,Z1238,Z1238⟩,⟨(R u108 Z2263 108),(R (R Z6731 u10 10) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),(R (R Z7285 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4256,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5538 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z6873,Z2430,Z2430⟩,⟨(R Z3290 u56 56),(R Z7641 u94 94),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z806,Z4544,Z806,Z806⟩,⟨Z1621,(R Z5998 u104 104),Z1621,Z1621⟩,⟨(R u52 Z2663 52),(R Z7011 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3470,(R Z7794 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R u85 Z1124 85),(R Z4883 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1973 37),(R (R Z6535 u98 98) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4048 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5366,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,(R (R Z7353 u98 98) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z701,Z4332,Z701,Z701⟩,⟨Z1502,Z5671,Z1502,Z1502⟩,⟨(R Z2458 u44 44),(R (R Z6901 u10 10) u74 74),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3306,Z7675,Z3306,Z3306⟩⟩,⟨⟨Z823,Z4600,Z823,Z823⟩,⟨(R Z1653 u94 94),Z6080,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3551,Z7841,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,⟨(R u85 Z1178 85),Z5067,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2117,(R Z6584 u99 99),Z2117,Z2117⟩,⟨(R u121 Z2976 121),(R (R Z7237 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,⟨(R u27 Z1372 27),(R Z5404 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z6792,Z2345,Z2345⟩,⟨(R Z3210 u94 94),Z7385,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z747,Z4416,Z747,Z747⟩,⟨Z1519,Z5773,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R Z6924 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R Z7725 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u18 Z907 18),Z4664,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1773,Z6162,Z1773,Z1773⟩,⟨Z2801,Z7077,Z2801,Z2801⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4761 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u37 Z1880 37),(R Z6262 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2857,(R (R Z7137 u99 99) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5184,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),Z6654,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3090 108),(R (R (R Z7263 u10 10) u74 74) u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z642,Z4208,Z642,Z642⟩,⟨(R u27 Z1397 27),Z5472,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,(R Z6851 u99 99),Z2392,Z2392⟩,⟨Z3265,(R Z7463 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z778,Z4496,Z778,Z778⟩,⟨(R u91 Z1591 91),Z5854,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2642 u116 116),(R Z6995 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3433,(R (R Z7770 u99 99) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z6486,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z382,(R Z4008 u8 8),Z382,Z382⟩,⟨Z1242,Z5317,Z1242,Z1242⟩,⟨(R u108 Z2267 108),(R Z6738 u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),(R Z7299 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z674,Z4280,Z674,Z674⟩,⟨(R u91 Z1429 91),(R Z5583 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,Z6881,Z2434,Z2434⟩,⟨Z3294,(R Z7647 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z810,Z4560,Z810,Z810⟩,⟨Z1627,(R (R Z6034 u10 10) u74 74),Z1627,Z1627⟩,⟨Z2700,Z7022,Z2700,Z2700⟩,⟨Z3488,(R Z7805 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3795,Z173,Z173⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4892 u8 8),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u101 Z2000 101),(R (R Z6540 u98 98) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6761 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3186,(R Z7359 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R Z719 u74 74),(R Z4356 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1506,Z5716,Z1506,Z1506⟩,⟨Z2464,(R (R (R Z6907 u10 10) u74 74) u98 98),Z2464,Z2464⟩,⟨Z3310,Z7685,Z3310,Z3310⟩⟩,⟨⟨Z828,Z4616,Z828,Z828⟩,⟨Z1657,Z6096,Z1657,Z1657⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7048 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3569⟩⟩,⟨⟨⟨Z193,Z3837,Z193,Z193⟩,⟨(R u85 Z1186 85),Z5083,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6598 u99 99),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7242 u10 10) u74 74) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4140,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),(R Z5412 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z6823,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3233,Z7429,Z3233,Z3233⟩⟩,⟨⟨Z754,Z4432,Z754,Z754⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨(R u18 Z2548 18),(R Z6936 u98 98),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3353,(R (R Z7738 u98 98) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z941 27),(R Z4680 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1789,(R (R (R Z6189 u10 10) u74 74) u94 94),Z1789,Z1789⟩,⟨Z2805,(R Z7109 u99 99),Z2805,Z2805⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32780 ok32780)
