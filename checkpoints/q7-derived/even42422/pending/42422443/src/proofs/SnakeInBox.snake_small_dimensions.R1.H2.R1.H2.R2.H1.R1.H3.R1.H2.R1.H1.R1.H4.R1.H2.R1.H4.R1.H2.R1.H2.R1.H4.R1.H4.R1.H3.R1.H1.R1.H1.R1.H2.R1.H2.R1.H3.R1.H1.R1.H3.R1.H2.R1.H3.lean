import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23852 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1008893187278503966) (lf 1138823) (lf 1138823)) (node (lf 4094009381) (lf 9150548916650155622428) (lf 4094009381) (lf 4094009381)) (node (lf 5436465167) (lf 8707601870102859120652) (lf 5436465167) (lf 5436465167)) (lf 1693423836756623476)) (node (node (lf 10134659219) (lf 1026927929101942830) (lf 10134659219) (lf 10134659219)) (node (lf 2023609) (lf 9371909854331165917228) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 8191093040436098662420) (lf 14295834777) (lf 14295834777)) (lf 70926620958785)) (node (node (lf 8043618171440365453450) (lf 954873085252239432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 9396215820) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 130852890460196) (lf 15906676963) (lf 15906676963)) (lf 3440961)) (node (node (lf 10805813401) (lf 1135043458626453624) (lf 10805813401) (lf 10805813401)) (node (lf 8412670172896167502018) (lf 8191093033839028895752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 69826572574823) (lf 878287699444989976))) (node (node (node (lf 303117) (lf 878307491728326696) (lf 303117) (lf 303117)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771784) (lf 114358605185036) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17114816699)) (node (node (lf 810733705035423890) (lf 1008913530995081268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825541145) (lf 1008901981559586862) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 6051252716781923729434) (lf 14967070875) (lf 14967070875)) (lf 3244303)) (node (node (lf 86322065875085) (lf 116557561593940) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 1062947929356861476) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911075) (lf 8781541999571487998020) (lf 16040911075) (lf 16040911075)) (lf 3375445)) (node (node (lf 29140078370853) (lf 711654510547943452) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8781541966586139164680) (lf 1646665) (lf 1646665)) (lf 62129856946257) (lf 1026904287253135384))) (node (node (node (lf 110511187370119) (lf 1144006673658003496) (lf 110511187370119) (lf 110511187370119)) (node (lf 1581231) (lf 7822194198753371848744) (lf 1581231) (lf 1581231)) (node (lf 1531287650685304852) (lf 7231817309306648477710) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 139105000063164)) (node (node (lf 14429642887) (lf 1008908580441292858) (lf 14429642887) (lf 14429642887)) (node (lf 4228341787) (lf 9371909869724328706120) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862815) (lf 129752707727386) (lf 140202833862815) (lf 140202833862815)) (lf 3490079)) (node (node (lf 52228882915343) (lf 1144031962425442390) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 1466496) (lf 12953575583) (lf 12953575583)) (node (lf 16711753897) (lf 129755660517446) (lf 16711753897) (lf 16711753897)) (lf 3359079)) (node (node (lf 6912548903) (lf 8412490002516081475612) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 7231763265011608305676) (lf 1646789) (lf 1646789)) (lf 2056371) (lf 878297595318222876))) (node (node (node (lf 10671480967) (lf 1116987274916986924) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 9150422824656682041388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 129751902421006) (lf 14967038103) (lf 14967038103)) (lf 70927023841377)) (node (node (lf 10805780617) (lf 963877535526600768) (lf 10805780617) (lf 10805780617)) (node (lf 33539064504365) (lf 9372063005305799114848) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321377) (lf 130852622024736) (lf 15101321377) (lf 15101321377)) (lf 3506485)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 12953575613) (lf 78074452492296) (lf 12953575613) (lf 12953575613)) (lf 68727060930661) (lf 3424633)) (node (node (lf 11342766245) (lf 7822257242551085383708) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 6051252709085342334988) (lf 1794243) (lf 1794243)) (lf 16712114357) (lf 1035935127148740636)))) (node (node (node (node (lf 1204363) (lf 107212987826206) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 9150593952646429409308) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 8707709956493916209164) (lf 6375989263) (lf 6375989263)) (lf 2040053)) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 9371954890327439704108) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 107762072190996) (lf 16711950489) (lf 16711950489)) (lf 3416479)) (node (node (lf 18143888236557) (lf 109960491827272) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399599773) (lf 1112496870032703508) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443613413) (lf 107764756545596) (lf 16443613413) (lf 16443613413)) (lf 3162439)) (node (node (lf 15100813469) (lf 1144052856904466556) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276964839618) (lf 7674692286165279014920) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438291503) (lf 783709907374686232))) (node (node (node (lf 565285) (lf 954870334661230632) (lf 565285) (lf 565285)) (node (lf 3154436111) (lf 8412490003615593103390) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756680) (lf 129751768203276) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 68727732019261)) (node (node (lf 954862087519273109) (lf 98965375549492) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622761) (lf 9371846808334429126708) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 7231970438291049119770) (lf 53332690034775) (lf 53332690034775)) (lf 3227925)) (node (node (lf 103914386137229) (lf 1135023663659057236) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 16577495108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911015) (lf 122058944790596) (lf 16040911015) (lf 16040911015)) (lf 3539285)) (node (node (lf 99517413499043) (lf 6346436651858344083484) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 8707800026287440527368) (lf 44535120437257) (lf 44535120437257)) (lf 1007733) (lf 1116976279800709144))) (node (node (node (lf 1155211) (lf 837764098019508268) (lf 1155211) (lf 1155211)) (node (lf 1581225) (lf 9297933724652820332584) (lf 1581225) (lf 1581225)) (node (lf 14295916693) (lf 87970459942926) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186634747966)) (node (node (lf 10330320810210796666888) (lf 107214866874426) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393243) (lf 9371981927318366765128) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 90170691190816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408169)) (node (node (lf 122606352326807) (lf 123158389456992) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 6051162634893771505672) (lf 17114325179) (lf 17114325179)) (node (lf 1117019166727536808) (lf 129756331606096) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3309933)) (node (node (lf 15503515811) (lf 9371720694350722990108) (lf 15503515811) (lf 15503515811)) (node (lf 1646729) (lf 6051198665889813790732) (lf 1646729) (lf 1646729)) (lf 8121131109) (lf 878304192388087836))) (node (node (node (lf 1171597) (lf 1144008872681259052) (lf 1171597) (lf 1171597)) (node (lf 103915996881045) (lf 9298059827641410191404) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 6936669407425293664276) (lf 16711868629) (lf 16711868629)) (lf 70927023808577)) (node (node (lf 1269787) (lf 1026927930309902400) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1112496869227397128) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 846766898489557028) (lf 6913040483) (lf 6913040483)) (lf 3424567)) (node (node (lf 35736342732825) (lf 126456924340326) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171361) (lf 81372987424776) (lf 106115557171361) (lf 106115557171361)) (lf 13429788193594314408036) (lf 3187075)) (node (node (lf 1384613) (lf 9150422815860589019164) (lf 1384613) (lf 1384613)) (node (lf 1925259) (lf 7674566187574735667212) (lf 1925259) (lf 1925259)) (lf 16443547861) (lf 1116999920441557020)))) (node (node (node (node (lf 1597587) (lf 1144001176099864606) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 9298185919634883772444) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040730831) (lf 107761535320076) (lf 16040730831) (lf 16040730831)) (lf 8389615675)) (node (node (lf 46731190542357) (lf 864790093830291508) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361316282518) (lf 9298194935630231552044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 108861583835156) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3547567)) (node (node (lf 33537051025421) (lf 1135017066589290568) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 16577151002) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 122058407919676) (lf 16443547813) (lf 16443547813)) (lf 3162443)) (node (node (lf 123708011454617) (lf 9371846792941266337816) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468220762757857351) (lf 107761266884616) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 110621361578709332299202606) (lf 878307490654584856))) (node (node (node (lf 11208351879) (lf 1026913083346157608) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 9297942726354516951070) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8781650055176219508748) (lf 1728595) (lf 1728595)) (lf 14020102025499227553852)) (node (node (lf 5838725143) (lf 1135006071473012788) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1135009369001164858) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8191237158922709663770) (lf 69825498701855) (lf 69825498701855)) (lf 3473689)) (node (node (lf 846763051944411276) (lf 1008923973604081750) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1112519962998456388) (lf 4362592303) (lf 4362592303)) (node (lf 15504023753) (lf 8781650085962545086532) (lf 15504023753) (lf 15504023753)) (lf 3473751)) (node (node (lf 125906229502117) (lf 756690506821730332) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 129751499767816) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 1144021517937393688))) (node (node (node (lf 147337511141389) (lf 900827139401121836) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482931) (lf 1134999473396514856) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 103363622961166) (lf 1761367) (lf 1761367)) (lf 140203773386943)) (node (node (lf 10330428900450345582600) (lf 1135014320964337722) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150620029082) (lf 1008922872280514644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 846764699466301472) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162411)) (node (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 130856782774366) (lf 893035) (lf 893035)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 666609719254876172) (lf 1679555) (lf 1679555)) (lf 8389566549) (lf 954848892238331932))) (node (node (node (lf 1155209) (lf 878307492130979886) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 8412670155297269645356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 8781343814799604269076) (lf 15101255833) (lf 15101255833)) (lf 70926889590897)) (node (node (lf 1270064574955225115) (lf 107215269527616) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 35738221912093) (lf 12013600776) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 8191237164420267802660) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 10805829789) (lf 1144040762276560998) (lf 10805829789) (lf 10805829789)) (node (lf 1614019) (lf 7674539163777948139528) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 3416479)) (node (node (lf 1384585) (lf 9150485866255372320796) (lf 1384585) (lf 1384585)) (node (lf 14027432077) (lf 8781370831999322030092) (lf 14027432077) (lf 14027432077)) (lf 1040503) (lf 1144021518205829148)))) (node (node (node (node (lf 172041) (lf 810740301231980584) (lf 172041) (lf 172041)) (node (lf 12684992653) (lf 1144000075715706908) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 882782501369053196) (lf 16040845519) (lf 16040845519)) (lf 16980599003)) (node (node (lf 99516071190675) (lf 954862086377865268) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 129752305074196) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 33537050976269) (lf 963886877818667092) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 1112496871106445348) (lf 139101174472861) (lf 139101174472861)) (node (lf 9003074083391570215076) (lf 1062952874743267388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 15235063971) (lf 6346391615862070296604) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 7674737322161552801800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1076488969238724782) (lf 954870333587488792))) (node (node (node (lf 7305658333200028598407) (lf 1116985075893731368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953444525) (lf 9298194927933650157598) (lf 12953444525) (lf 12953444525)) (node (lf 14430134419) (lf 1071933685718958092) (lf 14430134419) (lf 14430134419)) (lf 139104664527037)) (node (node (lf 14429659287) (lf 864793392365174842) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 9298167925027583557696) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 8191246166121964421146) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 52229017165851) (lf 117660831318102) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 16577593424) (lf 8523341883) (lf 8523341883)) (node (lf 15503794345) (lf 8191291226307494019142) (lf 15503794345) (lf 15503794345)) (lf 3318163)) (node (node (lf 1026919682631049378) (lf 7379472334386467536924) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512009) (lf 8781713103371979554824) (lf 13490512009) (lf 13490512009)) (lf 2056439) (lf 878294296783290396))) (node (node (node (lf 148439304486927) (lf 1026915282369413164) (lf 148439304486927) (lf 148439304486927)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 8191237152325639897102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1148553160883421374)) (node (node (lf 10268893321) (lf 900827140743299136) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 1117015860944175200) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332689952801) (lf 114359947362336) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 8191210140627843104918) (lf 125357412712548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806208975238779568160) (lf 5460875831733246869512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16846266603) (lf 3424627)) (node (node (lf 1333088032240467976) (lf 9297942725255005323292) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695939) (lf 7674539165976971395084) (lf 1695939) (lf 1695939)) (lf 7852433461) (lf 1008913529384468508))) (node (node (node (lf 1319049) (lf 954870335063883822) (lf 1319049) (lf 1319049)) (node (lf 93696104730989123072213014) (lf 8265105209906579554348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 6936714443421567451156) (lf 15101239497) (lf 15101239497)) (lf 70926889525313)) (node (node (lf 120407194820755) (lf 1135014321366990912) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570745373) (lf 1112496869495832588) (lf 68723570745373) (lf 68723570745373)) (node (lf 64328745918533) (lf 108862657576996) (lf 64328745918533) (lf 64328745918533)) (lf 3309885)) (node (node (lf 106113677910169) (lf 138551552344176) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 7231844327605877866504) (lf 1613893) (lf 1613893)) (lf 1135037413930401964) (lf 3359103)) (node (node (lf 1342130966965370924) (lf 9150539909450900865052) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1062963875027648652) (lf 7305649320498383061004) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2089207) (lf 864777999202385950))))) (node (node (node (node (node (lf 1204359) (lf 1008913529518686238) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 9298122869240100470812) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 738667313292935180) (lf 7449731143) (lf 7449731143)) (lf 13872528070710259515448)) (node (node (lf 10403094675) (lf 95666840666158) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 8412724198492798189612) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 7231970434992514236436) (lf 16711852185) (lf 16711852185)) (lf 70926084087873)) (node (node (lf 8043618172539877081226) (lf 1008916277022687304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 16577036300) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789637) (lf 11006902308) (lf 15369789637) (lf 15369789637)) (lf 3547567)) (node (node (lf 106113677893785) (lf 1144050654123114616) (lf 106113677893785) (lf 106113677893785)) (node (lf 954875284611965122) (lf 8707601867903835865096) (lf 954875284611965122) (lf 954875284611965122)) (lf 62129856897071) (lf 756688309610414104))) (node (node (node (lf 565261) (lf 900812293779554344) (lf 565261) (lf 565261)) (node (lf 130304812884109) (lf 7822194193255813709854) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513262256791076936) (lf 8191291194421656813580) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16846250171)) (node (node (lf 954848893111279762) (lf 1026919680415924276) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120639529) (lf 9150593962542034059310) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 87971265249306) (lf 14698569883) (lf 14698569883)) (lf 3260687)) (node (node (lf 103914386186389) (lf 116561319690324) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 936856486645727300) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007367) (lf 114362363281476) (lf 15504007367) (lf 15504007367)) (lf 3391829)) (node (node (lf 55528357437477) (lf 9150296715071022415900) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 891787501600555016) (lf 44535120453701) (lf 44535120453701)) (lf 70926084202577) (lf 1035911486507892760))) (node (node (node (lf 11342651529) (lf 1144021519011135528) (lf 11342651529) (lf 11342651529)) (node (lf 12953428137) (lf 8264916056523206393896) (lf 12953428137) (lf 12953428137)) (node (lf 12544308434414017740820) (lf 693632416530776078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104597409980)) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8254873627) (lf 1008916275210747976) (lf 8254873627) (lf 8254873627)) (node (lf 140202699612319) (lf 130852219371546) (lf 140202699612319) (lf 140202699612319)) (lf 3178785)) (node (node (lf 86441664369572614550798358) (lf 1144031966183538774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 2023552) (lf 17114341567) (lf 17114341567)) (node (lf 136354878750920) (lf 130855172161606) (lf 136354878750920) (lf 136354878750920)) (lf 3408231)) (node (node (lf 6912598055) (lf 774704905331245084) (lf 6912598055) (lf 6912598055)) (node (lf 13490495625) (lf 7674485122781442850828) (lf 13490495625) (lf 13490495625)) (lf 9224480056518695862450) (lf 810733704162213916))) (node (node (node (lf 11745353871) (lf 1116999921515298860) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 9297996777246626889772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 130851414065166) (lf 14430036119) (lf 14430036119)) (lf 70927023841345)) (node (node (lf 12416458905) (lf 1008911878976176192) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101206689) (lf 7231970443788607258660) (lf 15101206689) (lf 15101206689)) (lf 3522869)) (node (node (lf 18144022470681) (lf 1144039659006836836) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 5682263782215928414216) (lf 106115691421857) (lf 106115691421857)) (lf 62129722662957) (lf 3449251)) (node (node (lf 11342766217) (lf 8264979100320919928860) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 6936696424625011425292) (lf 1925315) (lf 1925315)) (lf 16980549861) (lf 85771236016156)))) (node (node (node (node (lf 1335435) (lf 1116979578335592478) (lf 1335435) (lf 1335435)) (node (lf 7315234829) (lf 9298167905236374257692) (lf 7315234829) (lf 7315234829)) (node (lf 7449731087) (lf 846753704350023692) (lf 7449731087) (lf 7449731087)) (lf 2039993)) (node (node (lf 7748434236364146507923) (lf 1135002772938129454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 9150611975841031946284) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 8707745989688981749780) (lf 16711753881) (lf 16711753881)) (lf 3449251)) (node (node (lf 33537319477275) (lf 109964249923656) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 12013699092) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676933) (lf 8707746011679214305340) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 123708011454621) (lf 9297861658262689251352) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 103363220307976) (lf 1630279) (lf 1630279)) (lf 110621361578709332567834702) (lf 810731505138958360))) (node (node (node (lf 10134560903) (lf 963862688562855976) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 774706004842872862) (lf 7449468943) (lf 7449468943)) (node (lf 14027432137) (lf 130851279847436) (lf 14027432137) (lf 14027432137)) (lf 70926889492541)) (node (node (lf 1237015) (lf 107214464221236) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 9371846811632964010042) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 103364428267546) (lf 53332690034719) (lf 53332690034719)) (lf 3375385)) (node (node (lf 720662262378037388) (lf 1135023667417153620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9298010295745849426076) (lf 1112511166905303108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15503777959) (lf 129755526299716) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 125906229436579) (lf 6420223628153316507676) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477224663142154248) (lf 8781587002582412951560) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 958547) (lf 1134990678310223896))) (node (node (node (lf 1171595) (lf 878304193461829676) (lf 1171595) (lf 1171595)) (node (lf 105564794618024) (lf 9371720700947792756776) (lf 105564794618024) (lf 105564794618024)) (node (lf 16443416773) (lf 7231862345302922264590) (lf 16443416773) (lf 16443416773)) (lf 115457138711704186634616894)) (node (node (lf 10330428900450345598996) (lf 1116994971498381370) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001528610971) (lf 1135017065582559304) (lf 138001528610971) (lf 138001528610971)) (node (lf 8265145767599913156766) (lf 8707601881097975398432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424553)) (node (node (lf 122608365609119) (lf 1117015862219309152) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 7231754255613330292744) (lf 12819226783) (lf 12819226783)) (node (lf 136354878521512) (lf 130855843250256) (lf 136354878521512) (lf 136354878521512)) (lf 3285391)) (node (node (lf 11745419399) (lf 6862972507520915324956) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 7231790286609372577804) (lf 876635) (lf 876635)) (lf 8121131093) (lf 864776899690758172))) (node (node (node (lf 1171593) (lf 1144021519279570988) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 9371846803936382615596) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150809) (lf 7231817312605183361044) (lf 14430150809) (lf 14430150809)) (lf 70927023743073)) (node (node (lf 32437673631771) (lf 1035933476740448320) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 891811141637423112) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 7305793448880598712356) (lf 15504023779) (lf 15504023779)) (lf 3506487)) (node (node (lf 53330676293661) (lf 1117019160754192486) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559201) (lf 8191020976244990836744) (lf 12953559201) (lf 12953559201)) (lf 13429734148749317144620) (lf 3219847)) (node (node (lf 12416524453) (lf 9297996768450533867548) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226382986) (lf 87970325725196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16443547829) (lf 1134992877333479452)))) (node (node (node (node (lf 1597603) (lf 1144021518340046878) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 1035913683719208988) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 8191237151226128269324) (lf 14966972615) (lf 14966972615)) (lf 8523833403)) (node (node (lf 46732801155093) (lf 878307492533633076) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 1116987273641852972) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 8781541973183208931348) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3383707)) (node (node (lf 18143888187405) (lf 1135017070347386952) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472885) (lf 12013797408) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369543845) (lf 129754989428796) (lf 15369543845) (lf 15369543845)) (lf 3195211)) (node (node (lf 15101075617) (lf 1008889886931681304) (lf 15101075617) (lf 15101075617)) (node (lf 1468229558850879559) (lf 8191237149027105013768) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 140203773452463) (lf 900803497686532120))) (node (node (node (lf 13355835527) (lf 1026927928699289640) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 9371846796239801221150) (lf 16040452239) (lf 16040452239)) (node (lf 5839167571) (lf 999876091680899084) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347516)) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 8265042170506912530496) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938719) (lf 8707745992987516633114) (lf 52232909938719) (lf 52232909938719)) (lf 3490073)) (node (node (lf 846764701413179532) (lf 1008923977362178134) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523358271) (lf 936857586157355078) (lf 8523358271) (lf 8523358271)) (node (lf 15504023721) (lf 999906878006476868) (lf 15504023721) (lf 15504023721)) (lf 3490135)) (node (node (lf 810742502202319010) (lf 9297915703657241051164) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 110514274869385) (lf 130851011411976) (lf 110514274869385) (lf 110514274869385)) (lf 2023669) (lf 711654512359882780))) (node (node (node (lf 11611119757) (lf 954870334929666092) (lf 11611119757) (lf 11611119757)) (node (lf 1532083) (lf 8264925065921484406828) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672326) (lf 846754803861651470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1148555360443678942)) (node (node (lf 84122774184073) (lf 1144016569262653498) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450842) (lf 1135023662652325972) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 107762877497376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195179)) (node (node (lf 122608365592731) (lf 1144037459983581280) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862583841) (lf 8190984947447971807240) (lf 70922862583841) (lf 70922862583841)) (node (lf 909419) (lf 14899216478) (lf 909419) (lf 909419)) (lf 3482023)) (node (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 5903651734897633214476) (lf 1794253) (lf 1794253)) (lf 8389566517) (lf 954870333855924252))) (node (node (node (lf 14026907785) (lf 900815592314437678) (lf 14026907785) (lf 14026907785)) (node (lf 9002839869819446395028) (lf 9150539918246993887276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868617) (lf 693635715065659412) (lf 16711868617) (lf 16711868617)) (lf 70926889590881)) (node (node (lf 10404369013426501156891) (lf 1116998270033264704) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311901) (lf 9127780360) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 8707745998485074772004) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440955)) (node (node (lf 106113677910173) (lf 136348770959472) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 84671522357256) (lf 1630403) (lf 1630403)) (lf 1135037413930598604) (lf 3441021)) (node (node (lf 12416524425) (lf 9298059818845317169180) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 720652914783420428) (lf 15906480325) (lf 15906480325)) (lf 974951) (lf 756691608145297438)))) (node (node (node (node (lf 303113) (lf 878300894658461736) (lf 303113) (lf 303113)) (node (lf 15906349229) (lf 9298275991627431346204) (lf 15906349229) (lf 15906349229)) (node (lf 16040714383) (lf 108861046964236) (lf 16040714383) (lf 16040714383)) (lf 16980598971)) (node (node (lf 99516339658901) (lf 954870335466537012) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 130851816718356) (lf 6376087579) (lf 6376087579)) (lf 3293453)) (node (node (lf 10478020867438799962132) (lf 1008922877850550356) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103915996946589) (lf 891811143516471332) (lf 103915996946589) (lf 103915996946589)) (node (lf 1892455) (lf 1071960073998024764) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 15235080355) (lf 6420178592157042720796) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712696787118) (lf 963853892469833752))) (node (node (node (lf 1122313) (lf 1116999921246863400) (lf 1122313) (lf 1122313)) (node (lf 1433773) (lf 1134993975838375966) (lf 1433773) (lf 1433773)) (node (lf 8043744303020015894674) (lf 7231790287708884205582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105000128748)) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 9371954901322555981888) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 8781541976481743814682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490077)) (node (node (lf 52229017165847) (lf 1117010364661170262) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341871) (lf 14899634270) (lf 8523341871) (lf 8523341871)) (node (lf 16711983305) (lf 8707800060372300988486) (lf 16711983305) (lf 16711983305)) (lf 3342687)) (node (node (lf 1026919682631073957) (lf 7822194192156302082076) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512009) (lf 1062924287440945160) (lf 13490512009) (lf 13490512009)) (lf 2023651) (lf 774704907143184412))) (node (node (node (lf 148439304617999) (lf 1026927928967725100) (lf 148439304617999) (lf 148439304617999)) (node (lf 33538661720085) (lf 7896044227642150830124) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 108861181181966) (lf 14967038163) (lf 14967038163)) (lf 9408965512754617893054)) (node (node (lf 10805780629) (lf 954868683447631936) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026797) (lf 1135030259722092640) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329633) (lf 8191291205416773091360) (lf 70925010329633) (lf 70925010329633)) (lf 3391797)) (node (node (lf 8191210140627843104910) (lf 1117018061242564708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705601592) (lf 5903597689503081414664) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040943843) (lf 3252619)) (node (node (lf 10920724715757726105608) (lf 9371729701549977747484) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794255) (lf 84671790792716) (lf 1794255) (lf 1794255)) (lf 16980582645) (lf 1026906486276390940))) (node (node (node (lf 1712265) (lf 1008901983371526190) (lf 1712265) (lf 1712265)) (node (lf 1564857) (lf 8412679162496524402732) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 7231862348601457147924) (lf 16711950549) (lf 16711950549)) (lf 70926889394241)) (node (node (lf 6862900449933387776138) (lf 1144019867797536832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899919622172) (lf 891811141905858572) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162274341) (lf 114360215797796) (lf 59930162274341) (lf 59930162274341)) (lf 3350935)) (node (node (lf 12953329823) (lf 139647305891952) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 87970057289736) (lf 55531042054213) (lf 55531042054213)) (lf 9298226494919463764140) (lf 3383707)) (node (node (lf 163834346553388) (lf 9298113862040845713436) (lf 163834346553388) (lf 163834346553388)) (node (lf 5436465223) (lf 7674584201973245181964) (lf 5436465223) (lf 5436465223)) (lf 2023655) (lf 878307491057238046))))) (node (node (node (node (node (lf 1335431) (lf 1026907585788018718) (lf 1335431) (lf 1335431)) (node (lf 7315234853) (lf 9371909845535072895004) (lf 7315234853) (lf 7315234853)) (node (lf 5302181903) (lf 7231970430594467725324) (lf 5302181903) (lf 5302181903)) (lf 1693419988264583224)) (node (node (lf 14161191059) (lf 107214061568046) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 1008900882047959084) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 103364025614356) (lf 16711950537) (lf 16711950537)) (lf 3187075)) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 1112511163147206668) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789605) (lf 1062939680603734052) (lf 15369789605) (lf 15369789605)) (lf 3178821)) (node (node (lf 123705863938201) (lf 1144050657881211000) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026932878649893058) (lf 8781388844198808289288) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 69826572574767) (lf 774702708119928856))) (node (node (node (lf 303125) (lf 900827139132686376) (lf 303125) (lf 303125)) (node (lf 1062952877763625100) (lf 7895981169550786134046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271052884099144) (lf 8781587004781436207116) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 9372081034554964132026)) (node (node (lf 954862087250813074) (lf 1026927929504596020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639513) (lf 9371954891426951331886) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 7231862351899992031258) (lf 16846119067) (lf 16846119067)) (lf 3293455)) (node (node (lf 103914386186381) (lf 1117009265149542484) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 1112503470323793988) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007335) (lf 8707800059272789360708) (lf 15504007335) (lf 15504007335)) (lf 3424597)) (node (node (lf 55528894308389) (lf 9297870667660967264284) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 114358336749576) (lf 40136939708425) (lf 40136939708425)) (lf 70926084186193) (lf 83572212760600))) (node (node (node (lf 13490135177) (lf 810742500255236140) (lf 13490135177) (lf 13490135177)) (node (lf 1417385) (lf 774711502401011752) (lf 1417385) (lf 1417385)) (node (lf 12544308434414017740820) (lf 6936696425724523053070) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087)) (node (node (lf 1253401) (lf 1026922978950807610) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9371954905720602493000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 1062934183045595162) (lf 140202699579551) (lf 140202699579551)) (lf 3277089)) (node (node (lf 88521357615255) (lf 1026943873429831776) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325103) (lf 5460866824533992112136) (lf 12819325103) (lf 12819325103)) (node (lf 136354878750888) (lf 1071965571556163654) (lf 136354878750888) (lf 136354878750888)) (lf 3178861)) (node (node (lf 15503532199) (lf 9150359765465805717532) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 78074720927756) (lf 13490495625) (lf 13490495625)) (lf 2007157) (lf 878300893853155356))) (node (node (node (lf 13892837519) (lf 1135001673426501676) (lf 13892837519) (lf 13892837519)) (node (lf 93091568007182266614972436) (lf 9371783753541599313964) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 9530507278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023808625)) (node (node (lf 12416393353) (lf 1008913531800387648) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 806234502379896840) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709957996704) (lf 103365099356196) (lf 123709957996704) (lf 123709957996704)) (lf 3359031)) (node (node (lf 53328528793629) (lf 1144039662764933220) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575585) (lf 5903624711100845686792) (lf 12953575585) (lf 12953575585)) (lf 68727060930605) (lf 3473785)) (node (node (lf 1384615) (lf 8412553052910864777244) (lf 1384615) (lf 1384615)) (node (lf 1925339) (lf 7231844329804901122060) (lf 1925339) (lf 1925339)) (lf 16980549845) (lf 107212853608476)))) (node (node (node (node (lf 1597579) (lf 1134993976845107230) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 9371954881531346681884) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448519) (lf 7305793435686459179020) (lf 14027448519) (lf 14027448519)) (lf 2056315)) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 9298185928430976794668) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 8781532965983954173972) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1117002668079775816) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 806234503587856410) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 8781532987974186729532) (lf 15906676901) (lf 15906676901)) (lf 3227975)) (node (node (lf 12953329817) (lf 774702706307989528) (lf 12953329817) (lf 12953329817)) (node (lf 47834058006599) (lf 7305793433487435923464) (lf 47834058006599) (lf 47834058006599)) (lf 110620845065368920025317422) (lf 878300893584719896))) (node (node (node (lf 11208302727) (lf 1008898684836642856) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 9150359766565317345310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206729) (lf 9396289548) (lf 15101206729) (lf 15101206729)) (lf 114852675792889672658419772)) (node (node (lf 2080579607) (lf 1116991672963498036) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 1008908578629353530) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 846761400931418138) (lf 69825498701911) (lf 69825498701911)) (lf 3408153)) (node (node (lf 846764701413228692) (lf 1144030862913814612) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564735) (lf 1062957276212330564) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 130855037943876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 99517413531813) (lf 6862945485923151052828) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477224663142137864) (lf 936823497874341896) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1007699) (lf 1135014318682636312))) (node (node (node (lf 1269899) (lf 864785695783780396) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 9297996775047603634216) (lf 434227) (lf 434227)) (node (lf 14295802005) (lf 90169483231246) (lf 14295802005) (lf 14295802005)) (lf 140204578824415)) (node (node (lf 10330428896601853558792) (lf 1116999922454822970) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855787295844221082) (lf 1144024264971518024) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194654) (lf 738678308409212960) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457321)) (node (node (lf 87421577519247) (lf 1117015865977405536) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 7305541231908302716936) (lf 17114325167) (lf 17114325167)) (node (lf 136354744303784) (lf 13959692368) (lf 136354744303784) (lf 136354744303784)) (lf 3309935)) (node (node (lf 15503581351) (lf 7379481341585722294300) (lf 15503581351) (lf 15503581351)) (node (lf 181426532859982) (lf 81373255860236) (lf 181426532859982) (lf 181426532859982)) (lf 8121131061) (lf 878307490923020316))) (node (node (node (lf 1319055) (lf 810743599766863918) (lf 1319055) (lf 1319055)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255881) (lf 7674539170375017906196) (lf 15101255881) (lf 15101255881)) (lf 70927023743041)) (node (node (lf 50031738724379) (lf 1035935129564659776) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977645) (lf 936847137911209992) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 7674728330355460833316) (lf 15772459235) (lf 15772459235)) (lf 3522871)) (node (node (lf 53330676293657) (lf 1135033563021803622) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526433) (lf 666607520231620616) (lf 12953526433) (lf 12953526433)) (lf 13429788193594314407980) (lf 3375485)) (node (node (lf 11342749833) (lf 9371783744745506291740) (lf 11342749833) (lf 11342749833)) (node (lf 14027432133) (lf 8191075021639542636556) (lf 14027432133) (lf 14027432133)) (lf 16443416757) (lf 1135014318951071772)))) (node (node (node (node (lf 873787397950750854) (lf 878296496611885096) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11611185293) (lf 1116978477548830748) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 8707745985290935238668) (lf 16040714439) (lf 16040714439)) (lf 17114833147)) (node (node (lf 46732801187861) (lf 900818890849321012) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 1135001672419770412) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253129368) (lf 114359142055956) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3178765)) (node (node (lf 33537319477269) (lf 1144024265844047944) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557073053) (lf 16577200160) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079461) (lf 12617515068) (lf 134706081079461) (lf 134706081079461)) (lf 3342667)) (node (node (lf 8265006124671624773784) (lf 9371954879332323426328) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023044231) (lf 8707745983091911983112) (lf 127008023044231) (lf 127008023044231)) (lf 1144045712696983758) (lf 900827138058944536))) (node (node (node (lf 13355901063) (lf 92368305782824) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1008893185466564638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107619411) (lf 8781713105571002810380) (lf 6107619411) (lf 6107619411)) (lf 14020102025498824900668)) (node (node (lf 10671562903) (lf 1144013270727770164) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1008911877164236864) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 8781532969282489057306) (lf 69825364418591) (lf 69825364418591)) (lf 3522841)) (node (node (lf 1302559) (lf 1026938372113596502) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 16577511494) (lf 4228341807) (lf 4228341807)) (node (lf 16711999689) (lf 8781713136357328388164) (lf 16711999689) (lf 16711999689)) (lf 3539287)) (node (node (lf 1026915284316102818) (lf 6420241642551826022428) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399367) (lf 9127854088) (lf 14027399367) (lf 14027399367)) (lf 2056437) (lf 878288799225069596))) (node (node (node (lf 918828892453707914) (lf 1008900883859898412) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466531) (lf 9150368781461153497132) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 7305793436785970806798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1148555360443678910)) (node (node (lf 10268893333) (lf 1144021520219095098) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 1008923971792142422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8191237162221244547104) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 7010483411371519295630) (lf 1144037463741677664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862567457) (lf 8781280757807751200776) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235)) (lf 3359091)) (node (node (lf 10920724715757726105608) (lf 8486285986010308657180) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925325) (lf 6051225687487578062860) (lf 1925325) (lf 1925325)) (lf 7852564565) (lf 963856091493089308))) (node (node (node (lf 1319053) (lf 900827139535339566) (lf 1319053) (lf 1319053)) (node (lf 9002857884217955877012) (lf 9298113870836938735660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430052505) (lf 7231844334202947633172) (lf 14430052505) (lf 14430052505)) (lf 70926889590849)) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810925) (lf 16577003528) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 8781532974780047196196) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 123705863954589) (lf 136352529055856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 8191047997842755108872) (lf 1728707) (lf 1728707)) (lf 1135037413930598572) (lf 3506557)) (node (node (lf 3959808045) (lf 9371846795140289593372) (lf 3959808045) (lf 3959808045)) (node (lf 13758931085) (lf 6936714439023520940044) (lf 13758931085) (lf 13758931085)) (lf 974935) (lf 774706006654812190)))) (node (node (node (node (lf 565257) (lf 837761898996252712) (lf 565257) (lf 565257)) (node (lf 15906218125) (lf 9372062967922403770396) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 8707754992490189996044) (lf 1712209) (lf 1712209)) (lf 17114816747)) (node (node (lf 117110136316053) (lf 963869285632622644) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 9372080991117006307372) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 1062930884510711828) (lf 14967070931) (lf 14967070931)) (lf 3162383)) (node (node (lf 88521223397525) (lf 1026937272601968724) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100905971885) (lf 936847139790258212) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400242012121219110) (lf 108864805060676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293521)) (node (node (lf 1017911383462019235) (lf 7895918118056491204636) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466154191170060422) (lf 8191246156226359771144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1144045712428351662) (lf 1008889888743620632))) (node (node (node (lf 40134926082057) (lf 1134999474403246120) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953444521) (lf 9372080983420424912926) (lf 12953444521) (lf 12953444521)) (node (lf 1744981) (lf 81373390077966) (lf 1744981) (lf 1744981)) (lf 1139548161054703804)) (node (node (lf 14429642899) (lf 900827140340645946) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1135012667536048192) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 114359544709146) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408159)) (node (node (lf 52229017165839) (lf 1135024763170685014) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 15839158380) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 936857582734803014) (lf 16711983273) (lf 16711983273)) (lf 3514795)) (node (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 5903597691702104670220) (lf 14027399365) (lf 14027399365)) (lf 2056419) (lf 878296495806578716))) (node (node (node (lf 1216014783430770703) (lf 94567329038380) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64324987297813) (lf 8412553061706957799468) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 114358739402766) (lf 14430134471) (lf 14430134471)) (lf 70927023841401)) (node (node (lf 10268876937) (lf 954870336271843392) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 1144037459111051360) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 122056528871456) (lf 70925010214945) (lf 70925010214945)) (lf 3424565)) (node (node (lf 8191210140627843072142) (lf 1117018065000661092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241696) (lf 7231763262812585050120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846282987) (lf 3375481)) (node (node (lf 1333096278779019272) (lf 7379508363183486566428) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1925327) (lf 8191048000041778364428) (lf 1925327) (lf 1925327)) (lf 16712114405) (lf 1026927927893983260))) (node (node (node (lf 1712289) (lf 1008913530592428078) (lf 1712289) (lf 1712289)) (node (lf 1515687) (lf 9150548925446248644652) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 7674584206371291693076) (lf 15101239449) (lf 15101239449)) (lf 70926621089889)) (node (node (lf 8043492070650799079562) (lf 1144021520621748288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 9395658764) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418382426180) (lf 122056797306916) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375425)) (node (node (lf 15100813471) (lf 139651063988336) (lf 15100813471) (lf 15100813471)) (node (lf 1459221260487163973) (lf 7231862342004387381256) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 1135037413527748780) (lf 3408255)) (node (node (lf 163834346553390) (lf 8265105201110486532124) (lf 163834346553390) (lf 163834346553390)) (node (lf 6376005711) (lf 90169349013516) (lf 6376005711) (lf 6376005711)) (lf 2023639) (lf 963857191004717086))))) (node (node (node (node (node (lf 1597575) (lf 86870747643934) (lf 1597575) (lf 1597575)) (node (lf 4094009357) (lf 1008892085954936860) (lf 4094009357) (lf 4094009357)) (node (lf 7449862223) (lf 103363488743436) (lf 7449862223) (lf 7449862223)) (lf 1693423836756623416)) (node (node (lf 10403111059) (lf 1116988374428614702) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 9150593961442522431532) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 7305793440084505690132) (lf 15101141145) (lf 15101141145)) (lf 3219847)) (node (node (lf 18143888236565) (lf 1026930675532202056) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021045) (lf 12013649934) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 7305793462074738245692) (lf 130307497681061) (lf 130307497681061)) (lf 3227973)) (node (node (lf 12953329821) (lf 1144052853146370172) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276696404162) (lf 7231970428395444469768) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 61030076833839) (lf 878296495538143256))) (node (node (node (lf 565269) (lf 954855489308098600) (lf 565269) (lf 565269)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 122055186694156) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2072701)) (node (node (lf 954862087519248530) (lf 1035926879670681652) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 1135002771931398190) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 738675009874329626) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 103914654638229) (lf 1117009268907638868) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401697948) (lf 13154803780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040911047) (lf 8781587035567761784900) (lf 16040911047) (lf 16040911047)) (lf 3490133)) (node (node (lf 55528894341157) (lf 9371657643955939688476) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 8191291192222633558024) (lf 44535120453641) (lf 44535120453641)) (lf 1657395039200723052) (lf 107212585173016))) (node (node (node (lf 900812294652502150) (lf 878300894926897196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1581229) (lf 9150359772062875484200) (lf 1581229) (lf 1581229)) (node (lf 14295916741) (lf 7231844330904412749838) (lf 14295916741) (lf 14295916741)) (lf 70927023726687)) (node (node (lf 18143619751945) (lf 102263910432826) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001528627387) (lf 9371972920119112007752) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699514015) (lf 7231862355198526914592) (lf 140202699514015) (lf 140202699514015)) (lf 3375401)) (node (node (lf 105014166282395) (lf 123154631360608) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 5682227753418909384712) (lf 12819325087) (lf 12819325087)) (node (lf 126459139653800) (lf 122059750096976) (lf 126459139653800) (lf 126459139653800)) (lf 3195245)) (node (node (lf 11745419427) (lf 9297933718055750565916) (lf 11745419427) (lf 11745419427)) (node (lf 1712329) (lf 8190993956846249820172) (lf 1712329) (lf 1712329)) (lf 8389599349) (lf 837755301926486044))) (node (node (node (lf 7600842271574514024582) (lf 1135014320024813612) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447589) (lf 8412616112101741101100) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 5903651739295679725588) (lf 15101255893) (lf 15101255893)) (lf 70927023808609)) (node (node (lf 6789122479188201341064) (lf 1026926277485690944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064438813) (lf 882803942382665736) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859683) (lf 8707709969688055742500) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 35736342749209) (lf 126453166243942) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 7231790284410349322248) (lf 12953559225) (lf 12953559225)) (lf 68726792429613) (lf 3506553)) (node (node (lf 11342749833) (lf 837755300114546716) (lf 11342749833) (lf 11342749833)) (node (lf 1794187) (lf 7305631306099873546252) (lf 1794187) (lf 1794187)) (lf 16980549813) (lf 1116978478823964700)))) (node (node (node (node (lf 1335443) (lf 1135014319085289502) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9150611967044938924060) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 7674728317161321299980) (lf 14966989007) (lf 14966989007)) (lf 8523849851)) (node (node (lf 29139004497941) (lf 1144009972192886830) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 9150620983040286703660) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 882786899415564308) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3514795)) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138605) (lf 12013748250) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547845) (lf 114361826410556) (lf 16443547845) (lf 16443547845)) (lf 3490121)) (node (node (lf 15100813465) (lf 837753101091291160) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 7674728314962298044424) (lf 56630687899719) (lf 56630687899719)) (lf 110621361578709332567638062) (lf 864774700667502616))) (node (node (node (lf 13355786375) (lf 1008913530189774888) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 9371720695450234617886) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 8707863078881247084556) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 14020102025499227619388)) (node (node (lf 5838675991) (lf 1116999922052169780) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 9150593969139103825978) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 107762474844186) (lf 53332690001951) (lf 53332690001951)) (lf 3424537)) (node (node (lf 846764701413228684) (lf 1144030866671910996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592315) (lf 1071964475467087940) (lf 4362592315) (lf 4362592315)) (node (lf 16711999717) (lf 13154385988) (lf 16711999717) (lf 16711999717)) (lf 3424599)) (node (node (lf 125906229469349) (lf 7379454319987958022172) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 122054918258696) (lf 13490512069) (lf 13490512069)) (lf 811091) (lf 1143997877564981272))) (node (node (node (lf 1155085) (lf 878307491996762156) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 9371846801737359360040) (lf 483379) (lf 483379)) (node (lf 1098995421161226388) (lf 7231970431693979353102) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204578824383)) (node (node (lf 10330428900450345598984) (lf 1135009370007896122) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004373065261234) (lf 9372081006510169096264) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161129118) (lf 103364830920736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506473)) (node (node (lf 122606218076311) (lf 1135030260728823904) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 7674476113383164837896) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 129757271130206) (lf 7449976939) (lf 7449976939)) (lf 3342703)) (node (node (lf 15503515783) (lf 7822203199355556839452) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 8191020978444014092300) (lf 1695949) (lf 1695949)) (lf 8389566565) (lf 900805696709787676))) (node (node (node (lf 1712271) (lf 864786795295408174) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424759972) (lf 8265096202707324796972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 84672327663636) (lf 16711950551) (lf 16711950551)) (lf 70927023611969)) (node (node (lf 1270046982769180699) (lf 105562445316160) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 68723839311925) (lf 9127223304) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 107763145932836) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 10625756950164884652056) (lf 1144040758518464614) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 869299194305118368) (lf 7231817306008113594376) (lf 869299194305118368) (lf 869299194305118368)) (lf 13429788191944845590572) (lf 3391869)) (node (node (lf 1515689) (lf 900805694897848348) (lf 1515689) (lf 1515689)) (node (lf 15906513101) (lf 8707583855704349605900) (lf 15906513101) (lf 15906513101)) (lf 991351) (lf 1144000076588236828)))) (node (node (node (node (lf 106505) (lf 783718703467708456) (lf 106505) (lf 106505)) (node (lf 15906218149) (lf 1134992876326748188) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 8781532961585907662860) (lf 13893165199) (lf 13893165199)) (lf 16980599019)) (node (node (lf 10182981059645553180693) (lf 900827139937992756) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3825639449) (lf 1144008871808729132) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 8191291198819703324692) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195149)) (node (node (lf 33537319477261) (lf 1144024269602144328) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472877) (lf 882803944261713956) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497435301) (lf 999902479959965756) (lf 130307497435301) (lf 130307497435301)) (lf 3178833)) (node (node (lf 11208532131) (lf 1134990677303492632) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 8781532959386884407304) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1144045712696983726) (lf 954846693215076376))) (node (node (node (lf 13356032135) (lf 107213658914856) (lf 13356032135) (lf 13356032135)) (node (lf 11745468585) (lf 9371954882630858309662) (lf 11745468585) (lf 11745468585)) (node (lf 14430150867) (lf 1062926486464200716) (lf 14430150867) (lf 14430150867)) (lf 139105067180221)) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 9150593972437638709312) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 108861986488346) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395)) (node (node (lf 18144022454287) (lf 117657073221718) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 13960110160) (lf 4228341791) (lf 4228341791)) (node (lf 16711999657) (lf 114362497499206) (lf 16711999657) (lf 16711999657)) (lf 3162463)) (node (node (lf 1026919682362613922) (lf 6862963500321660567580) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646791) (lf 999873892657643528) (lf 1646791) (lf 1646791)) (lf 2007251) (lf 756690508633669660))) (node (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 9297942734051098345516) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 107761669537806) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1148555360443547838)) (node (node (lf 10805780631) (lf 900825487919087680) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 1035951067114553440) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 108862389141536) (lf 70925010329681) (lf 70925010329681)) (lf 3440943)) (node (node (lf 8191075032088930599054) (lf 125353654616164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862534689) (lf 630578723212591112) (lf 70922862534689) (lf 70922862534689)) (node (lf 15906726115) (lf 15838740588) (lf 15906726115) (lf 15906726115)) (lf 3391859)) (node (node (lf 1333096278779019300) (lf 9150368772665060474908) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1679499) (lf 7231817308207136849932) (lf 1679499) (lf 1679499)) (lf 7852564533) (lf 1008892087766876188))) (node (node (node (lf 1712269) (lf 954858787842981934) (lf 1712269) (lf 1712269)) (node (lf 466967) (lf 9371900847131911159852) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 87970862596116) (lf 16711868569) (lf 16711868569)) (lf 70926889525345)) (node (node (lf 102815008776339) (lf 1135012668542779456) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810909) (lf 1062947927477813256) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 882795695508586532) (lf 59930162520133) (lf 59930162520133)) (lf 3522875)) (node (node (lf 10805829785) (lf 138547794247792) (lf 10805829785) (lf 10805829785)) (node (lf 1859779) (lf 6936696422425988169736) (lf 1859779) (lf 1859779)) (lf 1067481769849749676) (lf 3539325)) (node (node (lf 163834346455084) (lf 954848890426392604) (lf 163834346455084) (lf 163834346455084)) (node (lf 15906480269) (lf 7231862344203410636812) (lf 15906480269) (lf 15906480269)) (lf 2040055) (lf 810734803673841694)))) (node (node (node (node (lf 172045) (lf 864783496760524840) (lf 172045) (lf 172045)) (node (lf 103915460010125) (lf 9372080982320913285148) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 8781541968785162420236) (lf 62128917192777) (lf 62128917192777)) (lf 17114816731)) (node (node (lf 117110136348821) (lf 1008905281906409524) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 9371846805035894243374) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 1071938083765469204) (lf 16846151899) (lf 16846151899)) (lf 3211535)) (node (node (lf 103914654638235) (lf 1026937276360065108) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971869) (lf 16577232932) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208400242012120989734) (lf 8191246189211708604484) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342673)) (node (node (lf 1351717) (lf 8264852999531353325596) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 8707754990291166740488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 70926084202605) (lf 1008913529116033048))) (node (node (node (lf 10268778631) (lf 1135014319756378152) (lf 10268778631) (lf 10268778631)) (node (lf 1433769) (lf 6862963506918730334248) (lf 1433769) (lf 1433769)) (node (lf 1531287650685304900) (lf 666610818766503950) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139105000128700)) (node (node (lf 14429708439) (lf 963872584167505978) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 9371900862525073948744) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862871) (lf 122056126218266) (lf 140202833862871) (lf 140202833862871)) (lf 3440927)) (node (node (lf 17044242358287) (lf 1135024766928781398) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575599) (lf 16577839214) (lf 12953575599) (lf 12953575599)) (node (lf 15369576617) (lf 122059079008326) (lf 15369576617) (lf 15369576617)) (lf 3375461)) (node (node (lf 3154452519) (lf 8264916049926136627228) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 6051171644292049518604) (lf 14027399365) (lf 14027399365)) (lf 2056403) (lf 783712106397941788))) (node (node (node (lf 1216014783430770703) (lf 107213927350316) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93089501971846011145191444) (lf 837764096207568940) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967038151) (lf 122055320911886) (lf 14967038151) (lf 14967038151)) (lf 70927023841393)) (node (node (lf 12416393365) (lf 963875882702389312) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 9298276029010826690656) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321425) (lf 129753110380576) (lf 15101321425) (lf 15101321425)) (lf 3473717)) (node (node (lf 8191210140077751713934) (lf 1135032459752079460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705568800) (lf 7674485120582419595272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1941613) (lf 3408249)) (node (node (lf 92919941079177) (lf 7379535384781250838556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695883) (lf 693631317019148300) (lf 1695883) (lf 1695883)) (lf 16712114389) (lf 1035913685531148316))) (node (node (node (lf 936836692953890952) (lf 1026916381881040942) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1515671) (lf 9298122878036193493036) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 90169885884436) (lf 16711852233) (lf 16711852233)) (lf 70926621089857)) (node (node (lf 8043618172539944263818) (lf 954873081494143048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187741) (lf 12013633548) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382426148) (lf 129753378816036) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408193)) (node (node (lf 123708011454623) (lf 1135043454868357240) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 90169080578056) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 702645114081869848)) (node (node (lf 1417261) (lf 963856089681149980) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8191093036038052151308) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 963877533244899358))))))
set_option maxRecDepth 524288 in
private def p23852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134025800b0012000414a829b05421e2c3c7825104e609c41238361036a056c29780c303a20a42387c04d0092002405280a3025e0c6c188824a82db0f7c000800d07320134024812b02da1e4c47f87cf0d9f0244345cc6f0a3f2f341d5c10918ed0cc6026804916c60cc45b2416d837e0134024816d0fa21e5c48c803d015e0774366868d0d620334067810702262d1a0b6c1bf07d20f7c0b683ab03ba075c01e819f0f3609cc3c581a5012a1e8429785990f46160c1c78c92875706fc36386c90d261a243a08723075600f43cd8433075a1e8c29787a10baa0dec21f43ad8bea160c1c7851e87571b3c347870f0d9a1a3435883ab075a0dec34587a10f3614bc1c787a28d170134024809101a22d8c198c109168905b63bf87d5007a17d4057843303ba1b1c36786930d1e1cac3878457075a0e3c1bd87df0a5e1f6a0b5c3df07ae0134024816d02d60f1c2178909106a25cc441807d091211ec23781bf0f4a248449b82a1007a02bc0ee86cd0d1a1ac4066808d012204ac3f1416b82da0fa41ef83d7009a012c024800d0002220c5af883512e616642cd81bf0c16182429a852f0a5224241c28957162e091c477829b16920cc403f804716de120c24482731242251c454812b06f606943f1816b198d0cc64ab800902c20cc40d288a904a209cc13780db024e0c74051897708f619ec4a3433186620a6c0df83e907ae013402481d70d961a2c380835905ae08942b98d89118e0b6415f88a9161a09ba5a4c909106a012c024800b033e084c0db81d704a21b34138868d011a2dbc358807f02c2036c3d2803d01a12c5e4ab83d7001a0e14484883507d2002c000885d049615dc0da81a306862c5c3d2804716912c5e2fb804b0092120c0c6892100fe0dec06c8b1705212d7e5af89729b1f13140af4b49807a2d226c5c2530bf218842e14bab8506170a422c84503460684451484590b206944224b9591ce068c4264b9384a209ba5afc835037e2d7c5c9847f0906242401e87a497270124025803b00fe05841f383df07ae00344908b9312120e0c01e87a508ee12240bb8937128e201c26584af1a8e0ea46944b938c12182c2fb84850a6a122c239894712ce1e9449b85f3015e2e4c349872b1aca129c25784ad100e25ec1a7865897270a8435586c70196075c0468093033e22a4139c25104e52d7e41a81bf00022e4c5af848908f61e94023892105420774366868d0d622e525afc04d0092251c5d5847716be01e45b7812b0fc6362c26e8cbd192a04346104d8b809631241158ce096bf251c1f383df009601245af84d700fe05dc2658bae975720d40df80010f4a011c15081dd0d9a1a343588b5f09ba033c5ca80af124211a449b4b5f80962eac1158b5e972b012c024807f02c2033c06880ad0122201c0b887e29727121429a848b08fe11cc4a389670f4a248449b85f3054210cc05781dd0d8e1b34349868d0e561ac422a84db019d2e3630a863a96df00045aec0dd008d1b4e0fa88ca8d3b19ec4bf46858792011a1c6c38f171905b65c9857f07ce0f7c1eb804b009208c441a89730bee05b401d838d121200f43d2847709120904217894711de01fc337867b02ee25ec4bb84cb0c2a195a1c6c5350a76122c4b389570f4a17cc0e082a11ab21d0411d869310ba1b1c0d181d682db20d42bf816d121214d429d848b12ce255c3d285f303820a846ac81dd0e821dec363416d8bee20d4118857f07d20f7c1c6852f0b2a259c2f981c1048223bc14d81dd0d8e1b34349868d0e821ac428f838f126e11bc23b89470f4a19ec0b68977019e18540568657098a201a1c6c3a10c12182c11782310002151c2c985270a4225ec1c6804709121a12343c66f11dd0e364bd8227071a1a164a3866f1b210e364ab83d7074200341c285f707d20f9c025804900120004244847b08de248449b843b06f62e345a58ae716ba0e3414885c3018604d402f869d0d3e1a1434387450da62dbc31385730c4a2e5415e820b0aa207e25b7c04d16de01245a589770c36231c15f8b870c6e2e5410585510ad92e4e1f383df07ae012c00680011b260e846c785fb039a08d419f834d069620d44b988ef12f6201c2978d8b070a255c4a3848908f611bc02387a5124224dc269803d06f612d45c94d9392e624242fb8485128e362c6c8c24111dd363e41a897312ce07042fb85f3048223bc14d8d8b128e122423d846f0f4a248449b803d015e0e3c21981dd08ae1b1c6c6c77b0e55362e33d866f12ee25ec1a686150ca92d3e5a78b4b07462d325a4c0491692082c5c14643832e07420a3c147028a040412982cf0b720a42136c25104d9190632185b50c813626129861b05a5361e12982cc9b0b0d0c32b470788be0e62374c75b0e0d11662fa84588daf08b413c86d70ec61ba21cdc3730735360e05a80b309960f9c00a4d81854e0dba6bfc1c9038e16626bec6190c7d35ee2aa85769af31dac3694d7780b635ae6b586d29aeb12841f547098ed21c226b9c77b0dc91b4636887690d29358e1a786151ac535c634a8d6f8ed21a726b6c7690d6d35ae3b5869e9ad31d2439c869a9acf17443174d65886611526b1c5f90982195a6b0c5fb038a0a426afc3490c420b426aec3f50709356e2fc8593039a14b227fc4e909fd0bb6149824d034e0bb413041e583de07941484d5989d21472300c5ef0c01) (q (ReplayFast.packedGroup 6 0x1a142a587a30a990cc60258049001221a443983310cda238c244847b090a1e3c34288db11ae01fc01e84e102fa06243fc86d30f950cc602580490012254c244847b090a1a143d7892d122a01fc01e84e102fa062440880a306621fba439c6830cd623ea434c8690912122c23b83e707be1324026804b00920634481824116de03640ab812b10e619ac3f78811122a25040b2841f095e336a439c3e907be166c1f384c9100221ec4a989310b0a12d46a84869809a012c024868500fe0904123836503260dac6c388450cd621ec42a81f511812116447886903ea234a405c319025d1b4e05183308d1b15dc31d42f190161b4c342868d05e20d0c0b6804d108a2d541b58d871196090443948458d0a14d42398844920f17e41f483df001600042cc81d10cb2195448388878b820a42422c3430bf20fa41f383df16aa05ec12084cb0b321962358c6cd0ea61ac2405c6d30d0a1a34178834302da05ac443880b16aa01341b58d8711820904123887b03ea2152405c685009a012c0248677108a188430a87ab1222202c467803d16e20afc5c4836b00fd21161a185f90caa21141f483df04821662483c0090002118458648458bf20d0c32b86550c12182c342800b0a5e14842948b55168e09440db8907163a091c422490784a20fa41eb85a5083e241c44a81a5048e15dc5904b47801200042e1829108b62c360a480c2910f1a142fc894b092a1ea424b854b0a9a243433b85e9086e13ac20f803d12fe2bb430a85c28d0b000434246d38d1a0bc41a1816b05622c3406c80e106de091c120888716be252c33b86d2910f17e41f483df0cae19642e088ff0b311b4e430888712fe0c043694b0d82da0bc4481c04b0092063403f480b8cee107c488478987ce0f7c026804b001a002c00084cb1b0605e40aa468d85e20d0c0b683df0096012400680010d1a121c0c882b1091211f4238854b0a9a0e6449d892509d6356c44381bf00fe17d42fc804d009600ec5b780d902aa202c05887890d8e1a4c3958d65094e195c32c85c111ff14a4148478983ba076414a819f115a1bf62f582728d1b000434282f102da012c024819300fd0cc60488b0c85e317e40b583e907ce0f7c00680090662058448182f109c2063c346848508da11e447987a9127610ec33c829b0bea02bc4bf86150cae194c141832d069a0d242cc8521110e232c2e181bf049e179c13c88ad0dca0b6434986fd06b11a360b5833112060bc40c784e111fe182c304847b08de1e2434688d70cf22d1a3c4c7890012000401e88d70cf205f448880c316b32464573824a8f1317e43c787890cf2092c48c87aa8d1b05842fc8b470cf21e3c46d88df054217d40578433019e1aac35886930d1a1cac366845703ba0e3c0df88eb10de164c1a68658968f0024000817d0312030c0518ae704962464494880d0fd62c3404887aa961b01340258b5916d605045b14ae78bf20d3432b86590b8208bc14848ff8bf223cc2a6867912fe18542f186570c760d3447f490380020f24070804685e305ac58688770c120cc40b682f10f3b246412542f1961a18542fc834d0caa195c2c9822f0c160f9c1ef83d7001a08ec5a38b650d061e7417884cb08e611a422f846112060e0c148803d15da2b9c575c3a315d50bc63ce8855001600240a4817105221f5c128825305e206cc44f80a1064606840478c7896cb182430583e907ce0f5c006800b0012238c426878f16ca14ec23f8473036a15dc27988e7172a10ec2b18b210b852d9647583df00020e6c46b841f007a2bb45cc8291071e118446f4b4787ce0f7c0bb847709950cc62fc816d02d60cc41a68b4710ee2c3430a865716aa2d7e1f383df009a012c00083c9008e036423b815509952d56025804900fd2d1e198816d009601240008b47091212145a4c04700fd1e4e1a685f90cae17043c94b47869a17e40b5804b009223cc33c897f0c2a19542c9854b162f0f2403f433182da05ac0258049000201fc1e4804704960cc443b860912322c3658686830cee23da586c8e30cf2253a48cc6150c76086c31f487791e61a0c4a5433182d60f5c006848908fa152c2a688f3070613ac33c897f0c2a178c2b8863d042614620b6c16b07be0f5c1e3842f09be05b42a5854d0bf60cc443b88f30cf225fc30a85e30ca618ec32b859311ff15c41a488870da6218243bc54b0bf60d0c6c286590c42164c4658873910e091c0fa8860866305ac1e3816d0a9615341ef83d7085e138c1f3800d001200044c1866d0cbe23cc4bf83310f4711f423882b1070610ec1cc85e309d617ec1f483df00160904123859b0a5a0a1414485c306de18dc189879b83661462198c983121a15341f483df0092000402387a9007a090412388870b3621842c28b550416080c5dc850d170905b61e383df07ae10bc26f84e3083a01340248009000217dc3058609091211ec237804702da09043cd8789066202940518251025e0c7c3c987a30cf2197c47d47a391ee19b44c34793809a012c0048001069a19640ad822f01860a42198c04d009204ac19887928f131e3c33c866d0f561e243d7479b91b619e433689290f1224b2198c04d00920cc4048803d0a3e235c0b48c668f271f2c33c866d0fd61fbc3c4c615069a195a0b6c0490002011c026870f02561e4c0b688730f1221dc3df803d0663024419847938bee) (ReplayFast.packedGroup 6 0x205c49e8898902f094418982a70bce09c22d5c78b0d661a3c3b3816b054a1d042c988c10bfe17bc2f284790b56199430285cd0a9a22d41288313054e09bc28686408b5725ec23385aa90170134024880a8b571acc34787670d561a4c39582a50bde013402589370c0a02bc2d58455094e12d40ab88068f2f164c0b588410cca20d23c5c8c103261d023c1c9150cca24223a0c59302d61d0447d866511dd1d062c9816b0cfe19a44bd46d9809a012400480a3014a0c7c097459382d6230436c804d00921d0425384df09c212fc26088bf0b261e0c40f83430efe2e641b7812f054e1edc49e88188eff1e0c004831906261edc40c80a11279164e0b588c10db21d0426f84e10982129c25f88bf0b2616bc3c787850efe2e623c2c04d009204ac6c787ca8eff1e3c02680490efe224418f8307063a09a43e588b9109a058c0758bd3040632823bfc2d7001209644bf80a1064221322c9c61500121dfc3d18b490b26179440b863f0fee0b5c18c83170142364a3bfc61506860134024878517320dbc097863f054e1dfc2f2878b0d1602543cb478585ae0c4c18b878b12fe1e125a4c04b00920004056859308f22d226c9c93d19cb25fc3dd45938c2a17e41a186550afe1eac15180091b260c6418980a318ce339412685cd127a164c28e87de9b270d0c30a85ef009a01245cc836f025e18fc15385c50c0a1d74349872b18ce24f43e88d650fa93396024804d02560c4c6728c679132364c3e148bf8bde012c024800106a219fc14f85af0f4a24dc6ca80ad02ce033c03f86ab008e1a4c23c872b1aca24823a0c6150bf2361432b832d06920d3c1a685af10de1d043c7867f0f4921be40f867f10691d0605682a50e82178c31d857110de19fc4638d97110521be45c886f03ea21323a0c5ef117e19fc45c886f0e82239a45fc5ef118e220c4ab8741849e06fc2e48c668b5f1fe433f88068a3b17bc0e086050eba1a4c372872b0e8209e428e85af08aa22fc19b87fc91ef1dec3ae46d98db223da6cbc1f510b93656025804916df00ec03f48f782d622c645886750ce223ba458c9770cfe23da178c2f101951d4e15185ef16dd1b363a986cc8db305ac36c88b110ca19c442e48b182d622c44454929925219c4490488b8482222a6c9c0910d1522c61a187ab02d607d45ca483d809a012c26081568f570134129862105a91b660b587ab00121b641878315014223040b588b1107a36463f586710fc522c645886711151363e0b1886899cb0a942f7824d0b9a24f43df87c70f6606fc19a80ad18cf09e437286930eba181249ec08f0d1520f604781930d151b660b587ab0db2203641e867110691eae3d586710f491b660b583430472230436c82a703260dba3d1c0af015a1ff236cc88b037e1b6405780ad101a19c449b87a3100d222e441867111151b661518b710bde01340248b95049e0cd413c86e50d261b643ae8193025e24f44bb88a90fc6171c172808f04c524f615185ef0ce222c42e68604918305ac460893d10aa091c6494b8592a619944a3493d82d619f441a8b8502d6319c4a7480d815e02b449e87a31019319e633816b0cfa230402680490016185442e831716e219045cc863f0262231c2b885e70fc606dc4ab88a905c606946724d83812a03ac6374cdb8cfa23ba460c16b1182319c649c8e30cfe251a63cc7010ec31d8c3b04c6796aa05aa5dcc34f08b6132a460c16b1182253e4a789470ce625da4a7c6710cfa253a5cac8cf0ce2231a460c16b11820b5c1898b95113f25fc44f867d11512e560b5882d0cfa20d2460c1ff118219f4339866717292e6600486150c7e17942f380a4972b0fa41eb897b12ee190430a8b898aee178c31f48c1972a061c5b888c1171220b25cacb71118220b40268049025e2e263eb82e7128e19943388953129e25fc30a887b113d2e1633e866712f509d6128827496e3013441cc25310712dbe0ee860516cb1b343a9876496bf0944153827096ab19f45a3c68111dd2c7628281b4961b227c4bfc2a30bde09342e681a11223181413086d30ebd241e483894f0cea238a483c6730d0223da0adc34102a9055e0ab828b02b5240e026804902561f9c04a868a91a710cc34787270881223e2de863a8f470d3c3d1487b8bce18fa345c04d00921a2a434c04d00922fac63b810d19451abe3b186ae90730cf416648178bda0c4c31f47a3809a012c05f8d8e8f3b1c3c06547938ee21ab23aac6930eaa16c23a8cd8d0d551c3e35686d38ee21b6a0afc27f04f60134025815509c2057a367c6210cad1b2e34986e504f11a16380851f8ec61b2a198c77b0e810bc635787630e0105b6025804909be138403f416b82d605b441c82f10a3e0cc231ec7530ea1147e2fb848908ee20b43418677103e20f41a186150f12195a198c2f10662182430583e907ae012c024868500fe147c41686830cee207c41e83430482091c1b58615120e18f429785768a3f0024000846f032613840be881f018619e4573879d10790cc630583df07ae013402483c7085e138c26f848908f611bc3c188270f261c3c09586cf0f6d0bc61f483df009a0124420866b0cda20b440f848908f61e0c41381930482166c40b870f025616143db80910a3e31c20b6c16b02da0bc419889830cd619b432f894b11e625fc1f383df07ae012c024800d001200040c9807f0792))) (q (ReplayFast.packedGroup 6 0x162427485330a72179c47388d711220dec14c8605087e1d7a218c5cb0c2a17e42f7846d08e212fc46b878f0cae1b542c482a50516149c299860508ca239c3af843106f610fe3448723087d098e058843308ad08de0af80ab0cfe098c11b453f87d20f5c0268049025e18ec176c3210aed098e30a85f907ce0f7c0268049001a002400082630bc614f4299853f121a25ac1cd858909c212fc31d893b0ae21434280838f10c213f42e1843b0892037c17644fd80922c6c1018afa84c71854026804904c6121423c84870a7224943d4858909c213f436c812b0bce240c63345898c2a17e41f483df0b11098e1f483e707be0f5c006800b001200040b58537121a098c38385270da9098e0b688cb049e256c30a86870b6e17142f285e7124a22b41bd82d904c617e425f865705161192131c9251276124c21982630dc21a3c393843e85db04ac3f342638526013402482ed04c6218404a87e7030a0c8409746938f3a0352343c61507d20f5c31f863b043615da27ec3e907ae0024270863f0c7615dc18e8321014e037c3f344e98c2a17e432b86d5050614842e1416b8c2a150c2ed847b08de10ec0b5863a846f19b433f815f01560fa41ef83d7001a00044c185410a6e122423d846f0a7a0e1448a839b0b2a25bc3d7892d1282258c2f984e90baa10cc1c780af06f6115c690872b0b3e1a4c39f84fc82bf1b8c0af83df01561b8c11b85f70bb614dc00683e9001614f42798687047e1662372c3c7085d1b8e12480aa8d1709342e6868a8d23117c265468b8bde0a6448846878c2a19545d5861507ce0f7c36a8bb90ca9162632b86d50a3b0d342cc4237846e251c5a38972846f21dc11b867d11c508de33f8681128d057e11b88e302be254a11bc8730d0e25ea0b5c5f90a6e14f427985770b860a0c32a82370b31057e3368946819f142c1c240ab82d602ac5aa8588815705ac2c486670cfa14740af80cf01560ac441a897b06860dbc16b83170626227c42e45af8bde172c6b2860511ee1caa2c4c51d02be033c055816b105a16245c282b106860dbc16b831706262c3442a458982d6033c649451d819e05ac28e8589192516ae13c8d730d8d164e2f382728b1305ac3408cdb0a3b0634055415f82d6033c4a740df82be1a2a067c0ab02d6013402480cf030a037c095416d86921eaa06fc04d030a012c0b6815708e2121c23e808d0136037c2e585cd1131037e06f85ef0a3a209c359882a8a3b037c1ef8001001a0e642f7851d0fee226444a889d016210cc302875d0ebe1a4c344872b0e46359422b8443096a0e941c7837b116a229c45184eb1ab621b40df87528a3b09342f7804d009218143af86890db6098c16b812e82db06140268049025603740b6413f8d221b8a06fc2a30532206206ac24d04c5033e0b580ab08fa033c3e885cb08e21f5421985930f6e0a8c2f785aa819f02ac0c78593015611c423e816b0012033c09f868b01aa037c06e80a70bce14740b685af10de0a8c5ac80b10bde16242e586050eba1a4c3958d65096a23ec33f897a8dab17e430a86528b5f237c33f89368a3b02ac0b5868b01ba05b428e4589925a19a446d451d809a012c0ab85ae827f164c34580ab0562033c23e83d7001a121c1c1847107be00041cc83e7009a002406e80a706262dc41b783430682134c09f88231056207442087f301d612d46588cb9074a2dd209fc009015611f405382510562179c189826f06de0cfc1a08343051a0a245b8800d090e11c41ef8001073205ac15183df07d2190431f82170b7a21142cd86650a5a24844418807118e24dc4b385cb0b1202c425a824f0a39033e2c980ab08fa05ac004868b014e24a40b588b102d602ac345880d08e204fc06785cb054617bc4a086b3886616ae30284410ebe08b63b88722827f05ac2e580ab01aa037c128880d054603742f785f9107a0d0c3d5829106de06f416b830f02da222c6c28659172a0cd4306857f0c0a093c3ae86930daa1b94377822d04f20b140fa813f0fe9164e05585930b561eda2c9c0ab08e2121c23e816b0bde0a8c2c985ab0fa21f3c3ea85cb0c0a1d74349872b031e10cc2f786b3071e1f7c2fd87410f6602c46b284a7096a1fbc30a8d850f9619fc3f14741809a012c0ab80b5098205543f783410cd21f2a359c04d0096115c22980b1094e055c3d945ab831e057a2c9c0ab02d6063c6c8815f811a21a40268049103d02ae0b585930156057c4c3867112f5057e0b580ab019f199432e89768157164c0b580ab0f5e19943d240ab91821d040c9816b1182164c3a0815b0f16033c40b80ab127a319a055c741019e205c05588c102b611e43cb803d112a24f43e7415b8316202a067c7411182064c05587410b2623040b580091016028c23c8797007a1e0a055c16b054a1d0446080090b561acc40580ab011a028405180cd06260a9c233836f06821e8a055c8c10e8205ac15285ab0d66202c026804b102e033c06680ab015a1a2c0ad87b2819f23043a0816b054a16ac359880b0b26013402580490ece057c1a0815506de02ac16b83170efe033c3e1881f8226041c5ed47c399ca1f0a3b3c2a50ece1e2e3f786650fc51d9e04787f7015a058c06746b382c2062c0bf80d1019e023405688170f66023c3fb45ab82d60a942f786b30d1e1d9c2d585cb0c0916ae3a0878b0b56202c00480a30fa2) (q (ReplayFast.packedGroup 6 0x105436e46f78e061bda35ac7030d6916c63b185b08df71d8c39246a78df61a9a1e6c76b07991cce39e87328e4f1cf439346bb8e7a1aea39bc7710ead1c4e3b8876e8de31dc437846f98e721be2386c75b0e191bae3b486ea8e231da439b45b18eb216c21e6c71307991bae38883cc84f31bac13c46e78dce09e2359c40500b51a861b886b289a30124268433b86761a82416c5f91b0903fe02680fe81f7013407d4101809a0402081c04d02050e7e1b9839e872f0dcc1cb40678096019a329c5f90ca50b5612982d485a7094c169465b8bf2196a32ac5f90ca903f602680fc88770dd421d4055809201521c1c371070519662fc86588117095c045427184a209c2296c5fb0a590e761b9839c87330dcc1cc44f386ee13ca1c0c37107010e261b88388870f0dc41c3419d84aa0672232c5fd08c920ae1b88d5c904f07a40da4823882a0faa348c4130d211d3639c874c903f140c28785c2903b191c2c74819883608cc2cc402d805600b4148480d8a9e163a405c3a70849201e0f681b483d707ac148414d829a0a420f9c1f305211fe6052812c8ddb09e438186ec8d731dac35c479d8f3a33623fbc7610c011fd62a6854b09d614b23f9c37107da0e0a3f7cc07199e042465546978ed61a5a3efc4df085d0e161b883848f97094c6af47c791ca23f433388f48f870f1c2a147b5984e044465f47af8c3e195a3d5c0a502611ea63d4811702162f6a3d4cbeb0222328a168c25305a11e9628981b68eaf1d5c2d847a3816a0d2c0aa479d821632f23a3c00503691b0639e86c08e5f1d1c3b587188d531d6c35446c38ec61cba167c253059d1ade35b87690d851e5e2ae855b0b851e4e1b883c307091c8e3c987228f1f00441f5478b8ca2133a3c4c7b502f61f323c2c61b059d1e0e1bb85c28e97044402846c58e961b123bfc37107ea144c1c2477b8bfa17e4269477987a60f3c2fe85f909911d9e29385988e93082c028474181460c44052472b81b61c5622680a28ddf35a402846e384ae095400a46dd8a4e0ec41cd46db8e721d22268c3f500a9133626883db09991b661ee83e509951b3e2fc83490d9d195e2fc86568d670f0c1c346a18c1e17c432f85850c911a76128809b055609c2166c04d04a60b32233c467120e1a744a5468f8a520742344c71507990b361a382cc8d0f1a1c3e382e90f751a1e17582f91091181e3b587468b930f9c1ef8789068613222c9c47109a50b1612780eb0589162612782c48a7f0134025853984fe09ec0aa45018ef61de2233c90711e510c624d814101e10d66386875b0d4109be39b87690e2d06161058175880a05ae0288d7100b1057e3b186dc82b71dec377412b8bde181a067c0b10b5d00360af80ab07d20f5c026804902d6033c477800d08f6179423e846712e61e9449b82a50cd202bc4bd86151ac618fc31d880705ae059c0ad831f064222a42bb85cd02ea1384095808d0d2505d6299858882b711f43d28d63100e05b446385e50c2a18fc31d85f907d20f5c3f180eb02b6037c27086570a7e09ec04788a90b260c741ac415b8bca185431d863f0bf211f41f483d70012112429c80a0801b05ac49080ab02be033c477804d009200340ad812b026205840ba818505ae0c7c40387a511520a7405685d901261a4a0adc00d02d602ac0af80cf11de0fa41eb800902b6061409380a50c82094415485e704de06b41acc1af0aed056e0468921009a012409786d9063e122423888a912e624dc14985d90bde1aca006c16b0156057c06788ef07d20f9c1eb800d00121f8c0ad80df0146029c244847104a2179c4b9843b0cd225ec2fc86150c7e18ec2e1831d0a0215da0adc16b0fc62484055815f019e23bc026816102b610c42e488c704a6362430d830705ae0b54454832d0526176406a86db0d121bfc1ac45c982be05ac490815b0a7e03ac0be88068a7f013463744318012036c051415b8122063c3d240cf809a00240ad87e3019e248429f8d89118e10c40c8817f0f4a028c4038091102e03ac45482e318d110c632082af07d20f5c004836f01be0a0c05385e7086114fe0ad87e300120c4c053853e819f056c3f1800908fa172423c800d08fa17940ad83e907ae002431f86410b7e170421880a1019e113a218c2af086209bc0d685768b930c4c0c980a101bd05ae055824902d514fe0c980de89fb134c272443f8516039a218c5e3055e094418981af04dd08de63a8bcb021231aa0b5c23702be02ac1f483df07ae0034000816b0ff2358c47d866511e6150429b847b08de14f446b8399070623ac2ca88db11be239c1c7858106f634820b5c23702be02ac1f483e707be0f5c006800b0012000409a843111e6150429b847b08de14f446b8399070623ac46d88df02d6239c1c788fb09a60dec25a8d1e886308dc0af80ab07d20f5c2f7866511f617e430a84310bca11f431f863b0f1e0b5c152843f09c2162429988e70aee172418e83210c0a22443e5875f011e1a2436d80d4887f119c46f83df0002003423c839911ae11f43c785e50c7618fc1f483d700121e14224843f0a7e15dc18e80a0887f14cc2b8850d0a0223ac42685c3071e13f2218c6150bf20fa41f383d7001a002446d843111be10ec058843f094e16bc14c88910bce18fc31d8539863a15dc12884e98a02170a21fc8db0862237c219800d00120f9c21d85cb0bde) (ReplayFast.packedGroup 6 0xbbc4628d8912bd37661028bee8f47013402587a29baf002c4034dc3809a370a6eac6110b110d361a686589ba70c743204d1798a6050468b4dd18ba618ba6e7c00b037209140db4d89809a0c2c6c44dcd8c0618bc6e5c7130ebd241e20589071015163e205858e853f171c14f464b8c26192a154c2a90bd606bc1394685833e06c434288e686bf0d041b742f185e20d7a342c29b0d0a075a6e4c2ad04e1371e11585a691b7101446d4dc587d20f5c02482a9035a08945c985eb0bce15ca5b8c2fd16e1370e1a28d869b83013402481308ffb12b425887fc8e771a9c39d421f843e0152136c2ab04d936f6019871d1b7a1d341e5858a9083104c420458f8b1e016a4bbc9770e2d2dd61f1801488432dd42104dbf8bc21a72685cc15040e342a2c7c6a50e9a163a28ac2690365141e28a85070b8536f620b871d0e2e1d3438884bb096e04d42288067073e089c28d85909b770ff42134d3187fe0ff4698478b87a61e2a376c24f066e1bb26dcc3170c8136de1ff85a1084d1e3e02684a505921e3a6d7c4051b5d36d61f683849b6714341fb82211af5236e6b7870911b6016a6d8c72f0ad536be3848d6f072201642288d5e9b5b14342ba470786e60ebc383472586e61c1a13bc3b11159034605887248193034413b80c891d700dc47548fb806a23ea6d5c3f507050ad61a781028087010c15a80e69b53191c2c54431822210c26d3c1e9037536960eb8da396ca18126d0c4330881367e019841707311cb6058872c90ab105442a4d9d849215326cdc2b106dd1e3e3c781009b330ea4211443f856210fc1b74d978eba180a6cac00f036d364e20283909b2310042114d8f8bca18ea63ac4c1069e196205bc09d18e902ce05b80b3002935b6200805a886335b421840bd817a005263ac5ed04e51df63078c750c5e1c4c3be405d8802017209fc13f0eed36160ad876c9aeb0fec2124d738bf617e42ca4d71870614626b4c54f07fe1baa6b2c13508a212f26afc1350995357632384ba9ab315440fd470f8772011c23b83988afb099438780cc83b707040ed45758aea0f542be4d1f807a1d4a672c4bf1059336e25080fe838f005437181c705211a16342835e8c33185c30c83ea99730ebc488417782ee018c0ae4ca18746108a649c5cd0c0931e6309858885a30cf4168418b83160c441b74c758c1e19221aec31f0d390a7e33a829f0c0631e41ae4c6b8802109438f805a98d3185432b4c6787de10ba344c14109361a2402c4bd38e1a1d5a5c2cb85003a2e2a5dcc21500a92eae21d8556973310ec46f46df8d9a1b7a4a7c94f0f091e2e1f2857681c704843c240d781c6035c14843cd9af2154410583cd09321e2c08040ed9af21a5c2a8820b079a014407681fa972b17dc2a245578afa15dc30b8556970b0f04684471f8d4e1c7a5bac6eb0e2d1c36386871a96b3000c0234b5589420572344c6a70d11261e2f589869693186c16846d7866a1b5a5a3c4eb0b852c6e1fa890c961b127c1f54afb880a0162231c4630731261e0d88b9291530f14454490d8782243249dc44d1275260e2a881f69173040445c80fc92f700bc1b983b90e0d039601780e492ef35bc4b749738532180a4b7c22b0d6525ae1db81f292cf00cc44ec37311390d2631083490ca9253e1a381009297202c6b586b2928f1d34352493d826e016249dc3af070506760e484f1033903961dd81f281b3039406c8290926f0aac138492d86f623a2494c0830201188e1f581010c460b3a281c383070a140c43b49258356005228bc139093603c20a8c3f30a2d05360a8814c8e5b10cc22a8441045a1cb2490c3f3109124562f0860b172524461f9890d889a0e0a35bc6b702dd242600281b68da3154410581fb0da20142483cd6b00b9208e1b98822920704d402c48fb806e0a4247bc409027a016222dc45b087523ce115805c909b013442648b9868e1c0a28bc517117107ce20a81f291df0fdc11080549047155441148eb8a560e72454c3f31151238e05085ed0145237e2ac85578aae170a46dc393044e146c2cc480b8aa6202a456c3f311591d9e2aa8766916b102445a48d7801e06d2465c39306b21aca463c4a30b8523060da800f014522fe1a287029173155410b8576916b050402c48b187e60ecc456c517070922a62858384914f1a7c34b8050913f142c1e0882a8cb70ec41c245098692188432d44e98a1213a244ec3b70e0d1dc6205877091330f3c44ac3dd0aed2246285844d0711222e1e08384910721a42ac855710ef111c22585c290e7118c061486f8a1a15da424c44d109121b62f2863e90d30fcc285857690c335bc02c405f80be21766b581f690ab149c1cb484d883235d2424c3c30705211623583989083117c1cb483d8aa20f32279c19909e51cde39b8742906b04743c2480b845607da3b5c11d0ed51e2e15e81fa8f0b020c07e4767882a1d9a279c5050a4213ca3b8c22b00b51dbe20b803300cd1dae04180a28ed31a3c148476383da011a3adc62106920b3a3acc3b7073507ce293839a83c7078c0f94147809a051a3abc3fb10151cf620c878a84c717d413143ab821a0eaa383c4130e0d1ce62f98d5888a717d422944558bea1152392c5f51ac9180e2f786028c0b17bc30244578bea115a325c5f10c9519262f8864884bf093412f4261849a0982132c24d04c91c0e12987848dbb)))) (q (q (ReplayFast.packedGroup 6 0x23cc6ed8574910f136c6a345b98b72221a673c20b19cd38265bd810916e50bee1aa82fa9c0f2d540804e0586360292673c20719cd0c1e0dd88d7060d32861fd8ca09c071abc5d94e01849637f613e8dfc9bff07a42868dad0376235c3c583069bfb09ec11a4dfb8bb618fa08ec083023a04020a3c14701f937e610d85750c72155a26fc3c7081e137c6334df7845e16625d5c78b175537d626e8d569997080c6654d1b8a1a1d1c68d4df389ba2ed2673c20319cd37c61018cfa9bdf080c67f4d5d8816126c0a08d5c9bdb04f457d4deb8792151a6f4c3430b3537966b581f89b9f00bc5ae422f845e373a674c25719d1378e09187849bbb17ec2fb854a9ba3094412a81b29b9f08c41484d59822e2e2a494c251125134f615f8d5897470d0c159836e8eb316943ac4b33966634f41d28bac96670e8c1d48ba295db2ccc1d28aec9b4b0a8c6d24dc789f615aa6e2c2130495370e017839c9b8317e41774307860e0402451c213114536ee47d87249b6b153c2d0856a9b63257c08145118a22179c0dd4d898a9a152c27585189aeb00cc1cc4c4384d2310a68dc0dd1989345e19e83010e0534161bb8199002933a612880a48577178c28c426784ce0aea2c6c3ff0b1924a615382908eb3137421444958c1612522c6c54f0b19116e20b875888930d0c32c408588920212079c10b057e03ca042c08508b51cde3768734886b10d439b473f824224a227fc4ff0e720cc439f4cd1863606da662c3c90ec532b66bc8982810f021c00a460396ca180a069c0d30102028a5aec3c916b9329e0918100993b137426c8c328dff0f2437f4c9381a6020406140f7817603da0fbc551040a07da1bec43d06f92e5620b8b9483d707840f54c7987520e8c5cd4c77810e040a629c5290c851b9e37886e69887020c09180a0923b128448e40f7868e03dc0ac4c0b9b62256a1d5c3ab1816044c6514c0b875631ba601c133123a04ba5efc3d307ca15e25cac5fb0bfa00cc1cf4b71999e046463b47ef879e1fba079c49b027203ca4b9c25704a604024b1c3a31ae9257e25288c692b713646dd49578c3621ea49ac013036524760418102920f0cf438148f38bd62e4a473c5fb17292316153835e903b101c40e48a384d206ea2bec2970af91a2620486888a070f0428142c38daa0b0a43fc22b120d21be3388de28e9708443a5418b854e062a0bbc34b02ed216610b886e875b070c1d6430386820c0a418c4050725192e19c864a900b0a6464947f7867231e222dc49d08b5156e1898ddc816f0aac05b435d8bce0d72279c55b09e51fbe1ee857883f7154c0fd470f8a8e1534387852c8fb70cfc6cd47a184361e8228ec51d0b291e860f8824a8f070ecc1c2477f87f60e9c1c94701880235bc47946ff81b2011a377c09900291abe22f83b710a91a16019896a860b0ff418245cd86ea1e0a2cec411085d145e08385168b2f0f043bf456f9b621d5a29fc0330e0d0e061ff85a108490d6e1df85131b690c2e1f983af0613142c1c0430589b2108a181c1791b350bc618588be85df16741ee859685bb0fdc02a42d3810603ea166c46109950b0e32c86cf06860ca2160c6110c5d057e2eb82e102bd0a7e026804905271ea43f740d1895e034212ec5ed013a24da112c09b1b8105b60e185830e7105a6151860282bf069c130412b854604aa006c7f70ee5002e00580ab0492002c006895f11ce19e44ab400b860a2164026804902be084c0058cad181605a40b08109025e1f6a0b4c30510b20974182885902be084c005804d195a05a446282c10096314c1148245048e373c342883082d30134182885902be084c0058cad0096314c1f38dc31b0e0b3443f8805045604dc68b8d1b19a2138439e400b860a21640af8213009a002c0d6883102d223146c48b711b0e0b4c166895f11ce09ec19685b5100a0bcc14d82710fb6023404d87a1015a059c1784169860a21640af8217009a012415f8bdf198a154412388e705be0b74377856e82bf0c1442c804902be0b5c112816911ce0bbc451891512b605b412ec23b10fd05b616b830510b2371441882a30abe0fa41eb804d0096255c2b98d89025623143b282bf0c7a371c6214169860a091c42c415f860a21640af824711cd057e0af832f066605b20afc30510b201240af88a302d21f6c18d8c0b004233a20b4c25d02be228c182885912c61c0437f86af0e26345418e830312be231416180eb100a359c48e85ed02d20a7c4ad82ad090611a413987a1126a023414e8d0482d305840b4853f1bc90976026804904b9057e026804902be0976653802117bd057e149835b0dfe1c4c380876102be0c1442c8049193a302c601825d0fb60c2419088c512be0b0c6e8425d820a097406a8973012a023c4ad891d09061e8212ec259009200242e685d904ba256c48e8bd11a33120c0504d05815e032a64ec29306b61c0428f830510b2091411d883110fe06fc00b802103a9002e00588a3036e0bbc12188e6860b07fc1f483d70aee07fc0268049001637a468281b9036a37ac61b8cc5040e34641348c9d021a1f6c11f830510fe07d44624deb8092082c6164de98406081461b4d05809234141058c0285df0b641774de7807a07726f2c0b70f41378e2e386029bc306fc0eb4ddf8ba603524b1c24506b60a6c418416d918a05b44b14ddd854e376e2f38b9285df) (q (ReplayFast.packedGroup 6 0x140a31ac3d5179d0a3e2de85bf08ca0a3c29646318c6216a431a47d7868205fc0ae43dd87b60f7431247d58faa254c49884b510011f563fe8941095e20423d9c7d50f6612bc3eb4a25944a29e451384b5151128965408a25095a28ba540c4af09622a025facd1319ce08145fa430591ee35bc38b83a10609329e182871f11ed327647b871f12b5314e0898c848a2f04e428b41e183c2314a4a7c083129d09962ec8264992700ac6494bd3842e36b2437c2a310dd05de05a81768c4701343114bd1880e36f23efc40f0fbd1dae06d844d0ed5232e1158d6c8d6f166c2ca82270a36232a28bc51709b2041c06386b68b1b16842c64845876600bc0f68513008e1e0e3c18387079e21125e7c55d0a052ede2ca851d0f5d16761df859c86b30d646c94b6f99a206d2447c5e3111e14621dec3bd089a1fca5a2c4a516892db6036856e96d710642cc4b579806336a0fecd6b03f92d562708dae969b04dc57d4265852e024c1324a19943228543338a06968332b434f4b3d9212011a591c16b16452c865e9877e96270d0c19e862484ab07a412a492192422c9c587c023161705ac03a8afe960f085c0f4850d03752bde1db85270a9514ce1f9853295e30f044564921967a222e1f9850b111514ce285865a8a5711a42a642579ab6152a0fbcd6b03ed05ae2998b13124205ac58341ff889a36aa0b5cb0b002e05ac57881ff169a095c1058b2084af083c706416b84ae2c2c0848137080205aa12bcb0b15ee2c3c2008257020a014434a8d6f0a552bde58581ff1682082c57b8b4d1c192d060278b568a5714ac02c4b0b95fe2d045b58b55161e2bc4090801916152dae0388afe96832bfc5a0801900e22bc25a0cb3d00e22c2c5788137080201646b7871716d61d645a04b6b87522c6c5934b3b8e2e36da490cb3b0a662bfc00f892096ab2c3c12bc283050e094c12b80fb16aa25ca490cb5716962bc4593892116152d5e20e8b6e967714cc0388b3b003a2bc259dcb3b164d21a62aa8868967701c4578807107ee2d5a295c8f7026a094c12b8b0f0a562cea5abc285050e01241b886e30072006449d8b0a8f4b0edc01c425584aa09443d24b4d83ce3742575c3a915d52d2e0118afe8ad308cc20d85550b3114ce299806915fd14ce035801715e114ae25081028a1f088c16e445b843607a42868dad063e06ea05fc56f08b602fc60d850f0735148e0848cb68a1f38f4289845d804233e21cdc0231a3903de13e828906dd02fe019889d08b62d2c5ab8b4d193a00cc20b83b10736146c6ba837300961b8c5ca85a107fe153c6db87190e3a181c3a6858d0b16089c322876f017e14ac29185a10a9e24ec2268e3d08ba0f4c1ea84f50a1e14cc2b48db50b86189c0ff8625049603dc1a3892902b203d40534b4d8066227403580171c622d325abcb5700d62d445ab8b67803a30425abc01700d62d4e0118b90969b16841ff806b16992d2e7168e1a968b020c1648ca688b7116c2b78c1b003e324222dc45b00661c1c5a58b4508b600cc20b85a107fe01ac1d7839b0a362d4c5b584d912b636f43238b6c96a701ac00f8b50969b38844ad8bb6969700cc22d870716962d1422d8033082e16841ff83af0736146c00b8bcf09b2256c6de864717a12d2e019845b0e0e116c5a2801f0066105c2d083ff0a9e0ec41cd851b193a36dc38e874d1ab12d1664a801f1841259e2f585c288b72e0c2b7806b1c3e116c5a5801f16cd116e035845b00462d1222dc06b08b6007c5a6445b803e38e403580330b420ffc2a784250e3a1d3422d89670a362d4c6d48b569c7301ac2d083ff0742259c5a984d912b601ac4b38b530066105c1cd851b1b7a191c5ab4e1f970615bc70f8e23190e007c6064e238046306a70fce231c3e005c5e54e1f8b420ffc2a7801f1c72109438e874d07fe00cc22d89670a36387c2c54e398066105c1ff83a10736146c4b38c1309b2256c70f8dbc9c470ea42d083ff084a1c743a680230a9e00cc22d89670a363566613858b1813191c6164bbb80462e3a5c1cc210db7008c691456f80d201ac2018b7b0806005c5f5440380d215bc7118c091c3601ac71786db1c7a142c2898b830406100c0358bbb1ab11b6e035820b1ab21a6c36d8db509ea38f2718c7190d2e082c6acc051004235647188b7e981315bc0358b91004615bc717437d89ea0df22b7c069002e38e471188911c4638b471c8c091c6238f427a8c290ade2ff271fc5131c79302671e84f50a262ff42b78e3f181115be2a985a1040a15ba71fc553040230a42d0856e9c7b113471dc3c1070d38e600e8e37802e304271ac109195d38ce10981e904d238ca448c3f3112138ce053800f0a2938c60f48513114538b600b8c209c4701a47168e231c5f01ac5a84e239c4638b600b806b1c57007c5b44e298a260f042a64e278a363892441c883061138961e085469c4700645e64bbb8d2e1c647108bba9bf30fcc2858309088e37e2184c3f307820c22214c4dd0b4610a2710c4dd0b46109a70fcc190c8e304a0fdc20103f538760418ca683f70afc0fd42fb8c560bea70dc06b1749386615181d69c2f13742134bf7840a082c5fb4847908e069442d4e15840e080c671472f8e5e36d269ec2091a79384e2d185a1186d12ee1e584ba9c23168c6164cc38212330a248c5fd0921383e642811118dd38361018b209c17) (ReplayFast.packedGroup 6 0x9b612482250082122c14f83df060a043c16782ab04da23cc5c9855b01b616cc2e281cb048e1eec29880690f49072e19f81cb1251022e1558099011516de0bc88ce8a630c0c23a80db1b360d0c3f989a70f6a16dc29889e305d226fa2dbca1b138e27640d189ae8a6313344ce86030b6d0e263338a1e83531a1c12e82ab035223cc1c4855b122a0f7c1ca810f044a0c0c243847501b6366c1a18a0d133a133461980231a6510363398a16876b19c420641a986060ed434380dd044a11d4243872d0bfe067c1ef8395060a043c167825d03d21f845c282410f6e1bbc0d481970fce29344ce84cd040e2f7415f89e518650ed60f483b5048e1d1a1dac68701b61f6c15589870d0e037406d822508ea121c396819f07be0e54087825d0fce1f8c144834106861fcc4ce84cd076a01bc29882ef0fd714341038bed185e02fc61843b580720ed403f47e3821e0f7c167868701ba036c1128475090e02641ca87e300c2233a3f1c513078e01fc0188a4d125226742668b0500462caa3f0c7b90fa61f8c2e58a111b4a07043f047e7935226ec4d289b48fc71f043dc89a50fa51cb634383df021e0894167825d0556036c24589f90e5a17545078987138a366c4f4833f0fa307d44eb472d87be043c112848b090e282423a8a010f7e293450e84ad04ba27e404687d106821cb44d147d181b6366a3dfc0db0f770a246cd468785561a1c0c680e68f6f1f443f387b7134a1efa343c3c904490f7e1828183013604b21cac24700a90c16167830501360c0c1694305844a0aac1ca82ab04e217842da8817021e0894167819106ca05e40c18cdb0cae11d44ce8a0d1aa505360cb81b4821f043c146818d1b35043e1558249029a17ac138809911e6091c0878105044a0b3c02283b7060a0a244fe805500d20f4401c8924860b089412482ab029a23cc2f582710a2601140c68475090e0b3c1238099020a2f3c0878929194a015403483cf07a6233c4e084cb07be343c6888ccf060a31421efc3df02162e645bd43df995e00745b9414d844a05342458544829b239c123810f020a089416782ab1422063402280e7078e0edc0a6805500d20f3c1e883d50c46293401c859b0dde13c4296414d813204141558251052601fc1698101029a0f8431143db8606019a1cac3c901cd0a7e2438224821f0134024829301b60134024810d821e3214655810d180d08961ca818d053e09041238249031a0e5411283d700920f7c02582cf04ba0aac3e887b70f7e0f6c6ed89fb033e01fc21789a509121f9a1edc7e30f760fa41eb86870af20f6c3f549fb81ba205a4f8ccbd1a1e044461049af837e36924d2c1bf1c320a8c2e58da28d3b2fc42b78be68c0317dc2d7c5fb0a910e561ca85eb0bc236721cac2ab04e2036c155827101ba0e52282c50d0a990e5665b8d9b067e0d0c144828d06060aac13880991726067c34e82cf04ba14144fe8b1d0a9a38a44d781b10a1a19041ca847119ce27c468a8601143626cc50f89a513f6280c15180b1096a16ba300ca1905d227a44e58601135928664d489b5138a18060df860093e327c450c8d3f05d2270c32f89c89a7f008c6034ce78c8234bc50c8cd19a1218ac6954a19942e286c3328a1e872b2e4c2a6850d0c820e5403f876f141a2ccc6974a0d9432103433b865f1419103650d867d14150e561ca840d08221fd21cac42f07a20f4c1ea859b07292c76167869d1b360aac138828d05120d0c19f8cb70a0a27f41818477091226742668b1c9773008c6944b65975e34fc1d28d28963b2ebc00b8c268a0b0aac13880990d3a2e4c12e8251177223bc10a83cf07a20f4c1ea86410b360e5423b8ba103322c721cacb9304a215342a587f50dd614141ca8ba093e3279c4f4866513d926be4f789af139a27c44fa81bf0cca2d9265bc2ab03d22e4a5b2c9f1135e04ac5b28e18995b188c2a54ca580fe0a4c018810107c21baa5e7c07700de27f44e08292973300746694a058af22f7c5cc48cf868228123f9c4cd133a3442343c68710ca233c17387ea89fb1fcc1c183cf07a613f25d0c43b0c4a170a526c5f9068624a2301c6731aa50756151860303a9284619f85fb039a24a2502c9c102a927f61a0836505a60a4a08cc2091809043e08c8bcd021e2f6a08cc1191c1d1ed63da89ad13660ba44d447b5899a1ed451282f905ce29322dbc4cd133a27144f482e91a21022e13885b7011527964f189e90cce27b24e0ce0701f5269e3d48a1113ca0ba44e046238392188a4cfc2ab04a20dcc47d86ee8c47073c37742cf867a0b3c6cd46019c32171c5b2860087b7159468942cf82f2060c167833d07b61e146c343db87b60f84311499d933a267c4fe84b51419267e25884af140926764cf899d095a269a59dc0310ddd0b4630d82d0859f0aac19e82710b6a0b3a27fc58309fd1bae49288f28dcb01243fe462387a6188a35bc3ef0dc901666b786eb00b212646af44958a3a31a2202c4050d6d035e06b8494961b08ac2c74a8195f6364c25784228f5f187432940bb8d9e0d3c0ab815d0f5e02ec0804a798632190251ecce3057e3292518c5b50b7a1462517ca3b1462161451e4a27871e2e82287c1290a1d188e6c382cf01061294311495395f61c7c65049419ad22cea3fec63507ea10643fe472f8e5e36da498c3e511b52046102880a90030f4c3fec371161a))) (q (ReplayFast.packedGroup 6 0xfc04e809904d211dc29280db0622122c17e81cb068216dc22989290096367c01880650dde066c1f48061010a170c24f84c90c9a01a414f856f1856330c670429f99ae148c60d426d853e30420e5c1cb00c60104187800b007e027404c826908ee037406d831109160bf4169840f079e09b463382dd090109b60208311061e002c245803f04d2027406d847700c60bf416980990396103c1e783d309960f54136852f0b320fc410782c314490fc6005848b008200fc04e809904d2036c23b806303960bf418882d3081e0f3c18780dd07a6132c13684d114620fc42768bb1003a34aa276c269061e0c44102860284db09b467e84d1005234a2207c311062617ac2fb830f04a2015450283830a5e146451884ed041e0fc413684cd06862dac32a43f1894e20b4512420f8a6217145fe41cb80c609440208313061e002c2f585f7007e027404c826908ee149406d848b05560cfc0e38049009a0f5c2e487a304da28141c187d51462195a031c25100820c4c187800b0bd617dc01f809d013209a423b852501ba036c188848b05fa0aac1f88063041e28440e581c7073a0f5c2e487cf0f660e0c5b2420f86220c4c13485eb0bee0c3c12885af0b2618bc502842f0822103c107462f879e0f4c1ea83ef099614bc2cc820f8586267467e8c270c5e083c6a745af862209a418784810a1e015429783cf07a60f542658599058626746a78d470b423542240c48100fd071e19f81cb038d14961b8837707a2281428c44818bd617dc187831306c20904124852f125200c403381d1079e1fbc0cd8d7088ab278c0fa89d280c7010401f826901ba114c0318cfb00362e92031c04105fa0c4401f80990b6e018c187800b04d20c4c04e80db01ba122c23b8d9f0bee114c22a82510bd60fc4292848105ba2444502856f07aa14bc40c8c2b0b5b008c69645258a4a107c1d389bf040a2dfa292c9f30aca26e2240cbb1074e277c4dc81f5139911565cd801700d2306a229c04105fa0c4401f809900de16da1f8c477011a17dc4f789f7140e285c4f389ff0ba2093c30885f5086636843908d8d0eaa034427389a107d2018429784a714260e3c229403f8016010415586fd05520634073803f0bee0d8412089290a5e190a162c525182102de1d58bdb179a041c5f54043969e30841d48c108017002c241800b013a02dc020830f05560dac1b080e703be079c24085af1251005605884af02861afc35e86c30de211542d6826a801701040218269058a1f443dd804301ba1f44020804304d200540058069021f00a45fe400b831a1edc020804304d2026400a82c5061e0c4417e85b705a6002c5fe8beb178a2f6c09b85c51451002e3db8041008609a408782c5061e0c4402a83d107e2002c53387d70c05002e3db800b0fb62ce43df47db8fa21edc00583a915ea1efa3ebc20514cd1f463db800b021e0e1c0208015061e0c446088b2900aa0f443df47b7821e010c1c3804104d20054162830f06220534024805507a21edc59487bf8086043c0208361049224a431185468f6f1edc3ddc02919fd1ede27d80dd0f6b00745bf414d9852304427d8bfc80870aac0c680e7029a010a3d2cab103ea2a9a021c18d0086043c2a642c19b960b023bac25d1ace183c532472d8ba21844151865d1b991496644811319a50c1664c811319bd0056087801500820aac128836106090f9e1058cca839f18441358d8504b90056087814d08ee12242f085f7058a0104187831105fa0c4c1558251031a039c04c8269070e0d8412489290a8e14a429281c9039e0fa41f3801517420b0c2e486230a6221443de885b10a60dec14f414d8bc217dc020830f055609441b081e3029a24a2317c9bf138e27243308d52821f122c08745c5840a30a2087c04106d6121c162830f05560114124824101ce09a431785c51992340c1e3810f0d0f137467d45c585ae0c4c17e830f090e11d404685c50d0e13ec39683c11a5d1cb627d83c1076e0f1c2a28b911a3a348c28d86eb8b4a2c82343c01b176118be020830f06d60aac07383610492239c4948269058a0c4430182051aae02ac2a2804104d20b1418783110a6230a402a83d10c45180e5bf8cff04162ff4268801d19dd17165468a7114ba2a2c5418a7b0c22172c6d086730c5e1c9c3ba45b394aa2844547459387e20152298c531041e37ba298c20b19fd0fa670e8b45118d0f9e1f48b74802b0f9c1f08014860b0c142a644f186c224a2215c7d113d10f7e6ec8be087b701ac3eb414d829a037413943059ac2150a0efc1df02990b3e2c984e4858b010418783130ae90a7e71a8cd284db33746138109197d09ae19b82c484bb0bac160412b8ec204aa112c5cb0ba2286a0d4caa303ea2aba0bcc6730cc228720accd0f170e0e9c683410f94a6290c53789a5150d022e27883b70a59010608781a907a20f5c1558305011601043758225091611d41ea83d3059e0974128818d0492011421580e700fe1bbc1fb85450bf60724278819d149a09ac3208ba0821f06a402083cf07b606a41e883d705560c1404580410dd60894245823d14221512030c17906820562020c22500c201040c682ab01ce0edc3df803880c3097408783df044a122c124826d033e091c120853103521d1c215818d07aa11d414f83d3079e01a40188061149a132c4ce87f30b361faa298c7e71389) (q (ReplayFast.packedGroup 6 0x66c65640e984a219343cb85cd0c461662070c04106c224a402282ab031a039c1878311058620b42ae8d7f0b7e267c23240df84d2026404e85eb04a2149431180df07ca187c2cc865481bf10ec26582c30f2e1662044c08915c6199456d40898cba19c456e4061848209241b0818d00c2134416e805500d200fc5188d89079e0f4c1ea85b709d611d42cc84cb0caa022456f8ad90cbe2b82044c089199200a4669408989ba221a030cbeb184213740d48a86808b0384038804505560904074804102d209a414f800d0062002c187831105fa0c4c1b0806b00f603e4030808901f201ec020800d00620c3c18980df185a03ee61084dd0b4a2a1206fcbe917e616945428a930ce62a52044c0fb01f201ec035804106c20114155824101d205a4134829f001a00c4005830f06220bf41898061835617ac12880b701be2c0c61489c101122f7c03088df0c4903ee07c807b00820bf4120800d18422fac61684dd0b4a2ab40fa8aa081f301ec035804106c20bf40b482ab04820114074826900160a7c0068031062203e406fc1ab0bf202dc06f89c1011200440e5806102ba130c263861d098a0fac246837f0a1a0fe207cc06b00820d8417e81690556090402280e904d2002c0d5829f001a0c4418980fb02aa16dc0ae80f90112377403081d10c4a11ac1ea838300460b1207dc1ab01f602dc0e5c08901fe12946ee80618bd609445a3806081d301040b4829f001a00c407441c786ea0dc422740e98482067c01d8311062603a4095c12b14120ed4503412b838e286c33b8a1481d30c3c18882fd0626075407481cf039627642e3812a839703a40e581ce83ab28644e341cb839607d42e389ea83a30f7426441c78cfa1032095c311062627644d5812b038d072e0fa89eb039626b20e7c455137d072e0df81c78ce607520b4c00b0556037437e40e988562712030c251125200b40e8404b80962c52006c2490019012e59f8403166900361558191001a012c0738071016e018425083db038d0186155804106220644025800b0dfa039c038800d016e0c4c17e847d0a1a121c07485eb04a203fc0808061011205a4105830482d305a42fd84eb0b8618941ea8383058a009c5e641c7890e002c2f5804106220bf412880ff094612940b485fb168d012e2438ddd00820bf4188809904a20c4c187800b0bd611f4134836108e2072c2db804b125214940e341cb832211f40e78371070613f41eb81ca839f0104134809908fa00c400585eb061e0c4c1288d89039e377450241cf80820c3c1898bdf0fde06441eb83d107de0b3c0e5ca4d038f188c0b4419b86e20f442bc851881f703ec05b41698062152a006c24100820c4400689ab02d2121c4e64169832211f40208311139e00c44eb831313b2171c0cd875f0e2608b43b286cd0eba363415185ef05fa272c308824f001617ac16b82ab02561d4c0eb803b033e039c238808d13a210cc3aa844309ce0de41d2851904c6157c4cd862d00c219744ed412b862206f40e089d50bf613c2006c0e908fa00c4020830f06220bf418982d706c204ac00681f513d5003600681f513d1003600681f513590036006886e8257285450b89b1044a066c006c5c70eca1d7c31e871303ea279c3388565001a18b42d3860d0afe1952074c03100820c3c18882fd06260aac07489c5138e26dc4d485ef054609044da89c303961d74280824f06760cd40df89c90d9611c403089bd01622662074c041061e0c4c0748a9501d200c4020830f152603a4020830f05fa297c09580e900820c3c52286110ba2010416b816904d61bcc3b0819b854618120b4c041061e0b5c0b4872d152d05a6020830f05560184515412b88fa00c4020830f05fa29045398a59054618440b48a770cba04aa0b4c47d00820bf41878a59049e00c453985ef05ae0aac526847100c206f45368a23066e09ac05886e6825711f402082fd061e29640188a730b8e0974095877281d311f40188041061e0bf40748169148229cc52c886f0b8e19c46e5825c82d30aac02082d705fa0c3c0c880e9001617440b48a4d08e206f4030819b0ce2071c43782a30eca1d7c366822d0e26075c12e819f14b61bf40468da0838f28fc0e78a20833705a452681bd0ba200c40058041061e0bf416b82ab148e298453e824f0c2217d42198a2d04d61bcc37b851f0df616c43bb84e70c66157c0cd86fd01ce067c01d81d8833717ac0468269088a0de428c40618686064426083db0cae01845a280e682d317440188041061e0bf416b816914c22a6c32f83390efa16142c085b282d319c40b487730eda1d840ad850110de292c51f860f033609ac51040e988fa00c4020830f05fa0c4c5248a9914ea298c15185cb038e2a7433280e91b2d071e0208313032211f41878a7500622a642e582a310ce219415585f9149a11c40de8a7f0ea6181401d875d01ce121c19880990c4629a40e38a91075a295a14fc00b01ba0aa2074c15b0a0203a2112c5cb0b8e2b4a0e5c9c510de271a006c9b713ce27ac4f689e113d215943078225001a18b2074c04106260b5c19c861304d61fdc325864901d2129c0308a2f147628442c08a3883371fdc32580e9094e01820b4c5d10ee901964e289bb138e26dc4d485cb058205a2018c4890061018e2d28c9c807f143c26885188063018c128804106260c3c00585eb0bee) (ReplayFast.packedGroup 6 0x21ac3de884f0cca300c1af82b310c50cde34f8d791a790c0e15f80ee85cb008c697425f84be0b920e2c1c50a590bde2f381b685cb0b9461642e7925a2372172c3711a5e01c4169c01d17690b0643381f511190aa6135884b05ea2342135c2e105ca219a12fc02304bd09861f183d104360aa212fc3711a5d076626c816d9b6e0596380871680bb08ac02e415f83b230aa0adc5550822166a0a2c46711ca0faa08ac14518ed021e00f8c88809b021c0268117022a2f3209fc13f02b62a243328a8682b719ac33e8a9a827f2a4c54b8667150904be05282c11229046e29c835e81a3024c1d640cd8c2a0c64436408796e22faa026c04d18a6301a026cb7117c500ae026802b010d032e0378b6c8173130427240158866033439184428017091c00a800b13220acc53580cb017214f429b8acd158e2b2411e8a9f02da03443a18acf0da60c4c1808aa915560a5c0af40d18b9e158c0e184ff034e034205cc00b1322293c15082b3002a02e40658a6b04822a7c08d8acf01aa03460688aa881ab174c0d080d504c1046e1508319062627d4554808f0342097c06ac6df1bc103460fa82fd1555032e1ed836e8173091c53580cb05ae00540058991056618241af836f14660cf40b18aab13ea0ba41708acf1552205c05c80d081970b5c00a800b13220acc1af836f14660cfc0568a9f01aa2aa40708915011a067c0f48a4f054206fc06586b103ad035615982d7002a0dbc19e8aab05c20d1a068c2d7025e190431f83f7043a185c42c8a6b0ab60b8455440b9824235f46014015830e005405c82d701a2241c55540d193ea0b9c1a340b9802a002c4c8817b1466061c4fa816101720344554881712ae2aac169833881a3002c4c88161030e27d40bd8a33015a0a5c04780cb0d5a1b4c1ee825e817302b4189830115522aac14b808f01961aac356815b0da609aa00ac00b132205ec51980ad03262b140c389f502c22b3c05c8aa901a2035417e8aab066e03ac08d801501222b042348abe81ab061c4fa8acf01a2064c5628d150cee2b32068c2f9068d02e614b808f0ba60bdc34940b186222d7a005c18d09122b140588aa90136002c4fa80b5017228cc2668ac1095e059466e40b1816209245278295027e0acc241836f08ee2afc16b8ac10bb2035446986e081630924527829509122b1419f8341067a2a7c5198aab037e120c23b80b1157e2b0406885f50e6d04fe241808d09122b1455f809513ea04fc18c84770606366c21f8ac114660cfc19e81f10bea02c40688a9f1556293c39a81bf052a1bb209fcacf027e0a541248a4e827f04fc1eec249048e293c0d08a6a827f2b342448ac50cee2afc2ec83dd027e15941a3413f8c6204fc13043dd85ea0d1e1238a6a816302b4058899108ee2b02055c0f5068e02aa135c0d50b5209aa1edc33f067a2a7c53581f51555046e08d8dd4877f17d413c873308b10ed6637801f17b5078e2278c9303c62d7208dc6f50d76046a1d6c2971bbd0e0e04a80910f1908de3dc87c5034a1f72083c237003e2f940838bd686771b4c3af8804867303ac65543358b2a07342cd43318aaa1652186cad915b619d455a4305996a0e9465d42cf8bfa17ec1cb42c387de15da13fc27f04f60572160ce0501450aae094821e855309bc2bc429f8912011a137c6370c72173212ec5e704e10896090822484ab080c43f4143866e16240a186c10de908b6323881d0b220f2c28d84b708a2370a112c21d05b9083e25080fc83b308ac102894a83571064382893103550756105822b007e260a0e8c31506dd073e1f383de8397144c71d41ab87461c143748daf0e36135465041a98e2e35bc465419b867a0c041b7416986de0d7c19e80fe82ab06d448a412b8866024c221410f863e21ea07dc3111189039e0c48053026503862f08dc8818317841568272817b030405e40b38166002a04dc09b0622178449b40cd815e033206fc0af0866024c22b8751019902ae1868b48813b1ebc36a857881330104593806580ca01dc5a54065961e2cda020c041009701ec022c079009501060208255008901861df83ed0fbd012e0b58b36808b005c0108ae480832c2c57f8077166d00fe6b58d6c80630ff426b842704de12e2006c3b110aa0f542ae8383070a10dc40f400b801a2d0c006800b049201041b08045055606340738269013a00c4187831105fa0c4c16b8d0304060194025804d01bd00360058241049201041b08045055606340738099001a00c418882fd062602ac01f80df0256012e00b8e08807f17ec2fc82ef141a2c540848b11138201bc5ca804a8017010402282ab031a039c134800b0bd60c3c18880610b7600fc58140df92520114155818d01ce026400585eb00820c4417e82511c3a0fa44e083e109de2cea030c041008a0aac0c680e704d20c3c18880df00c230b468184d1005234ba06fc3bd00ee02260878c1080c30104005804505560634073809904d2090400680310bd60c3c18882fd0626018404486730cfa1e9454a4089808200340c680450556039c04c82690016038418982fd06220c3c2f5803100c20924055808901be16dc03480f996a203a600d8bfc81c30c3c1888313079e1fbc02a820f185203ec5f540df80820d84494824104920114155818d01ce09a40068031001617ac18783110626037c23a80e1010a03a432a85bd0c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x24a403f81b500ce030405a80a308f60fa442b8945105e0ce40d1844482af05a4153825107c60f841e88013000e0f6400881ef0bee17842e683c7098a0f7c217806f048209241b082fd0622122423781010c4a055c26380c30ed107be0b4811104be0ddc1b88347048e092421684810a9a0c542f583110a3209a416241698222097c0b4848d03de0aa41238481062b0dc403b811885530dc418a848100ee12e4101cbf7040507be246816904be0dc40f785a505520c54240820519da12e60f489348553097c0f785a5091a343c31588b3130219944c482470eb60aa20f7c24704be0444246848103de12e219fc3e307b20cfc6f441ef86e2004c0f783670366344c1008cf2897304441b8825f0986123424083d907c605a412081590b3607d41a1836f05fe233433888d0891b05a4088837706e2004c25c8609091a01dc123824903661464229448d899a05a425c83e306e2004c1ec8077048e09041248599036614bc5fb848d10cd13360b484b90bee044412f83d106e2131c26686090b9a2cb42cf8b2e899b0f8c1f083df05fe1892263c449098b0f1c3ef44b9856617dc088825f07c60f841b88b2307d212e427286090b9a0f7c17f86250c9a130e26185a50b3e349a261cd250b4634d225cc25f12a2197c4aa834306de074417f8857118607d4120887c894b0f441ec8489091610ba251c1a719e512362b0885a82d312340b4825f068e1154162448d872a097c24680110946029c2418459068d128e1ca825f06e20b1408387ed0cee12243ec448d872a097c1b8801101420b140b481070fda1f143c086770fb211ec221c7d3012632220b4c2b30bee0f8c1f083d107b225cc0b4878f08850b161ca825f06e20b141d6439587a20e52240c86708fb218c338885e88eb215c417887d114203544a8416381d6058c651447186e2004418c87bd01420b12233c4c10d9d11661b8808708ab0044050847d014d080e60a820319e50466685820b0231114e49a8371182a33cc21d82031029021e0438c10888b0dc41b98ceb19da0e9c5be44438c12173221fc8ab115e199445b443b908e06840d188a4886f23e412f83dd11e214bc33b88ed085723941c7846f11c1104646c853b07b9103e1ee853b12150f9e1f38912881b10344c4866f12a1103633d866312a9101623c8922880721f40fa88c287e3064c1a342af906e0abc478428d8022029c1b8891f114a1f74043809517950a062fc86150b9905fe29e81b282b3221444486711119044612f83e307a20dc442c811102b22c9c130415987c60f4410d857906e217dc2fc8b19048605640adc15b12fa25d433488f082b3086c1e88371063201541018af88223097c1f183e106e20f64088815905020a342fb85f9164a35cc59885a312fa25d432386670cd22cac4a488f10ef605fc1b7415986e2044404c83e307a2216412f840302b233b46878c0f043a01c42bb8579171e01d41f4820107e2215c29d853d0912214440a803d0f0d05661b8840304be04440ac821d18210b6e30a815a82b302641f183d110b20dd42bb857909d2186c30a8159080a217c46482db05c223c42ad88aa880b0f8c1e8857906ea15dc274861507b2168c202859b066214bc120815a880b0f8c1e885790aee21641b88373182e33d4690807104022e5c1f883a70a7621420acc3e306e20f641b98c051a0e01c40ac8b8500d2242c62785a3080a3432201c3e307a2216401083f986e233ba1f8c3e307a20dd42bb82430c2a13a21f4cd2309ba334a1efc3e307c20acc589836e87bb0f744bc89750cea23c21a3c347129a25443388948875b1fb43f286710fd10d1e1a389790cfa26021a3c6770ce625d219cc905122619dc48542f18c2a056c4be866912e9044603b82f101320442178c07700f60dc457c801715d1090e435885f0cca218a088c371022230420adc3e90cda19fc4c2411180f60f8c1e8885904be0ddc1b9833902221d6c121857105e2186c381815b0b9a0a242ed852d0f85090e0a28347028a090c32f824711f9090e0a2824711f105160a2866d0cf226220a2c97d0cc625e2088c11107c60f4442c807b0672097c1218145068f091c478424380fa0d1a0a2c37106aa3422088c3e307a2216403d833904be0f841d68161028a04441ef82430d0619b433f87e9129a26146b18c02848715c41f183d110b2097c1f889190bce090c6b1824711ea19f4472424387c20dc4008810318061f243e68a3d048608da1f8c25f06ee0dcc1f482390486056c2a280f70a590fa647e866511e90f7e2b883e307a2216412f89150bb624641ef83710476091c122815b11d223f44388893104216140d28cf487bf0dc43368355116e259467181a5048a210a0a2c07b04be0f8c1e8837107b215cc0a28c670476091c12283dd0a5e12242cc83df06aa19e45c38913107e0f9e01e87ac87bf0dc446c882111da21c43c88583007a2e5a1eec3dd11f219c447a43dd8cfe19e44c0414587c60f442b9825f0a7610b412381450d060f6e33f894c828b0f8c1f083d107b2051433b88f8875b01ec1b8807d002e2de2088c3711a120f841b88011020a044445c8cae868f0dc4669433984be0f8c1e8837106ea15dc2bc84e90c36185470a885f10d60ce4335866510ae218c29d853d0912214427188150f0e00f45bc433986e234240b0825f022e0d54103825f07c2) (q (ReplayFast.packedGroup 6 0x21c10c805485b324bc04a88b68363097c00a80b511ea06c4082811107a20dc41ba864105e217942278455063a09a402a82d885e304443208015020a0f441b882f1063a015443180871c66080a178c927020a004445780a7012a0b8e1b88c88836306c44a642db812a3222095c12b0d0619b44aa417f802605fc0dc42d98406218a0ebc1b107b625220d8c6830d0225d20d2c1a512aa19a44a641a58d0219bc4c2412b92fa19bc4a441198cce23f200ac119016a044412f8013002a04ac47c8641063e0c840d281b30372178c29e863b05b623c20d2c0b5025623e408886410642213c18f889306e2223c22188e882570dc412f8111025633bc0d88cd1016a0b6404688e905c620840d281a303ad0b8e29b854111e223b446c86770855075e427831b112504ae12f8627016a0f7412f811103620dc46688627016a23c433b88e508de2384095831b109e1594695412b816a097c009812b082223642a081b68257004c21b838f036e14dc47640158232044412f8371002a3344095831b05b2084c0eb42d984be189c04f41d786e2097c0888cef036219ec33c808d12922564455846f1272069441b84850a6e242c1c7896883630dc41b98d1c8257097c33c8111025606c4046885f12b2159c19f41b184be19d4088837110c634ac1028cee82570dc412f811119a219ec33c8627016a004c0f48b6f081e0f741b8800706e614bc41b894912d2122423787a7198a24e401e838c802b046405a811104be004c00a812b0c820c7c19081b10372178c178863a83630444320832104be0dc40eb82030361075e08886410642097c09481b106e20fe41028025191506c6431867f10bd04ae00a812a835b0f7412f412f86ee0dc40d081a3116625842f585188257097c04fc0b507b9005608c82e303ae005404f831b1229027e00a825f06e200441b988b3013e14dc2a0897912da244c3418951091211ec23787ad025e24ac49f8093071e321a04fc8b3022202344b08371107e0694677408d86ee0dc422c401584be0ddc1b88375000e00540d8853d0bba22cc41f853b028a25e46c5868311a2254416c848907ce011c1098b86802b067c4b080151166175c046895108f624ac24487ad04ca1b84393846f025624fa046c44504bd005612f831b035a03846df883f011a027c14d892b0baa0054229c951088b1a0c4bc40158f5a121423783e7002a24fa0ebc2e300261114413819f04be0ddc1ba853d0a5e177441f896d028a25e414d81c10be6362c34181d711a22544363824f065e122423786cb0f5a02bc49f444585c6219c08c811106ee0dc4229844508b3177428c445386e22454060812904051116171896110ce110c45942e38232044412f86410bb60c7c190831505c619b44ac866d063e22ac336831f0642004c2ed83150372217c221c371034e33ba19fc3711a550b8e08c81110c820c7c19080130bb60c540dc863b0c2a0dc443588b705c625942b184a2862b0ddc1b885190a7a24d2171c5db022218ec30a897c823302d4088825f0f9a04643f482e30cf619bc3f687f10603176c5c642e3816a1f3412f82e30fda19e43f242e385c61f1408c87e90bc202d43e6811104be2e343f882f78cda1f92171c7d902321fa41b8837500220964171878101420bdc3f685db089e110a17bc25902321fa405a87cd0222097c1bb837106ea189c3318cd10fe20c9c6c585df08850b8e08c84890fd1046605a87cd04be19fc3f240b5816a064c08c42c592ea25f432e8978823302d40c38118847317e41f08013000e0f6400884cb01862b9c14881e50d1d046617b82c5016a044412f83e106e205ec41a883902321f94464880901d632cc654862b0c8225e209fc66712e904661f182c5016a0bdc1f0817b106a00440c680a111c620e4128811104be0dc400983d9027e04642fc85cd0492185403e824704820d1c2618155028714bc2cc411984a20b1408883e307c204642fb85cd0c82189208cc0b50222097c1b8811900fa130a08cc2c50222046412f413f80ea02d2056c9490fca22ac4be88c910121e9c17180eb015a12c40a1411987b20f8c2cd83710472046409f42f7816a01d40ab42c586d602d2154c5df038d0a3633b87d8832311ec051415786e2021a083c25f00220284053819109060d1a05ac111016a055c123824910be0f441b88837020e12e4455820303420154094807116fa006463d410790be0f841b8801300220bf41888101072a1f941018515020d055e05a8111048e217c1208885049220dc0ab82a706de0cf40fa88c882af217c1b884b911560684679820919c502d608880b502ae19020f7c0130bc60bda0abc1ef02ae02d4088825f07c20dc40088077062e0c0418c83130972040410182430f7a18540838d8f014d07be0ab80b502220f441b883d9078e19046dc842f00ee092418c8313097211ec244888f051a11c42b1845282af02d412f811106e2130c19f815707c200440f7830106320e5408083e908b20dc413687d883df044432080b482d3215c33e886282af0c4c6c040b58222097c1f083d106e200440b482a702ae130c19f836f061e0bf41888055020202d424083ad058a09a45fb81cf1966042460a40b582d2097c088837102ae130c1e882a7067e0dbc188830f00aa0f641f18d7304a2097c1b88013000e004412082490b321a3c37f85350a5e) (ReplayFast.packedGroup 6 0x5fc046814c8173032405882490bee0054032826106860b5c1f183d107b202e41208247098e050c23d8015002600440da81570316030424480a282af004c0da818e8173032405882490346024406480b1000e0f64120807f0172019a0a6c14d03060dec4288875104a055c44b41a3800e0a7a0c7c14d03060dec4858851004620942b081a31801060e440883310b6055c452414d905221e44298157113502c6064824901620aa412f80910192051411c82b306860dbc2fb801500ca09840c780b10906177c0e381ad06ee0f641e8842f05ae00441b980a1025207440c1817f062a073c2a3814d1ab61e7c14b8474838f0dd41bb85df1b160f641e8842f06e60c4418781c7072a060c13481cf011a151c6ad8403029b0dc433b84dd12b237c40a640b184be063c19c809101920acc0a282390bee0d0c1b7801500ca098400982cd011a084c29e851502fe17741f0837706ea00446c580b102020e5405b828d0fc90b3600a825f011e19dc04ac0951235063e24580c9056611fc048825f028a08e41a1836f002600440c781ad06220c3c2a0853b014606d406041ad914219dc455418f84b2024406482b304be051411c85f706860dbc00a806504c20b5c00880a5031e246c3cf8949012632642b0853b1289063e2e9867712461e9c06880930dc21c9c2398da11271055e14a80d4820f050465140c9835a027c00a825f11e219dc472847b08de122424288dd11c21e4446c837b086602bc474853d0a5e10dc41088ed08ae0a840e081570e61024604f825f020e0c9c0c48107013e0b8c23d88dd0ba211bc4708161002a063c3e688dd086600441b987910146024464884410e52121435a88d9074a0322083c193020d060e42b867710bd041e03a8106829305241664107848e0dac0c18106847325f433b895483070f8c1e8857905c6005412f801306e607a403c807d036a14ec19c81830c562ec41d28d40830731e4687410787c60f442bc801500ca0dac1b282e3056605141f083d900222454175875b020e060c0b9810305b611a4265823908910b6e00887aa820f0dac0a283e307a215e4171891505d61d6c08382da85d721ac45b82f517e90b6e1f0801102020b6c5fa810d0f790b8e12f83f103590b6e16d87bd05d6212a16dc2f905d21f2216cc193030e1f62162c1f511990a6e153833d05fa0dba0a2c14504be191416286650cbe26020a2c64504be051414d847b05b2077416d88b3002a11bc2428489127e244c3d6837b052e258429e852f107e037c4b641dd88f609440ee42db84be197c14d847b05b20054455846f090a122449c890b0f4e023c14b853d0a5e20dc4b480df807a0e3c06f42d99256197c491429b8536197c3308948853725e4335895083bb17dc1f183e1002212242f085cd0c4a0cf417e818b014603820a2c09f04be23e432f88f0813f097c04f8645028902d6495837b12c1027e12f835107ba027c4c4825f06ee0dd405a853d0bba14bc41f8d8b12da0cfc14d81c111a217cc2378489049e0cbc49f87ad015e1b2c36381dd090a0f9a05ac09f002a097c4b0833f090a244c1bd847b1255027e12f833f013e11ec05a4279815e0e3c12783be816b09e412f8679002a023c05a427984be19e41a8837706ea14f42ee852f0912051449188370f4e25a42378d8b053617cc0e08939119210cc057824f065e09e43998457071e103a101c91712ca0dec49741578d9a379a05ac4851215027e12f835107b902561bd8944811f25641bd892280870f44082821f07c60f6407085f704a217842e6878f016e007c060801506e2001c1b98489090a138c6628c210086024448083a9169d010e1b8837300861e52043c3831136023c3cc401584be0dc405a8015013e0b6c0ab8203010e0bc404a8c8908f60b6204ac25f010e025400a820302ae198c45982f305c61eb2179c09f04be0b6c04380b509120bc204ac015013e080c0ab80b506e2224c644808f012a1e4424188dc85e3103447e88f90cc22392088c12b11fa19ac4784087813e176c1018157002a041405a811106e2190431d861b06460864043420382ae027c00a810500220c020abc09f002a041405a811104be0f441b881570c820c7402a8087063609a41018191109e19bc42b4191802212240c8415784be0b6c0a282db016a097c47e88f90cc2055c47242db816a097c17982f111f20b6c0ab832791ca19dc47842db813e0054082801105b60c0668c80a685b702d417982f1112623e404f8015020a044412f837706e20dd466883271b16177c16d88dc85e7027c088830085e3027c00a810500220e341798483014e0bc400a8105071a004404f82f30906029c1b888b305b624aa179c3db002a04141c6801101420bc600a82f306e20bc468443db802a04141c6801101421eb445982e3811e0b8a1c6c25f02ae0cfe22986790cf6252210fc0c1043e03820abc09f002a04141e88011091211ec05180c101c2087c0ab41a588aa113a08cc1a50f8d027e12f8119013d06c61f080110202119c07e41198362046419f8015020a04441e881571ba6015219fc111002a041405a825f07a20dc4320831d04d20c6c02a82030cd2213a18dc2510bce0a041e88371063a09a402a820310d5046618d8015020a004405385e5016a044412f863b08aa18540d2811911c90c6e088864105e3005408283d106e2))) (q (ReplayFast.packedGroup 6 0xd7c264818301f601c40a1c14307460ea45ce414382e634e207bc0bb04be027c2ed848900ca0a04068409b817603340a181910136077407b409b8176120c00585f703360ddc1ba80650136170c06485db0169077605d81d3013d06462fb837706ea091c032809f0bb6170a0a1c0bb0906002c066819b0b8216d407b8281013e02d404d8247019103de05d84890906097c066812f06ba03dc064824701a103de12f819b04060254335808e819b019406680bb0286176c07b85f707c20ddc1ba80110b860a0430d81010322029c0ebc08d04260322053c25f0176029c0abc0d108f60742053c0bb0bb6066c1e88011062e01540ab80a703ad07460cd82e7011e19b4101419182861904066c06504be02ec0a185db01ee17dc0cd83e106ee0dd400883730b860a04137861b0202062c068848908f602840c780cd010e0e8c648418f8fca1f3433687f0831700441f085f70bb60ddc1ba85c30c3604041378241072a091c14987bd0f8207d43e44143817617dc0a1812f013e0d0c159806504c20dba05bc3e307a20f6405b878f0099055e1b883750022120c0c5414381ee02ec0cd837706ea002c097809f06860acc1b7824701920cac05a85df1b1503de05d837706ea178400580f7025e027c6c5824111a2091c16040f78176033c2fb825106ee0dd42f085c30c2a097c3208313063a03dc0c880d081ef0f4402a801107c217dc128837706ea17842e1861b0202097c0c780b705ee1f32067c2510bee0f8c1e8826f10b22452066c79d1a1d02ee066825f02b609240668065019e097c09f815b032604bc1f183d906e637740a182410b3603dc05d41438bc60ddc1b88013062e0c4c137879a819f033c0668142819f03341f183d90a9a033c11e859a827f04fc4c2815712f9050e0ad825e81f7050c4aa80fb1025050e0a18803095a1ffa0a1c4b1096a24ca067c54d0286150a066c0cf019a1534124809e83932bac57641a5834a0e941d18ba8834b2e7c1d48d3a819b033c2fc83e307a20dc41ba8615038e069406685e51b1e18fc0e4844e819b097c06680cf0336023c33f81d0834b03341a881458346097a066c5f90c2a071c067819b03ba0514452889306f6226c066823904bd03362f285f90c2a071c1b88375019a06920e3c37706ea071a11cc8ab0cfa22820eec0cf03a201940bf41458c2a033c0cd806502fe023c173834304be19f404a8ce50289075e05b81dc828b064c12c84931b360b5c18b824900a61a2a067c1d7028a056404f800b13020a6406788d1048e0924433826b0471033e005837706ea18846c586cf08ce33942f484a7101e24fc067892a82b30d1c12f4145801622cc04f82a7068617e40a2862111a20ddc1b9825f04ae0d1c6ad819302b20dbc18781f50901095e124854a847325fc41f41dd8fa60dec3ee41ad8bc60a020cdc1dd11b2066c48281ad121507760ee8241048e21d44288d1703ea22f20cdc90b0336095c487825f0cfe08e212bc257122e002c0e9891284af066c485825f0cda08e612488d88337066c0eec00b1225066e0ee890f1216097c0e989170cda23640c982b30482066c43a88bd03ea091c42841d38bb6074a0eec5ff0a9a242c12f800b0cca244c48b81d78bc6074e032828083a3249c487837b12b907261768454838f09442f385c2838b17dc24841bf8c2a37ea0d6c68304bd069e199832f11a9068e0eb88e511ea19f447840d181a204ac472418f87c60f441bb837507b2094407082810b861e3c05b87f083170284227413f827e19ac332894c827f04fc4a4418386320f8419e8341180505fe2f2828082e70e945d3416387c60f4440b855b0322216453c41578cca19f44aa414d9192199446a414586ee0dd4128896682870ddc1b981c4813f027c00588f8825f002c0a28988822315942b1896081f712bc4a140d5833e04ba068c4d5022103262ee83148183144c32d40bf82e603ea045c1c90115002e313800a817737743fa40b987fe3882048c161017d002e12f800b068e030400580c90122051412f80b9068611b406a85ef0ce224e406888ab0536062c46483ad0362093c24387a7054a02bc0b1880918ea13042bf80bb00ae08cc1248159106e06fc36b40d181aa030412f867101a2121c3d340d181aa030412f8145001602e433880c901220d0c0a1836f05ae0cec068414381aa030412f800b0ce2032415882a70f4e22ac402875f0da6034417a824709010346068840481ab097c00580d502b225d40a280b901920f8c1e8814281ab090406440c18016030406480d5049220ea06ac00b018225d412f8145017203241f183d103a603540ac8143848e11f42bc856502860b141a1862105aa0bfc0d841438eb6344c17488cc81ab0ddc1b982568183032412f8145001602e41a18091013e0ddc1b985c70ce2242c060836f05ae050c41b82a301aa095c0ac40d584be091c23e80d503ea22ac14d88c88287092406440c186ee0dcc15882af0f4e347c0df81c102b2356c4b440b9930a19c44be400b816211ec06482b30bee02440a2801500160f7c1b78283068617342ee84850405002e05884850015014e21d88331036069c40a400b816211ec0648145002a014c0ee800b040624bc45b853d0a5e11bc244884312e2250c3d8829501bd014e16b80b108f603242fb801506860194130824901720e54029818b0482) (q (ReplayFast.packedGroup 6 0x1562f8866d034e23243d3893912d220dc127805480cf23f446a89430f62210c4b881a7049e17d402ac03d053a02bc0e085ab03b5014e00983e307b2014c21680bb0bb6097c23d80650502015413e827b05660adc0e8852f0ae21654125806f046901560098053085a02ec2fb806504de11ec244801109c601540b1818b014a01dc09940558026014c21680bb09c617dc032826f0bb60a0423d825f091200440e885710a1a382c0528077026601340c7405380260f6435b4013810e019c00980d104bd010e129861b0125004e124806500aa0c640c38067010e010c1f083d100260f64008824704be04fc2fb85db056611cc23f848b079214ec1af84c9175606d40aa80fb00a62e0405280191901014e0cf80b50ab6014a02ac08f00ce021c02183d10022097c09f80d10bee176c12380650b9a11fc2458055014602dc3f887d90cd61f92047c07500ce021c021825f011e06342458118811f097c033808700860f8400983d90022023c26780fd032a04fc2a0853b08fe11cc05180fb102e06dc67e823700a60c5c086408f819a097a033c0670022023c021848708f2028c40b8087012a097a047c08704be010c0c4848500ce0f841ec846d09ca134c05f815a80cf010c243808707c20f6400880670312023c242847908da0294050825f09ca134c055831902b502ae055825f170a10fc12182e1029a2332050c32101cd019e12f804300ce021c04ac48502b5024e2fb85db0b99019e1f0801100ce345c080406787a2091c02a8065010e010c049806704de008c58140678326062c1e8824700aa097c00383d9048210fc121809500ce2c5a04ac2d1048e0f4402a811b00d62e143d482e10f91024e12f819309aa021c02183e307a20ddc00383d906e601541248241126a166c05a8053012601ac03384850a8a14b413e835f05ae028467d409386e6033a043c3d10026001c1ec83730bf218540e38095010e024c26a8d63015a064c53c806500aa06c40d681b9049209040298067019f008c5fd8bf9177e2f545f0813712a502b604a80ad05ae1902056c25f0086021c04a85f90c2a071c5c683c90c12178c6d380a119f6352427d895d12b219fc47440a1814200745d840a18b4a25644ba88ab09f61a2a049c0430126150412481448127025430a80930142097c16b80870bf218540e38095126a02d402983d10346033c18c805506d6073c34380ac819f05a442f40b586ee0dc415d40ad90ae2284417897f1299028604a8640810f025430a80870127176c31d408784be02542fc8615038e010c0088245048e01940d185cd02fe07bc0118487014a190410c83210126021c0148bc8812b17e430a81c700860f8c1f083d1000e0f64008806504c205fc0d681bf0aee097c123821d04761d6c0d18d630206019c0d180110792121c03f80a503120434049c7e50fd219fc3e6408f8792010e05080bb0bb617dc03285cd0c3602d404a848900220dcc0cd808f017611ec051809309c2050c0c9817d07c2040459983e307b207440c7852f0a7a1654021897d0f4e20dc32380de80870dcc29e852f08de182c23d8b33019e09cc021850d015a06943d888430b3e037e01e8bb2819f021c05687b11086250c47e8971125e22dc14e80de815b191c3368c710ff603ac45d409587c2004405d85db0bee01942e6861b06e6066c05a808f02022ccc306809302c20f8c1b883d9019e050c068812b031a05ec07d84690146205c05680f7010e0444461809512aa200c297864701d62d8c2ca83048223107c64a40f78f120b6425887f0819f0f841ec84cf019b05ec06840b580f2024a050c0bb03a6026a047c0bb0136176c049819b000e0dcc0c381810312097c047853d008e03440e48280811f024c0c48171030e026c12f80bb0bb6066c1f083d901a20a041418c69099611a4047409b813e0f840088093030e05ec07e8193031a02ec2fb819b06ee0dc41ba800707b20dcc005812f0fda25444078343013609442f08d8b11a203ac050846903c624fc26584af028502861e880110146087c1da409b8fda02ec1bb83750022028445982a9016a24ac6c58d8311a1024e05d819b07c60f440038373019a002c04d8093025e027c0c183430566219c124836f008e15e44bc8311034a032408840938136033405d83e10022024c159831906be345c08180f70c82004406787f881ef024c06680bb0566176c0cd847b08d205ca049c0cd01ee02ec2ed83e307a2024c0ab86150d19055e049825f02ae02ea049c0cd01ee026c12f80bb033614f4297819103a6034423d860b04be03442378092832317dc18f81d700ca09ba049c3e107b2097c06884e509a602ac25385db0bee004431f86410b82033c052812d029e054c14881bd03221e4447088dd1126208442780af012617640d0803d0af906460d381910cda20dc464893912d21e9c1508278832325c445b87b11286210c1268295015e0e3c1df40f781760c84123819101ee15c432041918642097c23d886d0c2a034207bc2470176176c12f80650502074204dc00b04be033405d819b0572120c04d80f7016a122423b81830ae205cc047c09505ce1a0c0474183848e027a05ac0bb0336176c2ee80b481ef026c05d83e307a203dc2ed85dd0af503de07b809b01760ae4066819b07c60f4424484770af205ce03283e107b20dcc18c828106de) (ReplayFast.packedGroup 6 0xf045bf81f1003e31fc06e8b590e2a04143a483fb0d2e1c6405f8d02814300841c58087002e028206fc6970e32035605f8d2e819f35542d18d568147028c5bf40cd809a304205fc5a51c2d02c60268c28814b2d44026c04f07160132051c8a919fd028603c8b7e80cf01c45b440658832028202fc49f015d013603a8027800e013402f808700ca2f140338b5103da028c61480270e2e03541d180a4804f2f140518c2903da009c052cc11013f144c1e280be804f35bc6f68c27169a2f6c2508afb026a2bf45808c2d0b4a027c0138c071bc62f32051c5551152037c60883a31942029438b4067800e013402f8065010e0e9c03380d5178a0e9c0438ca7184e10641fd87171ade1c245a68afb072200645ed813508a22f3448e84a109a6378c3ad4067985200645e6801d11223042032c06b000e013402f83fb010e2d441d380651822019c06f842280cf144c0f480670e2d019600e8b5080bf021c02f80650b2e028c1d183a700e22e42051c071014602c45c8802716d102c600c801d1911028e65380b115e62e445778baf0356028c5c5809f0b4a2ed2051c129014502c605885a5003a34ba058c3fb084a1c6438b883d1ade12645a68afb026a038c00e8cae80cb165c0388069019e315a02fc08700be165c03240a1893e157405740659b6637d469583a3194e353c4a98135026e330425080e3004e326202fc0691b663182026c007010e017c0268065178a30ac616896f0e3e02e2032c0870b2e019405880a112de35bc38b80b91a5d02c6696801d00e22eca051c1e90145019662b8071019d0136003805f009a30a4003805f009a143410b81e900ca022640381df033214b46f54065883a01fa026c597010e01946aa8c611a5625dc026405f80d210742b78c2a802b0fdc1fa8d2a802308143974007810e004400a80e7019a03ac0b580f901122c0c5fe83fb00be2f6c00380fb044e02c461380d981a23272058c635078202c41bf80d881f707dc359405f8aa22ff41028b030c6a0f0401281370d122f3402f8c271c7a113411380d881ef006c5a840eb802200545fe80cd02be039a06cc4190b32166c294852f0ca2036424984bf092d03a606e808302461c52073c011002a2f140748e2e81ab1d6461640d18b4a30b2066c011002a30a204dc06b189501361d183fb1bea108a00ac071019a021c00a804d00362e441fa890d004a2da2026c04902d62dfc6778b1f19fe0e9c6538cfd009a1ff4680404d874e026a00ac0cd083a013400d8af516c22e442b780151765013620e8cef163e31342b780151a010046008807117fa22a4021c02918210046043816b01a22ff45818b51074e03540088c1107820fcc48683091bf201340998bcd0896010c60340118aaa00445e280a50e2e037c65040118ad2146c00880df89ba30b206acb51160605ac20e8c2b0ade2f1400e8c111bf2023460340d1810e034403480d5113e33bc00d8b9081ab0e8c2aa80cf194e035465084dd05a5035638b88db083200a467e40d1810e0334034889f1a5a2e4462b83a712ee10a469740cf803a2d82066c0290f69032600c8c3c814b329c46d8419184d02561038050810f029404a83c503e2021c28980bf8a9a0f1428983870bbe07c471e860b0906331459e8747042609c2043c0870057008466440078c6a0f140f88793070e151c2a683cf0896111c2948521033a182c2e18007052208bc327859a800f001c01540b3800e02ca05ec007017902ee0038924816f001c37140b5800e1862058c007109902be00383ea815b0f0c456402d844e37141b08367005a078437f40ab849608c437f40a78402202a052ccd30046021e5f5808700e22dea051c8a306fa38ca050c3a30135027e1d1809b0aa208241fd896318d61c6438b82290c0e20f4384856b0ada20c46c984f709f21ce43148434813725bc38f8380812b021c5bd4093892a0cc2047c5fb1b810236100803e810f006c043408b843a21a2043cb99010e022c046801719ae054466f851303d2389428d86eb17e50236043803b083a01fc20e80170d39022e043801717c1021e5cc8597199100560b5801480cb23bc1fb821d10b207a45e9850d0ab20192033c7091c4e1dfa032c10f037501560da80538a0a022c2a2404384b609d44ee4015800e18d41fa80490466106c00a83ea807f08ac01f880a802b0fd4281861f0b35004e4538b4c8017045c1088050800f0054003800b013d00461fd8ca10e1a0e4a005c00b008600440038013130211fc00383d107b210bc04d40138bfe004c021c01108f611e405d4013800e0562008c011000e0924120824700aa002c02989808023001c02185f9001601940088013094a122c04d401386d6091c4338055049220fc06a8241111a24ac3d680130542378436486d304ca22cc2f083110b9a0e5405b87ec80232e8c0c383e1002205ec07e87cb031a028c0c980e101620f8400880fd12561fb4468880f1b0622ca02ac3e307a2091c2bc4053907e24ac446886701aa2692021c007025d004e0088740800f004c00383c70175001e00980530bb6001c5c683c700860f841e883d9002210bc3208db914f2138c0b180c90202029a003c5db00a62e34021805300260f8c00383d906e6097c068842d091211ec237819b03a214bc29e808d0b2a011c0cf806700aa20843c888f111c223b401e8581144d)))) (q (q (ReplayFast.packedGroup 6 0x2ab42df85bd15b62a8451a824f05be02a43b7808708ca14b41ab813b02722b5456b8dd50bea070c37340a989ae168c3238add069e28d430f85f9009e05ac5e980a3004602a2062cc450f422d6a051c5bd0b6a09ec07f8db11806020c10d8273014502fe00d85ac8113105c01985a309ae101c323871d0e2e2f443a687110a3620741cf83cb011102f60038b9a8177001c68e402980da00a202ac01b1a95013656e8449156900a603a8079005201346104047916a1cec6ae402980aa0264023802900462ff202ac01b1a6202f405d84270e2e35bc02a8bc11196305a02ac01b0132011c05e8d310176109c38b8d6f0042015205dc01b0b4634b202accf50ee2312a023c075008d014e2868054808f2bc45e982170a1a2c1c00d8053008e0b94616405383d21d1c46b88e70a220dac1b68365102e18fc0da818d032e0a440c3817b1182030c4398469051e1512023cbd3042e07a428688990f162c1c00d8079049637f405d88bf036a097408e805303d202fc28881b5032e18fc2de8747008d02fe05f8c2517b2308c5e185530d1102fe00b8bba808f001c06286d50a8e14b402380bf0196033426b8c26819b2b0c559866d1589032e60883a916a102fe00b8b52817707a410b850d1132006c22d80bf0a0a0edc5c18007017502fe0f4824b0e8e2e0c0f48007017e03161db80ba817f151c0e68235069602ec023839908ee065205ec4d71a51011e23784850731006e00d80468127101c116401b95e2006a023c01b008e024c6d980bb9c46347205ac6cf068a0bba058c439017a1192049c0b10d5e10542aa8527012502c65e9801a815f02a462c8cd5026e32c2054c013188e04e462040a38c6e0b1c19240a191f6118c148409f866a16e204bc30d012e2b7c33f8ab8812f19e433b8671156d022e0bc8389143501961a7834b0b35012e26c8b7a804f02ec12e85748037006c02380971a6d006e023801b19f2019404582230abe24841fb80491046009c050401b8abe2484032808b0446006c013c3f70aaa012420c80af093a35cc013401b8096011c00d8b9b01460192045c09f0096011c5cd8047013e0194045801d1a39028e02483f71046028620a85550a4e2eda04fc065009210542aa83f7043a208c5ef80b51711025e20a85550a4e14746b98767013208fc1db81f30a96182c47d406580ca2ff40238cf9004614cc67740658096019404b809f0a662d4a04fc017012f012c07b408988a212da01ac96b006a23ec0f2860b15ed01960238c1b11160e6a025c0e50095016613f835e809701c4025804719f1012e0108c1b008f011c04580071a46011c038801d000e2e92023c0071842011c0a8804a809b005c5d24047808e001c61040479116011a025c0070db5011e0038023004233b2016c021003e31f2013c06509d235ea009c13d020d002e0a5873c800f009c00b8013000e002c0138e3f1c55004e01380170026002c5c840138046009a005c007001638fc1c580a30016009c0118007009a058402c80a08017001c0f3809f0716028c013801f0026009c044802307f6320c00586970e3202fc6474013800e079c04480270426004c0828047005a144c3c988d700f20f4c1d580fd015204d434f8afa805b0e2c05180270112008c00981131612011c003804b03ce07541058551191a00b442e86b2808f004c0358027071601e404381131879004e1c580a3000e079c05083c50426144c3a38047018a369c12c8dd711ae34141c385ed087a1804058804b0112009c1fd820b0da2014400982bd0d2a1a6434b8d6f0d521c6457d8097017e04d46d88c728143009c044802307f6082c05040b1800e084c03581e70112009c1fd80b1078a144c1c387471b4e10f40238259018a082c02886990d2e1aa438c8097017e30fa058c027004601ac055c01f1875016608b810501ba016468480dd188609b202cc3c3089a1c5402c86a1035e2d62054c105004e0fec1e683aa8143037c02840898142022471f8006814701e40434089804e022400f8c988143009c05180898716001c050857f042e079c28680888143028400380a583ce027a050c02712420284051c0231a55028600380ad014216b401340a1800e085c0f38d1b000e085c0f3850d160e2f4c47381df0e8e205c0554059889a03740544027871601640b0802680b3028c058804d00b203443ab405981ce028405183a7016201641c58087009a0fec38c8717107a309c24c841916a9028602680a501460e9c05883fb014220f40658d910e2e35bc3848afb0966364a065c4ab095203ea058c0a3003a02c2051c38b0146021a058c0b100b2001c0268151182102961c580e3010d01660268c2b019a032c058838b010e013403c805916ce029202cc38b010e01e400381e9009a0434003851307820e141e781cb0a9e168402683fb07021c5c38480a516420e4428d84510a9211ec075811100b22f12088c04d184d03ae02680eb178904361d38b50819b0e2c04381110146007406640e7821a039a088caf1000d043e286874680bf156402f410d871601b404340fb86b22bea050c3fb0d3e1c2c38c8a80800f02840268bfd0036001a07cc3c1092d03ae1d383fb16421d5c38b8d6f0e121acc57d83910b0e12bc259842081cf01345e240e380da2f12003c38b0142001c051c04d00f22d42050c023002e00840508cef0146) (q (ReplayFast.packedGroup 6 0x174063803500ce01a41d08b7b16e601b402580af175d01b60038b9b07fe210428d893d0d4a1d34115858c80d30174033803100a5019e01a8b6080bb01a405e404b80962eba029c0351762001c01a8b9b006a10741bc8053017a00fc287803500ce01b40128b7e80a7004c5da403f818e00d40008099007e02f40038b9b016a2dec5c58bb300d22d84041808d175e012c09e805302da2ec2029cbaf027a2ecc5c5805d0d3e35e4053805316fd02365b08bb3000e2e6c57a808d1762117c06f889d076e23ac09a8153029e001406481e516fe08540d98929046a092a046c00717360234060408380d22d845bd8225176216840418baf019f04f40b2895a8107048404180e6819316842a783ff019221843a2403f818e00d405e8b7317160afc5bd80cf083a01a45b08401026e03545d9801b007e2ec206ac05d0d3e1ae407740cf97162dec0858b72819308346e340c780ea02f60008035017903060368b7e817b008c5a84091802630e2036c21703d2043c44e4059802630b201ac01d0001004630580f8800300040088b90802b04f40ec4011800202f40008099002a00341fa80c100ea00442998bb080232dfc5d98b7b1be60ebc41584f50021005604c8001001a2d44715801519722ec200acbb3083a00545b0809100da2dea00ac1d516a10006000801501762c6c0038058802b107400a801b006a34ac0008099002a00d403a8cd300d2315c20080d50e2e35bc49e80b5195d017e5a0805a807f0cdc49e4015802a01a400040158002005405d80c5000e350c01f889f1a8100fe003803f00b30064648403f83fe0e8401840158002026401f801500b2315c6968d2b00be089400c8c8880bf01d46698401195e24f434f86b900be34a428b8c890a1e03cc684405f880201d46698caf127a1a8c362869f1af204dc0638cef11de017c22d812c80bf0124209805f043a2ca40428507076e2c1c0f485050bc2155a063ccd3043a107416e8105019204a46448d2f018e0fa40b740c9995e07ec684403f80b22ca462b8d2d0b4201d46698c9d1a5200fc677821501920edc0f4889d01be00140a981b31b760a9c70040c998ae334c2008caf127a35bc38b80d4807f00fc696405980b200641fa893b0a66326202cc3f500b224ec064405987ea24ec02c8019193501662cb83f5003224ec01f8c7e806306a41c04001802e000402c80dd000201645e08099000e303420a841d0036305405a85270d5e0edc5eb83971826306424d8451028216940184059813200de0068096800338dc00080ce8067001c60e40018002026402c83b11b3e00cc01b824501f500ce036853f1aaa337c6a780331aad016600b841d185602440368bea8003033c02c841d0132000403f405980b2033e00b809680b3016400b8bc51856309c2a785a1185a191c586405981d6035c02c80ce81fb384c61a40fb8a160ebc44c82cf110503ae06b80591aaa31846a7822b0aa6163c3238d5681af035c00b8c2881af005c13b80d68127024c61340d7980e2f14615808d17f900ce05c85a3006502864c7898d05d2265a01bc3b10616142c29540018762104c383845f09c20b3c01b80010296035c050400188261384383845f0d22000436c880081bf104c06f40358132003620a83af059e149c006851d006902d635780b481cf08ac2a984a1041e040409a82bd03fa0172071c64719ed00fe102803e816b105405a83b7059d02d6293841512d600d40018231016a147417783e50569037e44e845f0942000c26983490205025634b809481bb001c3428c0c81a7116c1098dfe81a312845ab40cd800e2fe2065c40107fa2f1a062c00718b502fe1b48363052102de0038d428163001c60f40af89362502054c4310d2a1d2a051c785129e034c0ae4039850e0a1401c80b6813b001c6064097800e306a049c4d917d50226093872a80cb166403288fe801f003c05840598082142c6fc83c10bf617dc2a140559116004e00980551a5201c400e8bae80ab004c6138013177100a6228851b0739004e044801300aa343c1aa802909ca136c00d809307ee087404e8d4b0c8e2aec0348c5d027a016451b4055843600a404480130036024c1fb80710a1e027402a806909ca136c3238c5d174a325409e822b018e28dc55281771329024e049801300463082049c0131a450226009802919b1014e10e8bd303d22c1c02982ad04b9013638e87170e9a1c440494013815200a400d84e50196004c26b8089009a0332044c3fd09ae021c0448ce0809b191c56e804d0cb2142422486530daa0d541a9834f155a183404b80a31469004e26b80af017e191c56e804d0bf2196428484490ca61b541a6832d069e2ab4306861f15b6025c51a82df01462f4c00940a38272059c2c4800713261bcc23b84830d862b541318ad0802728d40b58087076e2b0c1d480c5002603fc051812500e22dda05fc0bf19c102be26b816b1a5a191c56e85f90cb2142422486530daa0d3c30f8a35015e2f4c05183f7043a0272065c0290152006c06585a3019b01a461540cb8b4634b42d18ce10b4602fe06583fd09ae02fa065cbb300e230aa05fcd990e2e35bc47b8c628113109c019c4170066191c1fe84d70e2e02245e88711044e146c3b78d65073d02a626b80290036139405f86470b462b7402686590a12112432986d5069a0a2c144832d069e) (ReplayFast.packedGroup 6 0x27a004c0510042015c038800d000601e4270841907821abc0e58513070a0f5c1e9877900720524005803103d61934264846b08d2152429480bf04ce0a42001c05300060144031800f015200ca001c071001a00b404480030102113406d8ce90782243471e86dd079e0f5400484930bee0242016c00f00a200b401a804a805b007c028400f80e20f04007805100e200343b5802c801f003403880410ed6072c28981e909e6239c22583850a8e153443b895f0c6a0f3c294860b090611a403280e11b2a24240a3800f059603d406185b8801f257c08a800f1b61019608f836b04260b24183832880a3017403a800d801a01c404a8061006d00360288067012a01c4030801b00b20194038806100da01040c2800d005d01960388061026e00ca028c06700e2025403080a500ce01c404a806100ca018c08b804f003625ec0178059042201440ba869b026a1be40688055057a024a032c09500ce013c038806100ae01fc0338071012a0184074806480cf01c404a806100e20254020805d00ce1b9204ac095012e01c403d83bd002e38aa04bc071012a0ef403d8077179a00645a84095806e014c04d8095014900860108014812b027404d8095027a00cc24d8097005e00846e781e700290256038809d10920f4c226809b00ae03a40518063020a23dc04a869e814b005c015409d80ca026e038809b1636017204dc08d01330064022409795f61a7c35c810901e1024e08b82fa8123182c2978df6801f08bc0074071812601c4048807b002e2e42049c09100460132048c071009a01dc608408f80ea00da038c01d00e22e44011808f00e201dc5a8408f805601c6038807b009901c6011807b00e10236015807180e20172043c62b00a9020e1f6859c806b102401a88b501da1a7a036c1090065019600f804480bf102c115820b00bd009e0f4850d160e2f4c22d874711ae009c40b8e00801f023c03240098012003a034c40b045635dc4084001800227c2016c0010059019e0008b3880c70004687405d8002308202cc0011a9101560008d4c80a700046a3404d8002348a025c001192d01160008c94807f00046a540378002336201ac00118d900ce0008cbc805f000469b402b80022e92014c001175900560008cfa8027000462e40078a9e102c1158209057e379402d4001800201ac00384a70026005420e805518c9001e0098c5f000225ec0038c5b00270004009801503ce085c2868899100e066400a850d0e8e00040ef841d00360f243874013883a00ac00a802f002600cc00d8029000e00040f88d451b9e007c64f402f805200ba019c001002a01c4014841d003600ac0488001002a01c4014841d003600da014c033004600a2019c033005300040388e11005100ce01485a3004200ac67b402f800e107400a801b000225ec6a140298052008c0178001002a01c420e801b005602c44bd8090805f00bc0108001002a01c420e802b006625ec02c4033800201c404b402f8052008c0008071006603344bd80cf17fd00a6000801500e2107400d802b0052305c0108cf4805300d40108033000e1004015800119d600bc4bd83b919e2136409e895b01c600a201ac033000201c40158c1909ba00d4017840112f60ee4609813d0c8e02e4014c71d0e2e1d3438884bb005100ce01980210096021c00a802b000210744bd8013199900ce01f804b00020054038841d0056004c5f94015802a008c022401580a60004035801518c200040388001002a00cc4bd8c2f09b20054000802f12d630d44bd8c2f0772100407e804d186d014e0228023000201c400a800100f22fba022c015005634aa00ac04500460054022800100ba014c03580010056079c6e780aa80bb00040158015013600840224053802a001c015800100d6315200ac0450046000400a81e700a6011407281d5000200ac6e7801f191900560228023008a018c0338021000e00ac678801500b9019e0108001005601e46634063800225ec029c0450046014a02ec02b000233ac0728cf4808b0004038800100d6017402280d9178900a62c58029097901160228c2680bb0114000806b019601740258087177a03941dd8bf10b42024c5f9804d884e08ac026405d800201e45f64045800201c40224053805602ea022c00112f6025a01fc04b000225ec043403792f602c201ac09d0057000405280010056039401a800708b900d6000807100021074022803700570004035802b018a02dc01a802b000e3504000807103aa306a01ac8a9000100ae000804b007e014c01a8cdf116200aa01ac0011152014c01a804b007e3554000806b18c2353c09e884504aa33fa029c00100e2012c01f88a91851012e03c8000807f000401f804b108a3402025c03f000201c40108c2a807f00040388035007e0ecc017804b0ec6014c27a805d00c6075462440638b42153c031820b1815018e0ea8c5e80bb168402e404b80c600fc010804a80c716840008071006a00fc02ecc2717d6033c5e24053805e0ecc3c1404b83aa313201fc06b000100d64bd80008063072c27988768003000401a805300ba031c5bd8031175e018c5da4031806a001c5cd8e0300a6001c063803f006a02f4034812500ba2e6c5bd822b00620e84033804b175e36dc09e816480cf0ffc42087250a36019c4a3858c80cf000c481820e80bb0174033406980a6))) (q (q (ReplayFast.packedGroup 4 0xdc47b86a50e9a000c000803f0456002402a400f80ea003600d80030002002c615800d0b3e30b2006c00b001a000c0008c2b0812003c115880c801f002c0008c0918550036005874f0d4e23dc03e8bea8007003403b80030016003403d80f6801b006c0018059001a143c0128044801b003c34f8d790002003401f400f80021dc401f40038006003c02c80110037002c02e40118036018c2878010803701d4000803f0456102c02d869f0d7223bc08280370022089401981370605004602b800111de088402480268007003c03b800b1852085c000800b1856143426f800305862c1c5e98c2709aa156443d8c2d008e034c5ed400f802a002c03b8bfc80070f1c00140098a9e0022006c0a700c5002e005800100f600fc03d802100f6008c00680ad0099003602f80588017005c01580231722007c1de8b688013167c40e400387de319c2868894800301c4006800109c6020a000c01b00b2003403880030002113427080db038a33a41e080110c6a123c230802c8003014402b8071001a000c004800f009e000409880210d5e0f04031807909c2106400d81cb0a260e141eb83d30ef200e40a4800b006207ac32684c90c82021c235846913e6262c50589b3011600f4014402d889a036c67484e1038a021420c890d1c7a0f4c40f800b0c9a) (ReplayFast.packedGroup 3 0x45b0806f00550006000800b000600fc03b8c2a8007000c005800517fa01740048c2700c2010a002c00b000a2d4402e835b16cd0016005807b00b9000e03b8011001e000c00680148007018c002802f0036002402980030a9e08ac003820912de00cc34f84a11af207e400c82bd0e7e011200dc00b0119001610a804900060024029897b0056018c0b0855f00aa021c320859f06aa07a444e83b7000a06cc5288abd159600f4059829b0141004603b808e801f002c007803b00e60232007c00d0022003c03b801b07ea0074026401b85560262008c0770029003e03b802a801b01a40014009801201dc0064009801e)) (q (ReplayFast.packedGroup 1 0xe00b80028013002400580008013007c004400b80ee0012000c001178900260008c3c800f000462b40058002004a001c001000601ac03d80128007) (ReplayFast.packedGroup 0 0xc000806f013500060028009001600041de8023000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23852 : (runProg 6 (evenMask 217) (s23852,get4 s23852 0) p23852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h24 h38 h46 h52 h72 h85 h88 h108 h110 h116 h120 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23852 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4226,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1100 21),Z5169,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1962 37),Z6956,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u65 Z434 65),Z4400,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1382 91),Z5487,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),Z7210,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3283⟩,⟨⟨Z669,Z4556,Z669,Z669⟩,⟨Z1530,(R (R Z6079 u46 46) u110 110),Z1530,Z1530⟩,⟨(R u116 Z2568 116),(R (R Z7555 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3616⟩,⟨⟨(R u72 Z814 72),Z4724,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1759,Z6801,Z1759,Z1759⟩,Z2811,Z4052⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4272,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨(R Z2032 u38 38),(R (R Z7010 u46 46) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z506 u66 66),Z4444,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1402 27),(R Z5568 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z7293,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3385⟩,⟨⟨Z702,(R Z4606 u120 120),Z702,Z702⟩,⟨Z1546,Z6390,Z1546,Z1546⟩,⟨(R u116 Z2621 116),Z7739,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3707⟩,⟨⟨Z894,(R Z5069 u120 120),Z894,Z894⟩,⟨Z1818,Z6854,Z1818,Z1818⟩,Z2862,Z4098⟩⟩,⟨⟨⟨Z176,Z4310,Z176,Z176⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5318,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7058,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u91 Z558 91),Z4486,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1461 21),Z5767,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2418,(R (R Z7385 u46 46) u110 110),Z2418,Z2418⟩,Z3465⟩,⟨⟨Z739,Z4646,Z739,Z739⟩,⟨(R u91 Z1585 91),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2693 116),(R (R Z7784 u46 46) u110 110),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3784⟩,⟨⟨(R u27 Z945 27),Z5096,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6891,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2941 121),Z4136⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4358,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,Z5451,Z1329,Z1329⟩,⟨(R u108 Z2203 108),(R (R Z7160 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3267⟩,⟨⟨(R u108 Z609 108),Z4524,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1505,Z5851,Z1505,Z1505⟩,⟨(R u108 Z2468 108),(R (R Z7477 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3569⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨(R u88 Z1634 88),(R (R Z6742 u46 46) u110 110),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2764,Z3860⟩,⟨⟨(R u116 Z1019 116),Z5129,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1898 101),Z6932,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2976 121),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1104 21),Z5175,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1973 37),Z6989,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z5493,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),(R (R Z7251 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3331⟩,⟨⟨Z673,(R Z4574 u120 120),Z673,Z673⟩,⟨Z1534,Z6196,Z1534,Z1534⟩,⟨(R u116 Z2578 116),(R (R Z7691 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3642⟩,⟨⟨(R u72 Z818 72),Z4732,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1763 u66 66),Z6831,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2824,Z4066⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4280,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1160 21),Z5216,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7024 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3167⟩,⟨⟨(R Z511 u66 66),(R Z4454 u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1422 91),Z5616,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2383,Z7343,Z2383,Z2383⟩,Z3415⟩,⟨⟨Z714,Z4614,Z714,Z714⟩,⟨Z1550,(R (R Z6548 u46 46) u110 110),Z1550,Z1550⟩,⟨(R u116 Z2627 116),(R (R Z7754 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3715⟩,⟨⟨Z914,Z5073,Z914,Z914⟩,⟨Z1831,Z6860,Z1831,Z1831⟩,(R u57 Z2915 57),Z4110⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4322,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5325,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u108 Z2147 108),(R (R Z7076 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3233⟩,⟨⟨(R Z587 u44 44),(R Z4500 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1483,Z5782,Z1483,Z1483⟩,⟨Z2429,(R (R Z7405 u46 46) u110 110),Z2429,Z2429⟩,Z3509⟩,⟨⟨Z757,(R Z4660 u120 120),Z757,Z757⟩,⟨(R u91 Z1592 91),Z6717,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2697 116),(R (R Z7805 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3816⟩,⟨⟨(R u91 Z977 91),Z5101,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6903,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2948 57),Z4144⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z4366,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1350,Z5471,Z1350,Z1350⟩,⟨(R u108 Z2252 108),Z7177,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3271⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨Z1509,Z5992,Z1509,Z1509⟩,⟨(R u57 Z2490 57),(R Z7521 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3575⟩,⟨⟨Z789,(R Z4696 u120 120),Z789,Z789⟩,⟨Z1644,(R (R Z6758 u46 46) u110 110),Z1644,Z1644⟩,(R Z2774 u38 38),Z3866⟩,⟨⟨(R u116 (R u88 Z1028 88) 116),Z5135,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u101 Z1903 101),Z6938,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2980 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5181,Z1115,Z1115⟩,⟨(R u101 Z1987 101),(R (R Z6995 u46 46) u110 110),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨(R u91 Z1393 91),Z5501,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R (R Z7259 u46 46) u110 110),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3339⟩,⟨⟨Z679,Z4582,Z679,Z679⟩,⟨Z1538,(R (R Z6272 u46 46) u110 110),Z1538,Z1538⟩,⟨(R u116 Z2582 116),(R (R Z7718 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3661⟩,⟨⟨Z822,Z5020,Z822,Z822⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6842 u46 46) u110 110),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2831,Z4080⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4290,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1183 88),Z5233,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2064,Z7029,Z2064,Z2064⟩,(R Z3182 u46 46)⟩,⟨⟨(R u27 Z531 27),Z4462,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z5703 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z7357,Z2392,Z2392⟩,Z3436⟩,⟨⟨(R Z722 u110 110),Z4622,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1558 27),Z6564,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2676 116),Z7761,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3721⟩,⟨⟨Z927,(R Z5084 u120 120),Z927,Z927⟩,⟨(R u116 Z1847 116),(R (R Z6871 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2929 57),Z4120⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4332,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5413 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R (R Z7122 u46 46) u110 110),Z2170,Z2170⟩,Z3257⟩,⟨⟨(R Z591 u44 44),Z4508,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1496,(R Z5798 u120 120),Z1496,Z1496⟩,⟨Z2433,(R Z7443 u128 128),Z2433,Z2433⟩,Z3517⟩,⟨⟨Z764,Z4668,Z764,Z764⟩,⟨Z1606,(R (R Z6725 u46 46) u110 110),Z1606,Z1606⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7835 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3829⟩,⟨⟨Z985,Z5107,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z6916 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2952 57),Z4154⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),Z4380,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1356,Z5475,Z1356,Z1356⟩,⟨(R u108 Z2256 108),Z7186,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3275⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4540 u120 120),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1514,(R (R Z6006 u46 46) u110 110),Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z7526,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3591⟩,⟨⟨(R u72 Z805 72),Z4708,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6771,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2797,Z3875⟩,⟨⟨(R u116 (R u88 Z1034 88) 116),Z5154,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u101 Z1935 101),Z6944,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4262,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u88 Z1135 88),(R Z5189 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1998 101),(R Z7000 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨(R u27 Z1398 27),Z5506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,(R (R Z7280 u46 46) u110 110),Z2276,Z2276⟩,Z3375⟩,⟨⟨Z688,Z4590,Z688,Z688⟩,⟨Z1542,Z6364,Z1542,Z1542⟩,⟨Z2592,(R Z7731 u128 128),Z2592,Z2592⟩,Z3690⟩,⟨⟨(R u65 Z866 65),Z5058,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z6848,Z1813,Z1813⟩,(R Z2855 u120 120),Z4088⟩⟩,⟨⟨⟨Z139,Z4302,Z139,Z139⟩,⟨(R u88 Z1229 88),Z5305,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2106 121),(R Z7036 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3202⟩,⟨⟨(R u91 Z548 91),Z4470,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z5736,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z7365,Z2404,Z2404⟩,Z3443⟩,⟨⟨Z728,(R Z4636 u120 120),Z728,Z728⟩,⟨(R u27 Z1566 27),(R (R Z6608 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2683 116),Z7771,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3756⟩,⟨⟨(R Z934 u66 66),Z5092,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u108 Z1853 108),Z6881,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2935 121),Z4128⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4346,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨(R Z2195 u44 44),Z7132,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u108 Z600 108),Z4516,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1501,(R Z5847 u120 120),Z1501,Z1501⟩,⟨Z2444,(R (R Z7462 u46 46) u110 110),Z2444,Z2444⟩,Z3563⟩,⟨⟨Z773,(R Z4680 u120 120),Z773,Z773⟩,⟨(R Z1627 u24 24),Z6731,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u101 Z2734 101),Z3837⟩,⟨⟨(R (R Z1012 u24 24) u52 52),Z5113,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1894 101),Z6924,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2956 57),Z4164⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),Z4388,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1377 27),Z5481,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),Z7204,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3279⟩,⟨⟨Z657,Z4548,Z657,Z657⟩,⟨Z1520,Z6064,Z1520,Z1520⟩,⟨Z2558,(R (R Z7533 u46 46) u110 110),Z2558,Z2558⟩,Z3603⟩,⟨⟨Z809,(R Z4716 u120 120),Z809,Z809⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,(R Z2803 u120 120),Z3880⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5162,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1957 u110 110),Z6950,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u121 (R u91 Z3038 91) 121),Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1101 21),Z5170,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1970 37),(R Z6958 u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u65 Z437 65),(R Z4406 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),Z5488,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),Z7238,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3284⟩,⟨⟨Z670,Z4562,Z670,Z670⟩,⟨Z1531,(R (R Z6080 u46 46) u110 110),Z1531,Z1531⟩,⟨(R u116 Z2570 116),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3620⟩,⟨⟨Z815,Z4726,Z815,Z815⟩,⟨(R Z1760 u66 66),Z6803,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2813,Z4058⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4274,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1141,Z5213,Z1141,Z1141⟩,⟨(R (R Z2033 u8 8) u38 38),Z7011,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z507 u66 66),Z4446,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1403 27),Z5569,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R (R Z7301 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3386⟩,⟨⟨Z703,(R Z4608 u120 120),Z703,Z703⟩,⟨Z1547,Z6538,Z1547,Z1547⟩,⟨(R u116 Z2623 116),(R (R Z7742 u46 46) u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3708⟩,⟨⟨Z896,Z5070,Z896,Z896⟩,⟨Z1819,(R Z6855 u128 128),Z1819,Z1819⟩,Z2867,Z4102⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4312,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u88 Z1238 88),Z5320,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2141 u44 44),(R Z7067 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨(R u21 Z1467 21),(R Z5770 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2424,(R (R Z7386 u46 46) u110 110),Z2424,Z2424⟩,Z3469⟩,⟨⟨Z747,Z4648,Z747,Z747⟩,⟨(R u91 Z1586 91),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z7785 u46 46) u110 110),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3786⟩,⟨⟨(R u27 Z954 27),(R Z5098 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1859 108),Z6893,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2945 121),Z4138⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4360,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1330,Z5452,Z1330,Z1330⟩,⟨(R u108 Z2205 108),(R (R Z7161 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3268⟩,⟨⟨(R u108 Z610 108),Z4526,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨(R u108 Z2479 108),Z7512,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3570⟩,⟨⟨Z778,Z4690,Z778,Z778⟩,⟨Z1635,Z6748,Z1635,Z1635⟩,Z2766,Z3861⟩,⟨⟨(R u88 Z1021 88),Z5131,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1899 101),Z6935,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2977 121),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4242,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1105 21),Z5176,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1974 37),(R Z6991 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z455,Z4414,Z455,Z455⟩,⟨(R u91 Z1388 91),Z5496,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z7254,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3333⟩,⟨⟨Z674,(R Z4576 u120 120),Z674,Z674⟩,⟨Z1535,(R (R Z6210 u46 46) u110 110),Z1535,Z1535⟩,⟨(R u116 Z2579 116),Z7694,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3644⟩,⟨⟨Z819,Z4919,Z819,Z819⟩,⟨Z1765,(R (R Z6833 u46 46) u110 110),Z1765,Z1765⟩,Z2827,Z4070⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4282,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1164 21),(R Z5218 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u72 Z2050 72),(R (R Z7025 u46 46) u110 110),(R u72 Z2050 72),(R u72 Z2050 72)⟩,Z3173⟩,⟨⟨Z512,(R Z4456 u120 120),Z512,Z512⟩,⟨(R u91 Z1423 91),Z5671,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2386,(R (R Z7347 u46 46) u110 110),Z2386,Z2386⟩,Z3432⟩,⟨⟨(R Z719 u110 110),Z4616,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1551,Z6552,Z1551,Z1551⟩,⟨(R u116 Z2630 116),(R (R Z7756 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3716⟩,⟨⟨Z918,Z5074,Z918,Z918⟩,⟨(R (R Z1843 u44 44) u52 52),Z6861,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2917 57),Z4114⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4324,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5326,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u108 Z2157 108),Z7085,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3234⟩,⟨⟨(R Z588 u44 44),Z4502,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1489,(R Z5784 u120 120),Z1489,Z1489⟩,⟨Z2430,Z7408,Z2430,Z2430⟩,Z3510⟩,⟨⟨Z760,Z4662,Z760,Z760⟩,⟨(R u91 Z1596 91),Z6721,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7806 u46 46) u110 110),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3823⟩,⟨⟨(R u91 Z979 91),Z5103,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z6907,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2949 57),Z4146⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4368,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1353,Z5472,Z1353,Z1353⟩,⟨(R u108 Z2253 108),Z7178,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3272⟩,⟨⟨Z621,Z4534,Z621,Z621⟩,⟨Z1510,Z5994,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z7522,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3578⟩,⟨⟨Z793,Z4698,Z793,Z793⟩,⟨(R u88 Z1646 88),Z6759,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2776 u38 38),Z3868⟩,⟨⟨(R u116 Z1030 116),Z5136,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1904 101),(R (R Z6940 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2981 121),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4252,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1132 88),(R Z5183 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1995 101),Z6996,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z475,Z4428,Z475,Z475⟩,⟨(R u27 Z1395 27),(R Z5503 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),Z7263,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3341⟩,⟨⟨Z682,Z4584,Z682,Z682⟩,⟨Z1539,(R (R Z6326 u46 46) u110 110),Z1539,Z1539⟩,⟨(R u116 Z2583 116),(R (R Z7720 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3663⟩,⟨⟨(R u72 Z823 72),(R Z5038 u120 120),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1788 u3 3) u33 33),Z6843,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z2850,Z4082⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),Z5276,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u57 Z2067 57),(R Z7030 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u91 Z541 91),Z4464,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z5710,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2395,Z7359,Z2395,Z2395⟩,Z3437⟩,⟨⟨(R Z723 u110 110),Z4624,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u27 Z1560 27),Z6570,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2677 116),(R Z7762 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3722⟩,⟨⟨(R Z930 u66 66),Z5086,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1848,(R (R Z6872 u46 46) u110 110),Z1848,Z1848⟩,(R u121 Z2930 121),Z4122⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4336,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5424,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2191 u44 44),(R Z7127 u128 128),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R Z3258 u128 128)⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R Z1498 u85 85),(R Z5812 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,(R (R Z7447 u46 46) u110 110),Z2434,Z2434⟩,Z3519⟩,⟨⟨Z766,Z4670,Z766,Z766⟩,⟨Z1616,Z6726,Z1616,Z1616⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3830⟩,⟨⟨Z989,Z5108,Z989,Z989⟩,⟨(R u101 Z1891 101),Z6917,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57),Z4156⟩⟩,⟨⟨⟨(R u72 Z392 72),Z4382,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1357,Z5478,Z1357,Z1357⟩,⟨(R u108 Z2257 108),(R Z7187 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3276⟩,⟨⟨(R Z642 u5 5),Z4542,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1516,(R (R Z6007 u46 46) u110 110),Z1516,Z1516⟩,⟨Z2537,Z7528,Z2537,Z2537⟩,Z3593⟩,⟨⟨Z806,(R Z4710 u120 120),Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6773 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2800 u120 120),Z3876⟩,⟨⟨(R u116 Z1035 116),Z5155,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1937 101),(R Z6945 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4264,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u88 Z1136 88),Z5190,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z2000 101),(R (R Z7003 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z497,Z4436,Z497,Z497⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R (R Z7281 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3378⟩,⟨⟨(R Z694 u46 46),Z4596,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1543,Z6366,Z1543,Z1543⟩,⟨Z2594,(R Z7732 u128 128),Z2594,Z2594⟩,Z3691⟩,⟨⟨(R u65 Z872 65),Z5059,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1814,(R (R Z6850 u46 46) u110 110),Z1814,Z1814⟩,(R Z2856 u120 120),Z4090⟩⟩,⟨⟨⟨Z141,Z4304,Z141,Z141⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5308 u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2112,Z7043,Z2112,Z2112⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u91 Z550 91),Z4472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z5737,Z1446,Z1446⟩,⟨Z2406,Z7368,Z2406,Z2406⟩,Z3456⟩,⟨⟨Z731,Z4638,Z731,Z731⟩,⟨(R u27 Z1571 27),(R (R Z6654 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2687 116),Z7773,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3757⟩,⟨⟨(R Z935 u66 66),Z5093,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u116 Z1854 116),(R Z6882 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2936 121),Z4130⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4348,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1324,Z5446,Z1324,Z1324⟩,⟨(R u108 Z2197 108),(R (R Z7139 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3263⟩,⟨⟨(R u108 Z604 108),Z4518,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1502,(R Z5848 u120 120),Z1502,Z1502⟩,⟨Z2445,Z7463,Z2445,Z2445⟩,Z3564⟩,⟨⟨Z774,Z4682,Z774,Z774⟩,⟨(R Z1628 u24 24),Z6733,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u101 Z2738 101),Z3854⟩,⟨⟨(R Z1013 u52 52),Z5114,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1895 101),(R (R Z6926 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2973 121),Z4166⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z4394,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1379 91),Z5482,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),Z7205,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3280⟩,⟨⟨Z665,Z4550,Z665,Z665⟩,⟨Z1524,Z6066,Z1524,Z1524⟩,⟨Z2560,(R (R Z7540 u46 46) u110 110),Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u72 Z811 72),(R Z4718 u120 120),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1726,(R (R Z6787 u46 46) u110 110),Z1726,Z1726⟩,Z2804,Z3881⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5163,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 Z1959 37),Z6951,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1102 21),Z5171,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1971 37),Z6982,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u65 Z441 65),(R Z4408 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),(R Z5490 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),(R (R Z7242 u46 46) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3318⟩,⟨⟨Z671,Z4564,Z671,Z671⟩,⟨Z1532,Z6084,Z1532,Z1532⟩,⟨(R u116 Z2571 116),(R Z7565 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3632⟩,⟨⟨Z816,Z4728,Z816,Z816⟩,⟨(R Z1761 u66 66),Z6804,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2815,Z4062⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4276,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1146 u85 85),Z5214,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7014,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3155⟩,⟨⟨(R Z509 u66 66),Z4448,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1404 27),Z5571,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z7310,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3388⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨Z1548,Z6540,Z1548,Z1548⟩,⟨(R u116 Z2624 116),Z7745,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3710⟩,⟨⟨Z898,Z5071,Z898,Z898⟩,⟨Z1822,(R (R Z6857 u46 46) u110 110),Z1822,Z1822⟩,Z2873,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4318,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5323 u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2142 u46 46),Z7071,(R Z2142 u46 46),(R Z2142 u46 46)⟩,Z3211⟩,⟨⟨Z565,Z4490,Z565,Z565⟩,⟨Z1470,Z5773,Z1470,Z1470⟩,⟨Z2427,(R Z7396 u128 128),Z2427,Z2427⟩,Z3472⟩,⟨⟨Z751,Z4652,Z751,Z751⟩,⟨(R u91 Z1590 91),Z6714,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7796 u128 128),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3810⟩,⟨⟨(R u91 Z971 91),Z5099,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1860 116),(R (R Z6895 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2946,Z4140⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4362,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1331,Z5453,Z1331,Z1331⟩,⟨Z2222,(R (R (R Z7162 u46 46) u110 110) u128 128),Z2222,Z2222⟩,Z3269⟩,⟨⟨(R u108 Z611 108),Z4528,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7516 u46 46) u110 110),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3572⟩,⟨⟨Z781,Z4692,Z781,Z781⟩,⟨(R u88 Z1640 88),Z6749,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2768,Z3862⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),Z5132,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1901 101),Z6936,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121),(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5177,Z1113,Z1113⟩,⟨(R u101 Z1985 101),Z6992,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3105⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u91 Z1389 91),Z5497,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),Z7255,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3335⟩,⟨⟨Z676,Z4578,Z676,Z676⟩,⟨Z1536,Z6238,Z1536,Z1536⟩,⟨(R u116 Z2580 116),Z7695,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3645⟩,⟨⟨(R u72 Z820 72),(R Z4962 u120 120),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1770,Z6839,Z1770,Z1770⟩,Z2829,Z4072⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4286,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),Z5219,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u72 Z2055 72),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z3180⟩,⟨⟨(R u27 Z518 27),Z4458,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R Z5689 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z7352 u128 128),Z2388,Z2388⟩,Z3433⟩,⟨⟨(R Z720 u110 110),Z4618,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1553,Z6558,Z1553,Z1553⟩,⟨Z2646,(R (R Z7757 u46 46) u110 110),Z2646,Z2646⟩,Z3718⟩,⟨⟨Z920,Z5076,Z920,Z920⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6862 u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2924 57),Z4116⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4326,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5361,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2158 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3251⟩,⟨⟨(R Z589 u44 44),Z4504,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1494 u85 85),(R Z5785 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2431,(R Z7410 u128 128),Z2431,Z2431⟩,Z3512⟩,⟨⟨Z761,Z4664,Z761,Z761⟩,⟨(R u91 Z1597 91),Z6722,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R (R Z7807 u46 46) u110 110) u128 128),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3824⟩,⟨⟨(R u91 Z980 91),Z5105,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6911 u46 46) u110 110),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z2950 57),Z4148⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z4370,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1354,Z5473,Z1354,Z1354⟩,⟨(R u108 Z2254 108),Z7180,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3273⟩,⟨⟨Z628,Z4536,Z628,Z628⟩,⟨Z1511,Z5998,Z1511,Z1511⟩,⟨(R u121 Z2519 121),Z7523,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3579⟩,⟨⟨Z796,Z4704,Z796,Z796⟩,⟨(R u88 Z1649 88),(R Z6763 u128 128),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2777 u38 38),Z3873⟩,⟨⟨(R u116 Z1031 116),Z5137,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1932 101),Z6941,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2982 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4256,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u88 Z1133 88),(R Z5187 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1996 101),Z6998,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z478,Z4430,Z478,Z478⟩,⟨(R u27 Z1396 27),(R Z5504 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2274 108),(R (R Z7266 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3372⟩,⟨⟨Z683,Z4586,Z683,Z683⟩,⟨Z1540,(R (R Z6328 u46 46) u110 110),Z1540,Z1540⟩,⟨Z2585,(R (R (R Z7722 u46 46) u110 110) u128 128),Z2585,Z2585⟩,Z3670⟩,⟨⟨Z826,Z5041,Z826,Z826⟩,⟨Z1811,Z6845,Z1811,Z1811⟩,(R Z2853 u120 120),Z4084⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4298 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),(R Z5294 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2076 57),Z7034,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3184 u46 46)⟩,⟨⟨(R u91 Z544 91),Z4466,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z5734 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z7360,Z2401,Z2401⟩,Z3439⟩,⟨⟨Z724,Z4626,Z724,Z724⟩,⟨(R u27 Z1564 27),(R (R Z6580 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2681 116),Z7766,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3724⟩,⟨⟨(R Z932 u66 66),Z5088,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u108 Z1849 108),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2931 121),Z4124⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4342,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5428,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z7128,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u108 Z595 108),Z4512,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1499 u85 85),(R Z5819 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,Z7448,Z2435,Z2435⟩,Z3536⟩,⟨⟨Z771,Z4672,Z771,Z771⟩,⟨Z1622,Z6729,Z1622,Z1622⟩,⟨(R u101 Z2729 101),(R (R Z7840 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3833⟩,⟨⟨(R Z1010 u24 24),Z5110,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1892 101),Z6918,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2954 57),Z4158⟩⟩,⟨⟨⟨(R u88 (R u72 Z393 72) 88),Z4384,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R u108 Z2258 108),Z7192,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3277⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1518,(R (R Z6008 u46 46) u110 110),Z1518,Z1518⟩,⟨Z2541,Z7529,Z2541,Z2541⟩,Z3595⟩,⟨⟨Z807,(R Z4712 u120 120),Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6774,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2801 u120 120),Z3878⟩,⟨⟨(R u21 Z1044 21),Z5156,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1938 101),Z6948,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4266,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u88 Z1137 88),Z5191,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2011,Z7006,Z2011,Z2011⟩,(R u121 Z3142 121)⟩,⟨⟨Z501,Z4438,Z501,Z501⟩,⟨(R u27 Z1400 27),Z5508,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z7291 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3382⟩,⟨⟨Z698,Z4598,Z698,Z698⟩,⟨Z1544,Z6370,Z1544,Z1544⟩,⟨(R Z2616 u52 52),(R (R Z7735 u46 46) u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3694⟩,⟨⟨(R Z878 u85 85),Z5065,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1815,Z6851,Z1815,Z1815⟩,(R Z2857 u120 120),Z4094⟩⟩,⟨⟨⟨Z161,Z4306,Z161,Z161⟩,⟨(R u88 Z1232 88),Z5312,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2117,(R (R Z7047 u46 46) u110 110),Z2117,Z2117⟩,(R Z3206 u128 128)⟩,⟨⟨(R u91 Z554 91),Z4476,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z5748 u120 120),Z1447,Z1447⟩,⟨Z2407,(R (R Z7371 u46 46) u110 110),Z2407,Z2407⟩,Z3462⟩,⟨⟨Z733,Z4642,Z733,Z733⟩,⟨(R u91 Z1580 91),(R (R Z6662 u46 46) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R Z7775 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3763⟩,⟨⟨Z936,Z5094,Z936,Z936⟩,⟨(R u108 Z1855 108),Z6886,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2939 121),Z4132⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4354 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1327,Z5448,Z1327,Z1327⟩,⟨(R u108 Z2198 108),(R (R Z7146 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3265⟩,⟨⟨(R u108 Z606 108),Z4520,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,(R Z5849 u120 120),Z1503,Z1503⟩,⟨Z2455,(R (R Z7474 u46 46) u110 110),Z2455,Z2455⟩,Z3566⟩,⟨⟨Z775,Z4684,Z775,Z775⟩,⟨Z1629,Z6738,Z1629,Z1629⟩,(R u101 Z2740 101),Z3858⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5117,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1896 101),Z6927,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2974 121),Z4168⟩⟩,⟨⟨⟨(R u88 (R u72 Z399 72) 88),Z4396,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1380 91),Z5485,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),Z7207,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3281⟩,⟨⟨Z666,Z4552,Z666,Z666⟩,⟨Z1527,(R (R Z6077 u46 46) u110 110),Z1527,Z1527⟩,⟨(R Z2562 u52 52),(R (R Z7552 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3614⟩,⟨⟨(R u72 Z812 72),(R Z4720 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6796,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R Z2805 u120 120),Z3882⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5165,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 Z1960 37),(R (R Z6953 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1103 21),(R Z5174 u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1972 37),(R (R Z6986 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u65 Z443 65),Z4410,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z5491,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),Z7248,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3320⟩,⟨⟨Z672,Z4566,Z672,Z672⟩,⟨Z1533,(R (R Z6146 u46 46) u110 110),Z1533,Z1533⟩,⟨Z2574,Z7688,Z2574,Z2574⟩,Z3635⟩,⟨⟨(R u72 Z817 72),Z4730,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1762 u66 66),Z6829,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2819,Z4064⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4278,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7022 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3158⟩,⟨⟨(R Z510 u66 66),Z4450,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1421 91),(R Z5582 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R Z7319 u128 128),Z2382,Z2382⟩,Z3390⟩,⟨⟨Z709,Z4612,Z709,Z709⟩,⟨Z1549,(R (R Z6546 u46 46) u110 110),Z1549,Z1549⟩,⟨(R u116 Z2626 116),Z7746,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3713⟩,⟨⟨Z901,Z5072,Z901,Z901⟩,⟨Z1825,Z6858,Z1825,Z1825⟩,(R (R Z2881 u24 24) u52 52),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4320,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5324,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u108 Z2145 108),Z7072,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3219⟩,⟨⟨Z576,(R Z4498 u120 120),Z576,Z576⟩,⟨Z1477,Z5778,Z1477,Z1477⟩,⟨Z2428,Z7401,Z2428,Z2428⟩,Z3508⟩,⟨⟨Z753,(R Z4658 u120 120),Z753,Z753⟩,⟨(R u91 Z1591 91),Z6715,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7803 u46 46) u110 110),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3811⟩,⟨⟨(R u91 Z973 91),Z5100,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6896,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2947 57),Z4142⟩⟩,⟨⟨⟨Z352,Z4364,Z352,Z352⟩,⟨Z1344,Z5467,Z1344,Z1344⟩,⟨(R u108 Z2250 108),Z7173,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3270⟩,⟨⟨Z612,Z4530,Z612,Z612⟩,⟨Z1508,Z5990,Z1508,Z1508⟩,⟨Z2488,Z7519,Z2488,Z2488⟩,Z3574⟩,⟨⟨Z783,(R Z4694 u120 120),Z783,Z783⟩,⟨(R u88 Z1643 88),Z6754,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2771,Z3863⟩,⟨⟨(R u88 Z1027 88),(R Z5134 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1902 101),Z6937,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2979 121),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5180,Z1114,Z1114⟩,⟨(R u101 Z1986 101),Z6993,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z471,Z4418,Z471,Z471⟩,⟨(R u91 Z1390 91),Z5500,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),(R Z7256 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3337⟩,⟨⟨Z677,Z4580,Z677,Z677⟩,⟨Z1537,(R (R Z6270 u46 46) u110 110),Z1537,Z1537⟩,⟨(R u116 Z2581 116),(R (R Z7706 u46 46) u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3658⟩,⟨⟨(R u72 Z821 72),(R Z4998 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1773,Z6840,Z1773,Z1773⟩,Z2830,Z4078⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4288,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1181 88),Z5221,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2058 u120 120),Z7028,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u27 Z522 27),Z4460,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z5690,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,(R (R Z7356 u46 46) u110 110),Z2389,Z2389⟩,Z3434⟩,⟨⟨(R Z721 u110 110),Z4620,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1554 27),Z6562,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2675 116),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3719⟩,⟨⟨Z924,Z5078,Z924,Z924⟩,⟨(R u108 Z1846 108),(R (R Z6869 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2926 57),Z4118⟩⟩,⟨⟨⟨Z247,Z4328,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5381,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u110 110),Z7118,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3252⟩,⟨⟨(R Z590 u44 44),Z4506,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1495 u85 85),Z5788,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2432,(R (R Z7438 u46 46) u110 110),Z2432,Z2432⟩,Z3514⟩,⟨⟨Z763,Z4666,Z763,Z763⟩,⟨(R u91 Z1598 91),Z6723,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R (R Z7834 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3825⟩,⟨⟨(R u91 Z982 91),Z5106,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z6912,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2951 57),Z4150⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z4378,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1355,Z5474,Z1355,Z1355⟩,⟨(R u108 Z2255 108),(R (R Z7182 u46 46) u110 110),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3274⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4538 u120 120),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1513,(R (R Z6005 u46 46) u110 110),Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R (R Z7525 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3589⟩,⟨⟨(R Z799 u8 8),Z4706,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1655 u128 128),Z6769,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2778 u38 38),Z3874⟩,⟨⟨(R u116 (R u88 Z1033 88) 116),(R Z5153 u120 120),(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1934 101),Z6943,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4258,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u88 Z1134 88),(R Z5188 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1997 101),Z6999,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z482 u9 9),Z4432,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u27 Z1397 27),(R Z5505 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),Z7267,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3373⟩,⟨⟨Z685,Z4588,Z685,Z685⟩,⟨Z1541,Z6362,Z1541,Z1541⟩,⟨Z2586,(R Z7726 u128 128),Z2586,Z2586⟩,Z3689⟩,⟨⟨(R u65 Z859 65),(R Z5052 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,Z6846,Z1812,Z1812⟩,(R Z2854 u120 120),Z4086⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4300 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),Z5297,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2093 121),(R Z7035 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3193⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z5735,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z7364 u46 46) u110 110),Z2403,Z2403⟩,Z3441⟩,⟨⟨Z726,(R Z4634 u120 120),Z726,Z726⟩,⟨(R u27 Z1565 27),(R (R Z6606 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2682 116),(R (R Z7770 u46 46) u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3750⟩,⟨⟨(R Z933 u66 66),Z5090,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6877 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2933 121),Z4126⟩⟩,⟨⟨⟨Z300,Z4344,Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5429,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z7131 u46 46) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u108 Z598 108),Z4514,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1500,(R Z5843 u120 120),Z1500,Z1500⟩,⟨Z2443,(R (R Z7455 u46 46) u110 110),Z2443,Z2443⟩,Z3539⟩,⟨⟨Z772,(R Z4678 u120 120),Z772,Z772⟩,⟨Z1625,(R Z6730 u128 128),Z1625,Z1625⟩,⟨(R u101 Z2732 101),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3835⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z5112,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1893 101),Z6922,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2955 57),Z4162⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z4386,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1365 27),Z5480,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),(R (R Z7196 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3278⟩,⟨⟨Z656,Z4546,Z656,Z656⟩,⟨Z1519,Z6018,Z1519,Z1519⟩,⟨Z2547,(R Z7530 u128 128),Z2547,Z2547⟩,Z3596⟩,⟨⟨(R u72 Z808 72),(R Z4714 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6782,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2802 u120 120),Z3879⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5161 u120 120),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1941 101),Z6949,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4270,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1138,Z5192,Z1138,Z1138⟩,⟨Z2028,Z7007,Z2028,Z2028⟩,(R u121 Z3143 121)⟩,⟨⟨Z504,Z4442,Z504,Z504⟩,⟨(R u27 Z1401 27),Z5550,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R Z7292 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3384⟩,⟨⟨Z700,Z4600,Z700,Z700⟩,⟨Z1545,(R (R Z6380 u46 46) u110 110),Z1545,Z1545⟩,⟨(R Z2619 u52 52),Z7736,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3696⟩,⟨⟨Z883,Z5066,Z883,Z883⟩,⟨Z1817,Z6853,Z1817,Z1817⟩,Z2861,Z4096⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4308,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5315,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z7052 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4482,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z5760,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2414,(R (R Z7383 u46 46) u110 110),Z2414,Z2414⟩,Z3463⟩,⟨⟨Z735,Z4644,Z735,Z735⟩,⟨(R u91 Z1584 91),(R (R Z6668 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2689 116),(R (R Z7782 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3775⟩,⟨⟨(R u27 Z941 27),Z5095,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1856 116),Z6887,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2940 121),Z4134⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z4356 u120 120),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1328,(R Z5450 u120 120),Z1328,Z1328⟩,⟨(R u108 Z2201 108),(R (R Z7158 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3266⟩,⟨⟨(R u108 Z607 108),Z4522,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,Z5850,Z1504,Z1504⟩,⟨(R u108 Z2466 108),(R (R Z7476 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3568⟩,⟨⟨Z776,Z4686,Z776,Z776⟩,⟨(R Z1631 u24 24),Z6740,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2753,Z3859⟩,⟨⟨Z1018,Z5128,Z1018,Z1018⟩,⟨(R u101 Z1897 101),(R Z6931 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2975 121),Z4170⟩⟩,⟨⟨⟨(R u72 Z401 72),Z4398,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1381 91),Z5486,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),(R (R Z7209 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3282⟩,⟨⟨Z668,Z4554,Z668,Z668⟩,⟨Z1529,(R (R Z6078 u46 46) u110 110),Z1529,Z1529⟩,⟨(R Z2563 u52 52),(R (R Z7554 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3615⟩,⟨⟨Z813,Z4722,Z813,Z813⟩,⟨Z1755,(R (R Z6800 u46 46) u110 110),Z1755,Z1755⟩,Z2806,Z4050⟩,⟨⟨Z1095,(R Z5168 u120 120),Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z6954,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3052,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23852 ok23852)
