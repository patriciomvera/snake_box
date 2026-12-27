import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s34056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 6644080675) (lf 806229004821676040) (lf 6644080675) (lf 6644080675)) (node (lf 114912455614601) (lf 999877191192526862) (lf 114912455614601) (lf 114912455614601)) (lf 925807)) (node (node (lf 9740205152083657170948) (lf 92369177608216) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 385039) (lf 738678303241830432) (lf 385039) (lf 385039)) (node (lf 1080987069898653896) (lf 8781532969282489057306) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 17114816731)) (node (node (lf 5838725143) (lf 109964048269376) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 108860242059334) (lf 3825639465) (lf 3825639465)) (node (lf 8389353501) (lf 7674737350748855124028) (lf 8389353501) (lf 8389353501)) (lf 3293449)) (node (node (lf 12684861595) (lf 9298023796645367906344) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 882780302345797640) (lf 12819325103) (lf 12819325103)) (lf 16443547813) (lf 3195197))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 1112503466297262088) (lf 95119098552453) (lf 95119098552453)) (node (lf 745539) (lf 7231862348601457147924) (lf 745539) (lf 745539)) (lf 2023651)) (node (node (lf 43432789794823) (lf 123155772080156) (lf 43432789794823) (lf 43432789794823)) (node (lf 7583834159) (lf 999897534305124384) (lf 7583834159) (lf 7583834159)) (node (lf 14295916693) (lf 8781388857392947822624) (lf 14295916693) (lf 14295916693)) (lf 16980590780)) (node (node (lf 10330428900450345598984) (lf 138553498501216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8254890043) (lf 7674485120582419595272) (lf 8254890043) (lf 8254890043)) (node (lf 69825364353055) (lf 8781650085962545086532) (lf 69825364353055) (lf 69825364353055)) (lf 3522841)) (node (node (lf 52228882915343) (lf 1135006073687605300) (lf 52228882915343) (lf 52228882915343)) (node (lf 869299194305118368) (lf 7305577264003856629774) (lf 869299194305118368) (lf 869299194305118368)) (lf 9076870067985174806694) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3178881) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 891811142040076302) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 882786899415564308) (lf 5436465223) (lf 5436465223)) (lf 16980582645)) (node (node (lf 5570256915) (lf 105564391079976) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 1071955128611618852) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150809) (lf 891800695740088352) (lf 14430150809) (lf 14430150809)) (lf 9408965512754617893054)) (node (node (lf 12416393353) (lf 9297942723055982067736) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696767516) (lf 6936669400828223897608) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 6510338081) (lf 3227941)) (node (node (lf 122608365592731) (lf 9372026949020989390894) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953868501719538221060) (lf 7231844330904412749838) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1117019166727536808) (lf 3227987))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 936830094340128788) (lf 11342766217) (lf 11342766217)) (node (lf 13893165199) (lf 8191075029336124031002) (lf 13893165199) (lf 13893165199)) (lf 2039929)) (node (node (lf 83418980840616371656237074) (lf 125356003328046) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123072213014) (lf 936856486645727300) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 778331) (lf 882795695508586532) (lf 778331) (lf 778331)) (lf 116061638510494949099438144)) (node (node (lf 1286173) (lf 8855193846986918133790) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 7231862342004387381256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504023779) (lf 3309873)) (node (node (lf 10625756967207516209176) (lf 9372026958916594040896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7896134315035445444742) (lf 8191201123528620867598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503521126143398363182) (lf 3293535)))) (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 806234502379896840) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 7305604288900155785236) (lf 14027399365) (lf 14027399365)) (lf 8657969233)) (node (node (lf 900803497552822404) (lf 116558433779736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 846775146974248992) (lf 7449468943) (lf 7449468943)) (node (lf 102157552558725185994768402) (lf 8781541976481743814682) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 136352327729216) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1071971072536854608) (lf 8120705081) (lf 8120705081)) (node (lf 8389304349) (lf 8781587031169715273788) (lf 8389304349) (lf 8389304349)) (lf 3244303)) (node (node (lf 12684861589) (lf 9150593959243499175976) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 891787501600555016) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3350935))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1071955126732570632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794253) (lf 8781388850795878055956) (lf 1794253) (lf 1794253)) (lf 1859763)) (node (node (lf 1216014783430647814) (lf 11544018974) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 167133284139054) (lf 98417029152800) (lf 167133284139054) (lf 167133284139054)) (node (lf 1098995421161226388) (lf 7674692299359418548256) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023726687)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 5682263782215928414216) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 8781587036667273412678) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 88521357615247) (lf 7084360467899201519662) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115490054304) (lf 666610818766503950) (lf 106115490054304) (lf 106115490054304)) (lf 16712081639) (lf 3162443))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 999897533097164814) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 891794098670321684) (lf 6375989319) (lf 6375989319)) (lf 16443547829)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1112497972228702268) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 8781650066171335786528) (lf 16711868569) (lf 16711868569)) (lf 70927023841345)) (node (node (lf 50029859676187) (lf 8855193845887406506012) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399665325) (lf 8191047997842755108872) (lf 103916399665325) (lf 103916399665325)) (lf 8657838161) (lf 3375401)) (node (node (lf 8191075032088930599054) (lf 9371810779537410097204) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 8781370833098833657870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16846282987) (lf 3473751))) (node (node (node (lf 11208351879) (lf 1026927929504596020) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 98416223846420) (lf 12416524425) (lf 12416524425)) (node (lf 1712209) (lf 7305649328194964455450) (lf 1712209) (lf 1712209)) (lf 2039993)) (node (node (lf 99516339658901) (lf 138550143057966) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 1071964475467087940) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 891802894763343908) (lf 6376087579) (lf 6376087579)) (lf 3227907)) (node (node (lf 33537051025429) (lf 7084333443002902364200) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808193998979228) (lf 8781388844198808289288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8634112179769926238370) (lf 3473717)) (node (node (lf 106113677893785) (lf 8855401035659521736776) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 7674728318260832927758) (lf 1646665) (lf 1646665)) (lf 132507192058031) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3260783) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 882803942382665736) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 6051252713483388846100) (lf 13490495625) (lf 13490495625)) (lf 16175194321)) (node (node (lf 900812294652502148) (lf 86871887822876) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465350049934) (lf 1112496870838009888) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 936833393478991898) (lf 14430134419) (lf 14430134419)) (lf 1056893)) (node (node (lf 7895918115861830975622) (lf 131954818023496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 130853897240686) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846086340636) (lf 1071960073998024764) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3178773)) (node (node (lf 18144022454287) (lf 9298239969427482083368) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592289) (lf 8781650052977196253192) (lf 4362592289) (lf 4362592289)) (lf 13208400238163494748198) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1112477078420455438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 7674692292762348781588) (lf 1925327) (lf 1925327)) (lf 8121131109)) (node (node (lf 95668115988614) (lf 109961766567966) (lf 95668115988614) (lf 95668115988614)) (node (lf 483379) (lf 891811143516471332) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 7305793446681575456800) (lf 14430134471) (lf 14430134471)) (lf 115457101795695841518534718)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450842) (lf 7231790284410349322248) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265145767599913156766) (lf 1071965571556163654) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522847)) (node (node (lf 122606352326807) (lf 9150422825756193669166) (lf 122606352326807) (lf 122606352326807)) (node (lf 680003) (lf 7231817309306648477710) (lf 680003) (lf 680003)) (lf 16175112393) (lf 3293515))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 135799216537614) (lf 2751782921) (lf 2751782921)) (node (lf 6375989263) (lf 8781650059574266019860) (lf 6375989263) (lf 6375989263)) (lf 991351)) (node (node (lf 46730922074131) (lf 12483657786) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460773) (lf 1112503469786923068) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 7305757420083579682852) (lf 14295834777) (lf 14295834777)) (lf 70927023743041)) (node (node (lf 10404369013426501148690) (lf 954857689472204828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139101174472885) (lf 6936696422425988169736) (lf 139101174472885) (lf 139101174472885)) (lf 12987084341976450596896) (lf 3195179)) (node (node (lf 8191210140077751713934) (lf 8265042170506912530496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 7305649321597894688782) (lf 1630279) (lf 1630279)) (lf 24428544100) (lf 3195229))) (node (node (node (lf 7305658333200028598407) (lf 1035935129564659776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 19998818338) (lf 882803943590625306) (lf 19998818338) (lf 19998818338)) (node (lf 1513271053890756686) (lf 738675009874329626) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 131953475846196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564839) (lf 135802840416324) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 8781650068370359042084) (lf 16846151899) (lf 16846151899)) (lf 3326211)) (node (node (lf 2214830101) (lf 7084360464600666636328) (lf 2214830101) (lf 2214830101)) (node (lf 4228341807) (lf 7674692286165279014920) (lf 4228341807) (lf 4228341807)) (lf 7852564549) (lf 3408183)) (node (node (lf 864779649745649816) (lf 9372026976508780085344) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 44535120437257) (lf 7674737325460087685134) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 891811141637423112) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027399305) (lf 7674566191972782178324) (lf 14027399305) (lf 14027399305)) (lf 2007267)) (node (node (lf 13691617412) (lf 102265050841116) (lf 13691617412) (lf 13691617412)) (node (lf 1071961176664227982) (lf 936847139521822752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 7231862355198526914592) (lf 7852433477) (lf 7852433477)) (lf 1024061)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416524441) (lf 6051171642093026263048) (lf 12416524441) (lf 12416524441)) (node (lf 53332689936415) (lf 891820486949388356) (lf 53332689936415) (lf 53332689936415)) (lf 3293461)) (node (node (lf 34636831121423) (lf 954858790057574446) (lf 34636831121423) (lf 34636831121423)) (node (lf 8657575969) (lf 5903624714399380570126) (lf 8657575969) (lf 8657575969)) (lf 16040911047) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 882783596854009870) (lf 6912598055) (lf 6912598055)) (node (lf 14027432133) (lf 7305793440084505690132) (lf 14027432133) (lf 14027432133)) (lf 8389566517)) (node (node (lf 927837191354310790) (lf 138549069316126) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532083) (lf 936838890433151012) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 882793496485330976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148555360443678942)) (node (node (lf 12416393365) (lf 7379400274593406222360) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 8781316786604770230280) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 1071978765695696990) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277089)) (node (node (lf 87421577519247) (lf 7822320302841473335342) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 8781343811501069385742) (lf 1728707) (lf 1728707)) (lf 16712081577) (lf 3244369))) (node (node (node (lf 1543626759) (lf 15302418532) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 882803943187972116) (lf 3825541129) (lf 3825541129)) (node (lf 16040730831) (lf 6936696432321592819738) (lf 16040730831) (lf 16040730831)) (lf 2040055)) (node (node (lf 46731190542357) (lf 102266258800686) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 103362683920444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008923978503880856) (lf 7305793448880598712356) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889525313)) (node (node (lf 981871590655615122) (lf 7379562406379015110684) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996946589) (lf 8191075019440519381000) (lf 103915996946589) (lf 103915996946589)) (lf 15101206689) (lf 3326251)) (node (node (lf 10625612834976808796184) (lf 9298167925027583557696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 98530627489893313900199942) (lf 738668412804562958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 3342685))) (node (node (node (lf 9740061028098481635332) (lf 1026930679290298440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12617883812) (lf 936833392875012122) (lf 12617883812) (lf 12617883812)) (node (lf 1008921229322191048) (lf 846761400931418138) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023591) (lf 1112511167039520838) (lf 2023591) (lf 2023591)) (node (lf 1126021967331868826) (lf 7674728343549600366652) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178761)) (node (node (lf 10805813403) (lf 8855274917277769089064) (lf 10805813403) (lf 10805813403)) (node (lf 12953575611) (lf 7305793433487435923464) (lf 12953575611) (lf 12953575611)) (lf 15369789637) (lf 3391803)) (node (node (lf 1008911880453079192) (lf 9372081032898448162936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512069) (lf 8191291195521168441358) (lf 13490512069) (lf 13490512069)) (lf 9372022478413690945710) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 319523) (lf 720650710592782344) (lf 319523) (lf 319523)) (node (lf 1646791) (lf 1071934785230585870) (lf 1646791) (lf 1646791)) (lf 70926084202577)) (node (node (lf 92919001325703) (lf 11543969816) (lf 92919001325703) (lf 92919001325703)) (node (lf 909359) (lf 806234503990509600) (lf 909359) (lf 909359)) (node (lf 5839167571) (lf 882790197950447642) (lf 5839167571) (lf 5839167571)) (lf 17114816699)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 135802974634054) (lf 3825639449) (lf 3825639449)) (node (lf 8389402709) (lf 8191246184813662093372) (lf 8389402709) (lf 8389402709)) (lf 3326217)) (node (node (lf 10805813397) (lf 9371810772940340330536) (lf 10805813397) (lf 10805813397)) (node (lf 12819325087) (lf 7674737322161552801800) (lf 12819325087) (lf 12819325087)) (lf 15369543845) (lf 3277117))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 999873890375589896) (lf 125905692598437) (lf 125905692598437)) (node (lf 181425459019842) (lf 7305649324896429572116) (lf 181425459019842) (lf 181425459019842)) (lf 2056403)) (node (node (lf 43433863667727) (lf 131951865233436) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583834153) (lf 1112511164489383968) (lf 7583834153) (lf 7583834153)) (node (lf 16443416773) (lf 738678308409212960) (lf 16443416773) (lf 16443416773)) (lf 139105000128700)) (node (node (lf 88520954929301) (lf 126459138850916) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341787) (lf 8190993954647226564616) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664186958) (lf 999906878006476868) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395)) (node (node (lf 86441664369572614550798358) (lf 1135012670757371968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 7674512145478718750734) (lf 106115624304824) (lf 106115624304824)) (lf 16175128805) (lf 3227975))) (node (node (node (lf 1220741) (lf 3211649) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 1112497969141694478) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 7674737328758622568468) (lf 6376005711) (lf 6376005711)) (lf 16980549845)) (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 98417297588260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950551) (lf 8191291205416773091360) (lf 16711950551) (lf 16711950551)) (lf 70927023841401)) (node (node (lf 6789122479188201341064) (lf 9298023787849274884120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11658900736126696718364) (lf 7231817306008113594376) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 70925010329681) (lf 3260709)) (node (node (lf 122606218043535) (lf 9298276001523035996206) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 7305631307199385174030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1117024664419893416) (lf 3359063))) (node (node (node (lf 11208302727) (lf 878288799225069596) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1112503467102568468) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 8781370839695903424538) (lf 16040845519) (lf 16040845519)) (lf 13872528070710259515448)) (node (node (lf 83418980840616371454885892) (lf 126455514972206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 1112503470323793988) (lf 1515699) (lf 1515699)) (node (lf 745555) (lf 7674737337554715590692) (lf 745555) (lf 745555)) (lf 116061638501487749844697152)) (node (node (lf 18143888236565) (lf 783720903766032414) (lf 18143888236565) (lf 18143888236565)) (node (lf 9298023808194401697948) (lf 7305649318299359805448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15772459235) (lf 3326257)) (node (node (lf 88521357631641) (lf 9298276011418640646208) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486430125394151096454) (lf 8781496933888400261134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584177088541343790) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (node (lf 1017911383462019235) (lf 1112479277041090568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399365) (lf 7674539170375017906196) (lf 14027399365) (lf 14027399365)) (lf 1056881)) (node (node (lf 900812293645844612) (lf 123155503644696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61027123585039) (lf 882793492458659872) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150867) (lf 891797397205205018) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 14429642899) (lf 138551351017536) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 114361222824016) (lf 3825541145) (lf 3825541145)) (node (lf 1567320846489043028) (lf 936852085176664124) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3260687)) (node (node (lf 846764701413228692) (lf 9298167911833444024360) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114325151) (lf 8191291192222633558024) (lf 17114325151) (lf 17114325151)) (lf 61029808365639) (lf 3375425))) (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855906) (lf 1112519958971924488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925325) (lf 738671711339446292) (lf 1925325) (lf 1925325)) (lf 1728691)) (node (node (lf 1216014783430770703) (lf 95668115193886) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369155863667130408) (lf 135800424497184) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1761367) (lf 8191201133424225517600) (lf 1761367) (lf 1761367)) (lf 69827243532351)) (node (node (lf 10805780631) (lf 138553901154406) (lf 10805780631) (lf 10805780631)) (node (lf 138001394393243) (lf 5903624711100845686792) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 936857582734803014) (lf 123710025162911) (lf 123710025162911)) (lf 3293467)) (node (node (lf 105014166282395) (lf 9150395804158429397038) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 5903651735997144842254) (lf 1597507) (lf 1597507)) (lf 16175128777) (lf 3195211))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1071955127135223822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 8191291198819703324692) (lf 7449731143) (lf 7449731143)) (lf 16443416757)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 936852081955274803) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239497) (lf 999887086797176864) (lf 15101239497) (lf 15101239497)) (lf 70927023808625)) (node (node (lf 10404368998033204142098) (lf 783720903631814684) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021021) (lf 8781343808202534502408) (lf 139100906021021) (lf 139100906021021)) (lf 6510223393) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 9298239976024551850036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 720654014295048206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 137454927306978) (lf 3490135))) (node (node (node (lf 13355835527) (lf 900827140743299136) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 806232304564568090) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12396716473473078771784) (lf 7674584209669826576410) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2056315)) (node (node (lf 99516071190661) (lf 139649654702126) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 1071964471440556100) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 8191291207615796346916) (lf 6107586587) (lf 6107586587)) (lf 3260675)) (node (node (lf 1946378261) (lf 9150368779262130241576) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 738665114269679624) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3506485)) (node (node (lf 123705863938201) (lf 8486511190180933402696) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453701) (lf 8191237152325639897102) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 10773132748219717271556) (lf 882780301741817864) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490495625) (lf 6936696429023057936404) (lf 13490495625) (lf 13490495625)) (lf 16175186128)) (node (node (lf 13758734493) (lf 92369446043676) (lf 13758734493) (lf 13758734493)) (node (lf 130854635823270) (lf 891800691847618592) (lf 130854635823270) (lf 130854635823270)) (node (lf 8043744303020015894674) (lf 8781650062872800903194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8658067517)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 5460875831733246869512) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846488993820) (lf 7674737355146901635140) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3195157)) (node (node (lf 52229017165851) (lf 9372026945722454507560) (lf 52229017165851) (lf 52229017165851)) (node (lf 8657575999) (lf 999873892657643528) (lf 8657575999) (lf 8657575999)) (lf 13208400242012120989734) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 806234502782550030) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 8191201126827155750932) (lf 1794243) (lf 1794243)) (lf 8121131093)) (node (node (lf 113260302033030) (lf 123155906297886) (lf 113260302033030) (lf 113260302033030)) (node (lf 417827) (lf 1112497970618089508) (lf 417827) (lf 417827)) (node (lf 14967038151) (lf 7674728328156437577760) (lf 14967038151) (lf 14967038151)) (lf 140204578824415)) (node (node (lf 10805780629) (lf 139654620758136) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 7305577260705321746440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194654) (lf 8781650092559614853200) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178785)) (node (node (lf 105014166282383) (lf 9297996778346138517550) (lf 105014166282383) (lf 105014166282383)) (node (lf 811075) (lf 7305604285601620901902) (lf 811075) (lf 811075)) (lf 16175112361) (lf 3342667))) (node (node (node (lf 1543577607) (lf 13087752250) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 806232304161914900) (lf 3825541157) (lf 3825541157)) (node (lf 7449731087) (lf 999880489727410196) (lf 7449731087) (lf 7449731087)) (lf 1040503)) (node (node (lf 29139004465171) (lf 13423181896) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 1071960077420576828) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711852185) (lf 7674692301558441803812) (lf 16711852185) (lf 16711852185)) (lf 70927023611969)) (node (node (lf 87421711769747) (lf 1008900885000749084) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557073053) (lf 7231844327605877866504) (lf 106115557073053) (lf 106115557073053)) (lf 15101321425) (lf 3244331)) (node (node (lf 1318945) (lf 9298059838636526469184) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 7674584203072756809742) (lf 43435608825863) (lf 43435608825863)) (lf 24428642416) (lf 3244381))) (node (node (node (lf 1122313) (lf 1116999922857476160) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 1112496870435356698) (lf 19998916654) (lf 19998916654)) (node (lf 1513271053890756680) (lf 7231970438291049119770) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8523833435)) (node (node (lf 7822122132367603810436) (lf 138550545711156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564823) (lf 936857586157355078) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 999889285820432420) (lf 14967070875) (lf 14967070875)) (lf 3514795)) (node (node (lf 4093911069) (lf 8855247895680004816936) (lf 4093911069) (lf 4093911069)) (node (lf 4228341791) (lf 8191201120230085984264) (lf 4228341791) (lf 4228341791)) (lf 7852564517) (lf 3424567)) (node (node (lf 1008894837821505688) (lf 9298276037806919712880) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1477224663142154248) (lf 8191246159524894654478) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 8855513644349823500462) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 891787500996575240) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646729) (lf 8191075026037589147668) (lf 1646729) (lf 1646729)) (lf 2007251)) (node (node (lf 13691617436) (lf 105563585773596) (lf 13691617436) (lf 13691617436)) (node (lf 1071961176664227982) (lf 936836691409895456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 7305649331493499338784) (lf 5704818709) (lf 5704818709)) (lf 16980590836)) (node (node (lf 31338296188949) (lf 138552693194836) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 6936615357632695353352) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 8191291225207982391364) (lf 69825498701855) (lf 69825498701855)) (lf 3326229)) (node (node (lf 52229017165839) (lf 1080959579624177710) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241696) (lf 6051198666989325418510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040911015) (lf 3293509))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 882803942785318926) (lf 11342766243) (lf 11342766243)) (node (lf 1712333) (lf 7674728321559367811092) (lf 1712333) (lf 1712333)) (lf 7852564565)) (node (node (lf 1204243) (lf 95668786282536) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1112503468176310308) (lf 1466531) (lf 1466531)) (node (lf 15101255893) (lf 7674737335355692335136) (lf 15101255893) (lf 15101255893)) (lf 1148555360443678910)) (node (node (lf 101715631349897) (lf 8412471985918548705304) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 666607520231620616) (lf 33539064504349) (lf 33539064504349)) (lf 1843297) (lf 3326241)) (node (node (lf 122606218076311) (lf 8265042160611307880494) (lf 122606218076311) (lf 122606218076311)) (node (lf 1859779) (lf 693632416530776078) (lf 1859779) (lf 1859779)) (lf 16174882985) (lf 3260753))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 10920724715757726105608) (lf 1112497969544347668) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027448463) (lf 7231844337501482516506) (lf 14027448463) (lf 14027448463)) (lf 2089207)) (node (node (lf 46732801155093) (lf 105564793733166) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 135802303545404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253129368) (lf 7674728330355460833316) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889394241)) (node (node (lf 981886983952629915) (lf 9298023790048298139676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100905971885) (lf 8781370829800298774536) (lf 139100905971885) (lf 139100905971885)) (lf 123709957996704) (lf 3178801)) (node (node (lf 10625756950164884652056) (lf 9371981922920320254016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 98531217785703672605851654) (lf 7231970431693979353102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438291535) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 1135030259721961539) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 1112503467505221658) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118984) (lf 7305793443383040573466) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599003)) (node (node (lf 7822230220957885309060) (lf 131953878499386) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023575) (lf 1071965574978715718) (lf 2023575) (lf 2023575)) (node (lf 6510305365) (lf 8191237177614407335996) (lf 6510305365) (lf 6510305365)) (lf 3211529)) (node (node (lf 103914654638235) (lf 9297996775047603634216) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 7674728314962298044424) (lf 12953575599) (lf 12953575599)) (lf 15369789605) (lf 3440955)) (node (node (lf 1008911880453062808) (lf 806222407751811080) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 110514274869385) (lf 8781587005880947834894) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 811043) (lf 806232303356608520) (lf 811043) (lf 811043)) (node (lf 13490512009) (lf 6051225691885624573972) (lf 13490512009) (lf 13490512009)) (lf 8657969263)) (node (node (lf 92919001325701) (lf 95667712540696) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 738678307805233184) (lf 3154436111) (lf 3154436111)) (node (lf 6107603027) (lf 7674737332057157451802) (lf 6107603027) (lf 6107603027)) (lf 16846250171)) (node (node (lf 10671562903) (lf 125357211287616) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 999913478498795600) (lf 8120639541) (lf 8120639541)) (node (lf 6510256157) (lf 891816088902877244) (lf 6510256157) (lf 6510256157)) (lf 3162383)) (node (node (lf 103914654638229) (lf 8855337967672552390696) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325179) (lf 8191246156226359771144) (lf 17114325179) (lf 17114325179)) (lf 134705543946405) (lf 3309885))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 999897532694511624) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695949) (lf 7674584206371291693076) (lf 1695949) (lf 1695949)) (lf 2056371)) (node (node (lf 1215997190170861574) (lf 138548935098396) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 167130062766120) (lf 1071944679626792992) (lf 167130062766120) (lf 167130062766120)) (node (lf 14295802005) (lf 7231970441589584003104) (lf 14295802005) (lf 14295802005)) (lf 16980541628)) (node (node (lf 84122774184073) (lf 138553766936676) (lf 84122774184073) (lf 84122774184073)) (node (lf 8254873627) (lf 8781289765007005958152) (lf 8254873627) (lf 8254873627)) (node (lf 105784551419033653416149022) (lf 1071964472044535876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 86441664369572614550765582) (lf 1135039059036438640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115624304800) (lf 8191020979543525720078) (lf 106115624304800) (lf 106115624304800)) (lf 16711999717) (lf 3408201))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 936847138313863182) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 8191246162823429537812) (lf 7449747535) (lf 7449747535)) (lf 16980549813)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 882808893070671932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255833) (lf 8781587015776552484896) (lf 15101255833) (lf 15101255833)) (lf 70927023841393)) (node (node (lf 1269787) (lf 9298239960631389061144) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 7305604282303086018568) (lf 106115557187765) (lf 106115557187765)) (lf 53332689952801) (lf 3309861)) (node (node (lf 122608365592719) (lf 8855274923874838855732) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940565910645915652) (lf 7674566188674247294990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1117024664285675688) (lf 3408215))) (node (node (node (lf 13355786375) (lf 783712101566103580) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 999880487445356564) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 720660611364814874) (lf 14966972559) (lf 14966972559)) (lf 1693419988264583224)) (node (node (lf 83418980840616371656237060) (lf 131953073193006) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 999906875724562483) (lf 1564857) (lf 1564857)) (node (lf 1007707) (lf 8191246171619522560036) (lf 1007707) (lf 1007707)) (lf 3162371)) (node (node (lf 33537319477275) (lf 9298023791147809767454) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401632412) (lf 7674584199774221926408) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15369789603) (lf 3375413)) (node (node (lf 106113677910173) (lf 9372062987713613070400) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466154191170060422) (lf 846754803861651470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110621361578709332299202606) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 846775145363636232) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8191048004439824875540) (lf 114912455598217) (lf 114912455598217)) (lf 925777)) (node (node (lf 7379454317793297612932) (lf 131951596797976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 882803943993278496) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 8191291202118238208026) (lf 14698586323) (lf 14698586323)) (lf 1024123)) (node (node (lf 10671546503) (lf 139650862661696) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 122057804218462) (lf 8120639529) (lf 8120639529)) (node (lf 1567305452923551772) (lf 8781650081564498575420) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3293455)) (node (node (lf 1302559) (lf 9371954888128416448552) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8781587002582412951560) (lf 1581121) (lf 1581121)) (lf 13208400242012121219142) (lf 3440961))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 98415418540040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 7231970434992514236436) (lf 1695939) (lf 1695939)) (lf 9224480056518695862450)) (node (node (lf 9961593105864873598982) (lf 98966650126366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 167133284139048) (lf 846775147242684452) (lf 167133284139048) (lf 167133284139048)) (node (lf 12618104422856248672278) (lf 8781496943784004911136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457138711704186634616894)) (node (node (lf 10268893321) (lf 136355548954736) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 6051198663690790535176) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 8781650087062056714310) (lf 140202833862815) (lf 140202833862815)) (lf 3326235)) (node (node (lf 122606352326811) (lf 9297969756748374245422) (lf 122606352326811) (lf 122606352326811)) (node (lf 565315) (lf 6051225688587089690638) (lf 565315) (lf 565315)) (lf 16175128745) (lf 3244363))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 1112519959374577678) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 8781587009179482718228) (lf 5302181903) (lf 5302181903)) (lf 9298276040562678857908)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 936852088599216188) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 1071944680835235872) (lf 16711950549) (lf 16711950549)) (lf 70927023808609)) (node (node (lf 10404369013426501156891) (lf 810742501396086812) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557138605) (lf 693629117995892744) (lf 106115557138605) (lf 106115557138605)) (lf 8657838113) (lf 3522857)) (node (node (lf 8191210140627843104910) (lf 9150449853951027707962) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 6936714440123032567822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389533797) (lf 3539287))) (node (node (node (lf 13355901063) (lf 954870336271843392) (lf 13355901063) (lf 13355901063)) (node (lf 3959808035) (lf 1112477079225761818) (lf 3959808035) (lf 3959808035)) (node (lf 1513262256791076936) (lf 8191093043734633545754) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523849851)) (node (node (lf 117108257235077) (lf 102266661453876) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466535) (lf 1112519962998456388) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 8781587017975575740452) (lf 8255135771) (lf 8255135771)) (lf 3293443)) (node (node (lf 4093878299) (lf 9297942731852075089960) (lf 4093878299) (lf 4093878299)) (node (lf 4362592315) (lf 7231970428395444469768) (lf 4362592315) (lf 4362592315)) (lf 6778806341) (lf 3522869)) (node (node (lf 123708011454621) (lf 9150666047623862812768) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 8781532962685419290638) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452463) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348921001831055364) (lf 1112496869227397128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712329) (lf 7231844334202947633172) (lf 1712329) (lf 1712329)) (lf 111830139851395718072385586)) (node (node (lf 11544002692) (lf 95667980976156) (lf 11544002692) (lf 11544002692)) (node (lf 130853629116558) (lf 891811143248035872) (lf 130853629116558) (lf 130853629116558)) (node (lf 1744981) (lf 999883788262293530) (lf 1744981) (lf 1744981)) (lf 8658067517)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526441) (lf 5682236760618164142088) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 8191246189211708604484) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 18144022421519) (lf 9298275998224501112872) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575905) (lf 1071931486695702536) (lf 4362575905) (lf 4362575905)) (lf 16040911075) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 1112479277443743758) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 8781496937186935144468) (lf 1925339) (lf 1925339)) (lf 8121131061)) (node (node (lf 113261375774854) (lf 125354929586206) (lf 113261375774854) (lf 113261375774854)) (node (lf 417811) (lf 936838887815667748) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 8191237162221244547104) (lf 14967038103) (lf 14967038103)) (lf 140204578824383)) (node (node (lf 101715094446217) (lf 139654889193596) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 7674512142180183867400) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 999913475076243536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211553)) (node (node (lf 122606352326799) (lf 8486367060699206123566) (lf 122606352326799) (lf 122606352326799)) (node (lf 1614019) (lf 7674539167076483022862) (lf 1614019) (lf 1614019)) (lf 16711983273) (lf 3178833))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 806234503185203220) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 1071938083765469204) (lf 14027448519) (lf 14027448519)) (lf 974951)) (node (node (lf 46731190509587) (lf 16912842876) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 103362683437107) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 8191201135623248773156) (lf 16711950489) (lf 16711950489)) (lf 70926889590897)) (node (node (lf 120407194837147) (lf 1080958479038808092) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472877) (lf 7305631303900850290696) (lf 139101174472877) (lf 139101174472877)) (lf 15101321377) (lf 3260715)) (node (node (lf 53328528793625) (lf 9298113881832055013440) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 8191093037137563779086) (lf 56630687899719) (lf 56630687899719)) (lf 24428642404) (lf 3277149))) (node (node (node (lf 40134925950983) (lf 1135014321366990912) (lf 40134925950983) (lf 40134925950983)) (node (lf 19998916642) (lf 936833390257528858) (lf 19998916642) (lf 19998916642)) (node (lf 132506252353737) (lf 7305757414586021543962) (lf 132506252353737) (lf 132506252353737)) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023615) (lf 1112503470458011718) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 1071946879858491428) (lf 14698569883) (lf 14698569883)) (lf 3547567)) (node (node (lf 4093878293) (lf 9297969753449839362088) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 8781496930589865377800) (lf 8523341883) (lf 8523341883)) (lf 6778560549) (lf 3473719)) (node (node (lf 8265006124671624773784) (lf 9372063014101892137072) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114912455614661) (lf 8781541969884674048014) (lf 114912455614661) (lf 114912455614661)) (lf 9372026984762365821102) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1112497968739041288) (lf 99517413499043) (lf 99517413499043)) (node (lf 647235) (lf 8781370836397368541204) (lf 647235) (lf 647235)) (lf 2007219)) (node (node (lf 112161730035844) (lf 109961632350236) (lf 112161730035844) (lf 112161730035844)) (node (lf 4362461225) (lf 1112503467907874848) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 7674584212968361459744) (lf 64327135043605) (lf 64327135043605)) (lf 139105000128700)) (node (node (lf 31338296188937) (lf 131956428636256) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228358203) (lf 7231763262812585050120) (lf 4228358203) (lf 4228358203)) (node (lf 69825364451415) (lf 8781587035567761784900) (lf 69825364451415) (lf 69825364451415)) (lf 3375385)) (node (node (lf 17044242358287) (lf 1116988376643207214) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115691421857) (lf 6936642382528994508814) (lf 106115691421857) (lf 106115691421857)) (lf 15503777959) (lf 3342661))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 11745435815) (lf 882783600276701198) (lf 11745435815) (lf 11745435815)) (node (lf 1679557) (lf 8191237155624174780436) (lf 1679557) (lf 1679557)) (lf 7852564533)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 999889283538378788) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 8191246169420499304480) (lf 14430150857) (lf 14430150857)) (lf 1148555360443547838)) (node (node (lf 10805780617) (lf 864785696656195608) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860085) (lf 5903651732698609958920) (lf 68723570860085) (lf 68723570860085)) (lf 6510338129) (lf 3178789)) (node (node (lf 105014032031887) (lf 9150620984139798331438) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 6051252710184853962766) (lf 1613893) (lf 1613893)) (lf 1117024664420122824) (lf 3293521))) (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 936830091722645524) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 7305631313796454940698) (lf 14966972615) (lf 14966972615)) (lf 2023655)) (node (node (lf 83417800140907063963435012) (lf 109962840309806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 891820490371940420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867118911640) (lf 8191237164420267802660) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926621089857)) (node (node (lf 981886983818403986) (lf 8855337961075482624028) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905971869) (lf 720650715760164872) (lf 139100905971869) (lf 139100905971869)) (lf 6913040483) (lf 3211569)) (node (node (lf 10625756967207516225564) (lf 9150666030031676768320) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217821732469624815622) (lf 7305757407988951777294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826438291503) (lf 3211615))) (node (node (node (lf 9740205152082650513412) (lf 1144037459110920259) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385063) (lf 999883787658313754) (lf 385063) (lf 385063)) (node (lf 1080987069898670284) (lf 7674728324857902694426) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980598971)) (node (node (lf 2080579607) (lf 138550948364346) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1112519963132674118) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389402715) (lf 8781532987974186729532) (lf 8389402715) (lf 8389402715)) (lf 3227913)) (node (node (lf 10537361557) (lf 8855301938875533361192) (lf 10537361557) (lf 10537361557)) (node (lf 12953575583) (lf 8191237149027105013768) (lf 12953575583) (lf 12953575583)) (lf 125909316706469) (lf 3522875)) (node (node (lf 1335331) (lf 806225706286743560) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 936826796409225230) (lf 14027399367) (lf 14027399367)) (lf 8657969263) (lf 3506535))))) (node (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1112477078017802248) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 7231817312605183361044) (lf 13490512009) (lf 13490512009)) (lf 7584211025)) (node (node (lf 756688309476966532) (lf 105563317338136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449468943) (lf 1112479278651703328) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 8191246166121964421146) (lf 6107619411) (lf 6107619411)) (lf 16846119099)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 1112511167710609488) (lf 4362543145) (lf 4362543145)) (node (lf 8389402653) (lf 8191291220809935880252) (lf 8389402653) (lf 8389402653)) (lf 3211535)) (node (node (lf 12684894365) (lf 8855446054063609479208) (lf 12684894365) (lf 12684894365)) (node (lf 12819226783) (lf 8781541966586139164680) (lf 12819226783) (lf 12819226783)) (lf 1099004218327990436) (lf 3326269))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1112511162878771208) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 8191093040436098662420) (lf 1679555) (lf 1679555)) (lf 1859795)) (node (node (lf 1216014782356905990) (lf 92369580261406) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 167133283991592) (lf 1071944680231256096) (lf 167133283991592) (lf 167133283991592)) (node (lf 16443416725) (lf 7305757417884556427296) (lf 16443416725) (lf 16443416725)) (lf 2089087)) (node (node (lf 10268893333) (lf 139653278580836) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 639585922467348488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8191291226307494019142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 88521357615255) (lf 6862999539014284247086) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115624272032) (lf 8781316789903305113614) (lf 106115624272032) (lf 106115624272032)) (lf 15504023721) (lf 3457353))) (node (node (node (lf 1613957) (lf 3309953) (lf 1613957) (lf 1613957)) (node (lf 11745419399) (lf 1112503466699915278) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 8781541973183208931348) (lf 5436465167) (lf 5436465167)) (lf 16443547861)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 891816092325429308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430052505) (lf 936836692013875232) (lf 14430052505) (lf 14430052505)) (lf 70927023841377)) (node (node (lf 32437673631771) (lf 8264852999531353325596) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187757) (lf 7674539163777948139528) (lf 106115557187757) (lf 106115557187757)) (lf 70925010329633) (lf 3326245)) (node (node (lf 7010483411371519295630) (lf 9150449850652492824628) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172896167502018) (lf 8191075022739054264334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943843) (lf 3424599))) (node (node (node (lf 10134610055) (lf 878307491728326696) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 999880489123430420) (lf 11342749833) (lf 11342749833)) (node (lf 16040714383) (lf 7231862351899992031258) (lf 16040714383) (lf 16040714383)) (lf 2040053)) (node (node (lf 117108257235091) (lf 136351119769646) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515687) (lf 999906881429028932) (lf 1515687) (lf 1515687)) (node (lf 745499) (lf 8781541981979301953572) (lf 745499) (lf 745499)) (lf 3195139)) (node (node (lf 2214830107) (lf 6641611585233067819048) (lf 2214830107) (lf 2214830107)) (node (lf 9298010295745849426076) (lf 8191093033839028895752) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15504007331) (lf 3391797)) (node (node (lf 123705863954589) (lf 9372081002112122585152) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 7305793436785970806798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503584176538181550126) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 882780298319126536) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646789) (lf 693635715065659412) (lf 1646789) (lf 1646789)) (lf 8657969233)) (node (node (lf 900812294652502150) (lf 138548666662936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 882793495881351200) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 8781587012478017601562) (lf 14295916691) (lf 14295916691)) (lf 8389615677)) (node (node (lf 14429708439) (lf 123158724870216) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 135804585246814) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846489042972) (lf 999902479959965756) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3326223)) (node (node (lf 18144022454295) (lf 9150666016837537234984) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592317) (lf 936823497874341896) (lf 4362592317) (lf 4362592317)) (lf 13208400242012121219110) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 806232303759261710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 7305757411287486660628) (lf 1794255) (lf 1794255)) (lf 8389599349)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 434227) (lf 882803944261713956) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 846764699466301472) (lf 14967038163) (lf 14967038163)) (lf 115457138711701987074490430)) (node (node (lf 88520954912905) (lf 138554572243056) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065261234) (lf 6936642379230459625480) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 999907977518104646) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440927)) (node (node (lf 88521357582479) (lf 7084387489496965791790) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 6936669404126758780942) (lf 581699) (lf 581699)) (lf 16712081637) (lf 3260747))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 98415821193230) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 936830094944108564) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 29138736029715) (lf 11678351406) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996881045) (lf 936852084572684348) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101239449) (lf 7231970443788607258660) (lf 15101239449) (lf 15101239449)) (lf 70927023808577)) (node (node (lf 10404369013426366930962) (lf 900814493943660572) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138589) (lf 6051252706886319079432) (lf 106115557138589) (lf 106115557138589)) (lf 70925010214945) (lf 3162411)) (node (node (lf 8191210140627843072142) (lf 9371810782835944980538) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 7231862345302922264590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 200119438671972) (lf 3178845))) (node (node (node (lf 13356032135) (lf 1026927930309902400) (lf 13356032135) (lf 13356032135)) (node (lf 163831125229602) (lf 806234503587856410) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513271052884099144) (lf 8781388854094412939290) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8389615707)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 107764153057348) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 936838891037130788) (lf 14967070931) (lf 14967070931)) (lf 3318163)) (node (node (lf 33537319477269) (lf 6862999535715749363752) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523358271) (lf 7305757404690416893960) (lf 8523358271) (lf 8523358271)) (lf 6778806309) (lf 3359031)) (node (node (lf 123708011454617) (lf 9298240000213807661152) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453641) (lf 882783600880680974) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762366017742) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 891787497708085256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399305) (lf 7305631310497920057364) (lf 14027399305) (lf 14027399305)) (lf 2056437)) (node (node (lf 13691486340) (lf 98966515908636) (lf 13691486340) (lf 13691486340)) (node (lf 130854635823246) (lf 936836688792412192) (lf 130854635823246) (lf 130854635823246)) (node (lf 5704933445) (lf 1071941382300352538) (lf 5704933445) (lf 5704933445)) (lf 1024117)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 5903597689503081414664) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034775) (lf 8781541999571487998020) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 52229017165847) (lf 9372080988917983051816) (lf 52229017165847) (lf 52229017165847)) (node (lf 8657575997) (lf 5682263785514463297550) (lf 8657575997) (lf 8657575997)) (lf 15504007367) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 846775145766289422) (lf 6912548903) (lf 6912548903)) (node (lf 1053962173398220994) (lf 846758102396534804) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389566565)) (node (node (lf 113261375897743) (lf 136350046027806) (lf 113261375897743) (lf 113261375897743)) (node (lf 1482931) (lf 936847139790258212) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 8781532972581023940640) (lf 14430036119) (lf 14430036119)) (lf 140203773386943)) (node (node (lf 10268876937) (lf 774704908015468568) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 8191020976244990836744) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 1071971069114302544) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244321)) (node (node (lf 122608365609119) (lf 9298023799943902789678) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630403) (lf 8191048001141289992206) (lf 1630403) (lf 1630403)) (lf 16712081609) (lf 3211601))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 846775146168942612) (lf 31338833158153) (lf 31338833158153)) (node (lf 14966989007) (lf 6051252716781923729434) (lf 14966989007) (lf 14966989007)) (lf 974935)) (node (node (lf 29139004497941) (lf 98967723868206) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 103366106546236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253227720) (lf 846766898489557028) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889590849)) (node (node (lf 837756402579759250) (lf 1116987276057837596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472861) (lf 7674566185375712411656) (lf 139101174472861) (lf 139101174472861)) (lf 123710025113761) (lf 3309867)) (node (node (lf 53330676293663) (lf 9298122889031309770816) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768226848834) (lf 8781388847497343172622) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 200119438671972) (lf 3293533))) (node (node (node (lf 40134926082057) (lf 1008916274136809539) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 936847139119169562) (lf 12684992677) (lf 12684992677)) (node (lf 8855446076609906966728) (lf 7674692296060883664922) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 125356808634426) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 999907980940656710) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 7305793462074738245692) (lf 16846119067) (lf 16846119067)) (lf 3383707)) (node (node (lf 88521223397525) (lf 7084387486198430908456) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341855) (lf 846751505326768136) (lf 8523341855) (lf 8523341855)) (lf 13134604253569890156580) (lf 3522871)) (node (node (lf 1008911880453079196) (lf 9372081028500401651824) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 891790800135438350) (lf 13490512069) (lf 13490512069)) (lf 9372026984762097385646) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 936847137911209992) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 720657312829931540) (lf 745551) (lf 745551)) (lf 2056439)) (node (node (lf 1171471) (lf 116558702215196) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 999887084515123232) (lf 7583686697) (lf 7583686697)) (node (lf 14295916741) (lf 8191093047033168429088) (lf 14295916741) (lf 14295916741)) (lf 139105000128700)) (node (node (lf 10330428900450345598996) (lf 136354475212896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094124059) (lf 7305550239107557474312) (lf 4094124059) (lf 4094124059)) (node (lf 69825364451359) (lf 936856483223175236) (lf 69825364451359) (lf 69825364451359)) (lf 3490073)) (node (node (lf 34636696870927) (lf 1080962878159061044) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557171361) (lf 7231790287708884205582) (lf 106115557171361) (lf 106115557171361)) (lf 131407143297191) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 1112496869630050318) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 8781532965983954173972) (lf 1695823) (lf 1695823)) (lf 7852433461)) (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 999889285216452644) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8781541979780278698016) (lf 16711868629) (lf 16711868629)) (lf 1148553160883421374)) (node (node (lf 12416458905) (lf 1080958478770372632) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311925) (lf 6051225685288554807304) (lf 68723839311925) (lf 68723839311925)) (lf 8657838175) (lf 3195173)) (node (node (lf 122606218076303) (lf 9298194936729743179822) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 6936696425724523053070) (lf 55531042054213) (lf 55531042054213)) (lf 1080990369708572840) (lf 3342673))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 936847138716516372) (lf 11342766245) (lf 11342766245)) (node (lf 16040714439) (lf 7674566195271317061658) (lf 16040714439) (lf 16040714439)) (lf 2023639)) (node (node (lf 83418980732527781374738436) (lf 117659421818926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417831) (lf 1112497972765573188) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 8781532974780047196196) (lf 1794139) (lf 1794139)) (lf 116061638510497148122693696)) (node (node (lf 981886983952621714) (lf 9298239962830412316700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905906333) (lf 6936714436824497684488) (lf 139100905906333) (lf 139100905906333)) (lf 6913024035) (lf 3244337)) (node (node (lf 10625756967207516225560) (lf 9298239982621621616704) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8486466157489772093634) (lf 7674692289463813898254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13503584177088541540430) (lf 3277151))) (node (node (node (lf 9740205152083657170950) (lf 85772107743256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516143) (lf 1112519960179884058) (lf 516143) (lf 516143)) (node (lf 1080987069898670280) (lf 8191237158922709663770) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114816747)) (node (node (lf 5838675991) (lf 139650460008506) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 108863664685126) (lf 4362543157) (lf 4362543157)) (node (lf 8389353557) (lf 882808889648119868) (lf 8389353557) (lf 8389353557)) (lf 3260681)) (node (node (lf 103914386186389) (lf 9150449844055423057960) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114341567) (lf 8781532959386884407304) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3178813)) (node (node (lf 303139) (lf 693629112828510216) (lf 303139) (lf 303139)) (node (lf 14027399367) (lf 8781650056275731136526) (lf 14027399367) (lf 14027399367)) (lf 7584211025) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p34056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30246538d010876361c04b8c2f002e058c05981bf18e930266f081610c66386c0df8e230876361c7128de302de3022712c16502d2305a711ccbb02ca321270dcde102e6386a6f0cde1194e3414710c3a5073238026f0c633087e38840c681bf1bc20e547088c850ba610ec40188350e6a077429d8db69bc338840c6841f0ba637846f14e219c36387e1ca8e149c3b13cc0af4e15887e174c05b8e151005386e21f85d3100602dc41a827b0eba0aa470cc397198137f640383411bbf204c3c14b01863e0d02319c4470c662c045ee85d3100220cc391844708862fcc6fe8bc3035a2ecc0b6844708862fcc0d68bb3031a107c6ef4e09822603c2580c633031a110c58081b50352340c2e98c87100220cc391841f1c0f0c7c0b6814c960318cc0c684431602340c65381bf0ba631d440188350e6a059c682854f07320772580cb010886382465e4dfd900e204c3ea8e06960318cc0c681bf1bfa2c041ca8e1902ca322c2e9854f100620d439a875d0f6e077c156807708e538661ca8e111916174c2a7880703ba1ce640987389c2f37842e94dfd8c6606340df8dfd072a385c0b28e109c2f10fc5a285d300be200c05a8e15906a09ec3ae82a89c2338442e94e138e9e20cc3ad4e11883e37866f088009bfb18cc21f85d316aa378c400805f10661d3c6fe80b49c1f20d43e84b018c66063420f85d31bc620040b68de08c67111c3198b0117ed381e20f8e06960311142218633087e34c458086a10ba6200c05b892f106a09ec2f485eb0eba24ac49a82a9054e08dc2c9836f0d5e38363fc882d107d382e18f88fc9c13107c2e9880710261f54703c54b13ad38164038e039af2143a6fec27b12cb0c7c13946338ba6110c223863317e62f746fe8965178537f640388130faa107c6fe49658aaa1a844b24e018d42242a319c5d3100620d43ae843f0c6637ec5b78397055237fe13d80b69bfb153c4ebc1730a1d18ce2e98803106a1d74221843f0c6602dc13d82a90d420e5c681855512cb152449046338ba6200c41a87b70eba18cc653854f073211cc15683e907e2095467b8cd112870ed421e80471bf918ce1d285d3100620d43db88430eba110c1cb82ad04b21a844b2854908e61b8c4ec80771286133c26289d50c66275a6fec583079537ee02f80b29bf303146fbc4f302b137d63b087bc9be7197c32d85389be310a42128def8cbe196c2974ded884e10942028d849bd70afc1174de984f609ca6f3c54917ed379605d80f29bc706d40df8c5c8e53204c3944de190661c8c6efc31f0299377614885f89bb709241494dd98a22375e2e98dd590121f5a6e9c4271ba30af415d802a9b9f16641fc83e29b9b152469147618fc61d826e5c7bf0fb23726236841f0a19371e1348135011937160d781b305f9370e11b82209b83152c23948098fc620226dfc43d013914de02683cc8a6714dc21785328d7b10c421a8530865b196c35e42d785720d2416c82d7065a012410e80c5005536f611382789b771c1441986f88497166c12547b38f66108a6dcc7950f6d36de20a84788dfb209437e4db58e0e36ce41a88029b6316e426d483b84ce08a2193c2b1064d1e2e3c58839907620e26d7c4e90342052a0f6c1ed074936b605e814a9b571c1c3cac8350f2936a630884769b4f0ebc226805d07b6029c3d188250e1136963ed88330f69368e1c382908c6704043194da1827a0222414c2af0c6a20a26cfc4b30a6120a6328830510511f0e09980f0853708f414d476d871217ca319c6510c6634fc3328d9f0f851bd637a876c858b0abc16246778cb619dc35c4645856e0d44187864505b1367e41d88268e9720643a54d9d861e0e8a3c6c78d105720b441542dd856e0b72414c665058607363b788288393072417981cc9b3720d439a4d998c8a1a7a3c7c6f50f1d1f263e487fb90321fea3b7c8370ecd1bde37b876f05c11fd641d87f48e3f0fac50c46f38de61c7a6cbcb6507d62d826cac2b705ad0b6e15b82da9b2704dc0464d918fea20ec38e429790761f0a14ac29505e20a5a6c7c9f501bd3636103824a93eb1e6438bc8130e2d1a960d581a702ba0ae4197861f05f90b5615b82d48d431a9430b86a093e70ae419643a98c861a8a1d2c3a905ca0e924eec9dd13e61b244fa4d8b808a35026c4c1831b0f010c04b4d8589660f826c1c8050f2f20943cb4d3b808e34ea1f1c3b707c53606023843d013135fe18a831903f1090605980b5011602240878387063209026bec43b08aa0edc03583e1005611e404b8481016604240a983870a56079c0e54d7b90661d3a6bcc8130fa935de1d6857507851d5e1d6857500720f0a377c6ef0ead35d609780f09ae71e6c3a2c7e30e8935c6277862c8ea320d43a84d6f80ba35b614380a89ad7352439e4d698152350e6a187509acf13cc21b4d6588b2184423d4d63807209541f68d6180ae01f26afc28304e1357625686150f8a356e41b881a8f3f20cc3cf4d59906a1bea6abc6010ba13556170876510761dba6a9c029004216641f14d518232076a6a7c05d01513536133808a9a97116423d4d4990661c12094c12905f9351e41987229a8b1c946a1c8350e0d350621d80988e8320943a0448188b602d223fc47f084a12023f5c7ed0fd534fe24184ac8483197412082fc9a7b119c05c4d3b887a0f2a110c55d0b1d086e10d82210055) (ReplayFast.packedGroup 6 0x38b405b828f0a4211042258449071e0e5c4f9827b0d5e174c1cb880110661d3c4b28c908d5f0ce419f88d111f623b413c85eb0bd2087c6de88ff11f222fc47b86530d5e08dc70682208ff320b43fc4e71887e02cc00b801f1c5a02dc13d8c8f1c571a6471547638f121d8a737c1f703e60c5c1d14e6b891618b206dc5210882113406d8bdf195211246838e6b02c2059c0b88c771c9e30c2735c5210882036c654841f1cd6110440d4e059c0a174a735c5d3100e204c3ea850f1ccb15346854e078ba6206e3488d0a8ecf206c30a40db8a4211342248441087e107c7038bf919861a640b983950ba6200c403883510261cd43ae87830faa0d0c1a08511057e1254732818d0ece39b406d8c4a8ecf1124220844d0ece2fe2732c495072a37ec5c5831f05520ab4646827b049a095473680b919d6312c00b8021045e126c2c18d1a9ca7107c7294e59829e003c13a4e078a421134220841f1c0e0e54732818d1cd61a640b985d31006201c41a88130e6a1e0c3ea83430682144415f84951cb239b45d180db81b60762736c04302fa031407c4e59889a110472c4e6b82e639940df818d083e1a642e98803100e20d440987350eba1e0c3ea87670a2139a618f8b468ecf0e541a1863f0682110421f82a9055a076413d80db1c821d9c5808b468ecf0c041b88235055e045c12a82c70ece20dc3b882e1063e29e2732c44d0882107c0b98e650d32174c40388130faa143c2a68bfc9ccb39942798395087e1a642e98803100e20d4409875d0f060aa41a0827b063602e4733c01f02bd39961ca8441083e1a642e9880710261e0c3ea83410a1e153472fc31f19213976010822c9c0f14842268441083e2f1434c85d31002201c41988130e461e0c72e818d037e381c62f4e5d8a4211042268bc5087e397c72e834106360c7c62f84f31cc7057c730c01f0165397e0b0816d02ea317c6fc8c189cbb14842208e5b872e331a72cc31f1769394e1a0814d1a8e1dfa726c56b0ba114862908e4d1ca5395e40986fe9cab008c21b4e538d223412728c50d1c1e1eda727c1bf1bf11c4e40188350f6d020641a871280ff0204000807e9c9b1a642904715904a1c52725c0bd029d39263918e4790661e4a3e3c82d0f8d391611e8292865f0ae41974e438e4620cc3994e4180be02d271fc05f0076022a39dc7890e7538f621b8e3b8b92171c3164e39809e01ea70cc39503b931d64b2831f0eaa1ca40a64c2f84a201f246ac3b5008210441e547058c6634a42278d268c6711142218d2c8a4310fc20f86330a4223545ee8d0108a2340c21d8705194e155c6c48479185e38646ec8d89185e05840b5809718ea0064717c1ad1bed386624d8e2e8e0b18cc46a8d010a422f7421d841f0e0a2dbc01d809702c2174c40388130faa3864287470580a21144681841f0ba62004403883310261c143ea8e190a1e05840b88167185e31d427980c502b2063471bc281014938662a68d0491ab386471b85211c7210ec35088d504f2011404b81790ba6200c41a875d05020aa41cb8e2b191535666ac88029c7310ec6c4843f083e2e842e9880710261f540ba850f0a2214ec24d847908122f9a71bce190a4218cc20f8bf10ba611444038d2710261f5471b8d89188605d428884950936344c1da8047081e0f2271bc41f085210f46898e37190a05b428785110a76125424d8c430266060c02180fb03e607ec18781b7074538de0d6817902b21a8406288a502ea310a71ac11301e5388e279815a9c3f1adc29a4e199c3e05cc70c4e1f9c3214843198e1f1c4538ce20b84789c470e547114e1f8ba6201c40987d5050238cc21d843f083e0a0c5fa8611082a387c23b4e3385022fc270cc5211786174c40188350eba3864718c281055138be2048cf69c5b05e470a80969c5725944bdcde30ba51e0641a878092eb25ec19b89749c5314fc2874e11857e08626f1cd7b100114863198de31a0210ec7088de30a4218cc680843b1b1230bc21f841f0ba6201c40987d50a22143c24d853b19ee389e20784789bc71484319843f1bc6058470d8e27035205b46424e2782c202cc00f801702da025c6428e15885205626f1c5d30a4218cc6f1818d0352385421d8d89100620d43ae8e2708760e5c154827b0902005c04b86a103ca242a713c80110661c8c6248c8b1c4b107c6d64e15883e385c6424de38c66148421f8dfb016602dc00b804f04f6378c21d80970306174c20f8803100e20d4409875d0faa0aa41cb8e151c3f14ec2874e15900620d43ae82a9071a10fc23c81f902260fa420f8803100e20d440986fb0faa38545998511093610245bc4e1580f600bc6244de3887e37ec20f8e151706174c1c68801100a201c419882510261c8c38a87d50a1e14ec0fb81f9030605e40898c43190a02f4017814f066e0372604c12f011114863198c091bc6340c6538d010876174c40188350e6a210c2908e1182c23842290cd050732151c36f852103b9378e3198de302c205cc65d8e1b8876384604b809b008a09e26f1c6331812378c1ca8e1f031a38947088e1b08761cd43ae81d903ba0aa413d8481002e017c04b8541170a321c08c817d1889384670f818d1c2138961ca8d270ba6200c41a87350a82077270fce1f1bc5388e154875d1c3720d440185d29bc70e9466083971c01378613d8270981318cc21f8de102c2)) (q (ReplayFast.packedGroup 6 0x56275bc4ab0a653ad602880a69d67048c09882fc9d63117c1f0457b8af63abe2ca85689d5b17f46854eab80a235b2754c05101513a9e0ad8c769d4b118403580b89d4703140794ea187820fa44234e1f850202aa6f6c28104e5373e133808c9b8f1a0c1c2832e9b870a1c6a74d858012029a69fc2870bc5259620183e2908f16641f148459a0220de0358790906b09c400580ac9067118403580b2905b352405448259a92208e1408d4e9043352440fc051103b0a04054481988ce2592120c05f048102462208090902700f46e347ed88c6387a382c6551b851ac622e8d848443195411045918caa16422c9c6550b25163632a858c8b1f19542c743c1875a0f021e2c3ad07890f0e1d683c2895b195c25646638cae34fa328c6510cc5199632886648d5b194c35643dd8ca61ac21ebc3af07ad0f6e1d783dc85870ebc1ed42af855e0b0a163c2af058d0f661d783d88c6718cc382478388ca1e0a3d7c0651bd918ce22086328f23117c6e7477d8f221df23a6c7910e991cc63c887308e431e443904789905a1eba3b8c82d0ee11bc63c486f08f0f1e243c347598f121d623a3c7890e8d1cb63c4872c8e371e2438d470f8f121c3a3d4c8350f511b9e41a86e68e7f20d439f47cb8fda1f2a3f9c8190fe51e9e40c87a68ecf20dc3b347f1906e1fc23bcc8370ef11f8e3f188468f0b1f8c3c2480d90262112244c82509111ba641286e88f4720943d1477390661dca372c8330dc91f6e419880c8f8320cc3ed4615904618523d8c8210c291ebe40e86148f5b207c30a44898f821222211c7af08451eae3d684228f531eac21147758f62108a3b9c7a908450b863ba82e08ee31dcc17046eb8ee20b8200ac6eb00291b9e37380148de31bc400a46ed8dda0052374c6e900291b9637280149a9f11346a74e9f80820f2a29bc3b50a6d0f9e1db83e687bf0edc1ef46b98cb61ae2199c2b906650cc615c83308d83196c36046bb8cb61aea249c3b909250f261da83c88d7f196c35f40cd857a033216cc2b705b1168632e85a087cb0edc1f243e1876e0f822b4c3bb0ad10f1e1da83c6879f0ed41e743cd876a0f321e5c3b50795082e15d820a9aa7117c6a944b98cbe12e2741c4671d053a7622d8dfa9a770ed469d48118bc6149c3efc81110261f7a74dc065025e00f474cc40501113a5e17e81311d2b0b340784e938f2a1bea748c45d1b3d20563f188149d1f15e42bf862c9d1b1aa42f14e8b80c2018c17e4e899b061742381c7890e0502461f7846e811f023c00b8090986b107c4f9c6990a1d148629089f3186a3a1e3058d0a9d0b0a8c0f04d5b85c218546ad8770986b183429049f38a4227cc3068c350892182c69a4c7598ea0a847294c75883e31d2119c26505f908ae119801b04553a0e034828d01690c5e1d0830f062e03c272fc31101e1389e24684f89c3706e417e4df9801601e2382c7050892112c69949f38a4210fc6fc81b5186a11042258e270d421a6405b828f0166005c00f8e2d13e623f43058e5e9bf3148461a84411bf2386a700c3a50d323802391c72310661ccc0ee4e818836022273fcdd50ba939f613482fc9cf71bbc395477785c21e443bb4725906a1c9273cc16d02e6317a72bc02501ed366e0f087d19b361f423eace570fa939de2e285c30ac21682713c60b1a6d386e3058cc6986b182c3068d2a932f0ed421c83c88a4314840b08e1b01b51e0e27981bf132d14863c180db0a42112421f841f186a10ec73b8d891866343c34885d3100e204c3ea85110a1e126c29d8e2719f539de20f8e790a7639da73cccab0d42343c1d28e789cef343c3488e04986b036c2908783186a184473b4e798732153434889d89cef10fc21d855308f930d621d844b087e39dc2ab8d8908f230d41f48d1108161a447308cfc9cef112c65683a51a221a8473ac3990d22242a739c55308ed39c61da804d0795398601b841f083a126c28883c11c8f1f544098798932f39840ac49958d020cb24c5c99513161b344cb474f9c8e1d3a737c3890525383602f803d010d1e0e06d8e0d0f05385e1cb861113bd38360b08e1a9bf31a841d283951b79234620f88d09b7b1a644854b01887611f2481c90d12061b344844965816e17ac29a48ff8a9a143a47cc2e7052523de39180df10661c423c1c0db083e1e0c29d88d18d3238123c1c43b087e36da1c7c3950551036e290844b089a1124220843f01b60e3c5ef8d071a1206d43c18161016e0a3c2aa8e6e8f071484220838f087e036c2268bdf0892341c0da844b1a122b44566841f016602dc00b802100d2019c13d828f05fa342c34885d31002201c41988130e9e1f54138850f0a2207fc29d8cd31afe39bc0c1813f186207e424d830f19f2160c117438f81b61484226844908820e3c5fc8783035a2ed40b68441089a11245fc81ad176a063420f88d08f0714842268441071e11245fc878302c205b40ba8bb51bf22e8a3c1c521089a11041c7844917f2036c34c85d3100e204c3c188f911ed23ee0c1813303e523e60bc84f302b60c6c5fe8397068123de220844d176a2ff41cb8b00871f036c2908449088223dc1c781b5035205b464648f781b614842248441083e0e3c0c681b503523234468c6991c2d0e3e290844101b6112c738838f087e02dc13d82a90eba200e41a88030d5f1a642e9438f81b610fc0598017003e) (ReplayFast.packedGroup 6 0xdc24d8f2d0e4e1e5c7504e879e463cb20a3c281028e063478288011a9235ec138800b0149211602180f8828f02844228c311b0e10a475c8d0b0d4231dc3488f03100235ec6f688b9028e22926d6c57503fe17546f18270908b02841028ee119f2107c24d82811d0e1bc42ba8cd3008a025c2148d0b0d223c0c40088071af635e41398511063605ac75340a381460812378c0371dd902860c18c3102c2081420f80a1031a3b7c0f18dad1a12351c39487cf0e163b2467c86f117be06d4683844910891bc622686f11a013b2624d8f1e8de3011c0ce8b71033f014471b419d87f6019404440a1840a02845ef80a390661482050c18318620584102841f1e5633e424d80a11b5a351c79040a1830630c401b817918ee02f4102841d0142028c669857503fe3b3c378879c814708140c18c31006e0284051817918ee067c0ce820d1d0e3b247824f2b840a1134680841f1e5e36b439588091e553cbe0bc8c77030630c405e8205083a028c0508f2f19a600d40ff86ed0dde09c2797c2050142028c0bc8c77033e06741068e871e5e20047648f339af63cc600282709e5f08142268d011e573a1c78d85d09d9305e463b8183186202f40b08205083e10745658acf10022014403880b0dca1c546bc876304063b2415382a9071a0c1c0fc86eb02261dbc06f80dd0c7e0aba77fc8090dd908167958eff17be08140d48c77036a341c2748ee119f20eb47844f2d817a05ac0a54f2b840a3bfc5ef81b51a0e06a463b84e9031a36b4394872b0dde108c00983af1a0201ac2308de101693c5e17e8109821204340154f0b9a92029a783c7290e16029a77fc205031a3c1c77f8cf9075a20d63d987590f521c1c14088349b5b05840bc818318ee36b46184f0789ce138463b81ad1a0d3ba638380a6891302b46a18270840b2b2c56784890bb23c5c1d68ee9084a3c2c5ef8833016637ec05b8d01003e005c0278b7104f60fb4716803318ee139c3d487731e0e1e843c9827304e20f6416183c307820c9410282030906163c2b88edc9e5309341534f278d22182c2eb4f239c923b3a785cee908523c5c1d68f231e0e37b418d815b1e153c1e6bd8f069e4b007c0444f239e2e0eb40b08179030631dc61884e709361dcc790c7cf1e3f206c2884f1d83fe09c278ac59907bd3ba678b83ad09123ba45b880331e2a2f7c233883301663624680801f002e30c41f68e2d09360f0463b879309ce1dca774cf17075a00ec6c48097186205840bc8037093631dc27380bd0f661dcc38d879301be3b3c1e081130aea3ba278acf171e2a00cc02883ad02c205e40c18c771862139c05e87a90f661c1c39686f11c9609b40544f1799f210f40238f1717be20cc04b8d0102f20ebc7854f1b8ad60fe469d4f19857e39b278bccf91dff3bfc7704f1580a23c526b3c4631acd3c5677b8d6909be139c18d8ea69e271254788c41107913c3e01a821901c615ac24a83ce9e1b01940154eff9dfe2dc40bc8047087a0a047858013075e09c46808d7b07f63a1c4008e4d07953c2e63b84e71e131dcc783c8011e0b342c781c6911e03182c2e94eff82f231dc77ec4e71df7014477b4ef989660f7a77bc2811dea1c1c0544ef58ea20a043d48ef3802609c2778c1ff0de21eca756ce93078535a61408d691bd912266848ead0911381e08980de8ed7109404b448989122f7c3b581611d6e20cc68083af1c0d3bbe1f683c08ed712245ef88331a020ebc3b58eb71c0d3bae3b988009d6f139c2708c770f06341a3b5c48917be20cc68083af1a12074c0bc818318ee30c427380bd0f661dcc38d872d10021e4c3e7814b0ba6174476486971d6e33e401b849b0aea037c07183c101fa0c0c15783ed0ed61bcc0904eb797be20cc68083af0ee620042e8856b0f9e1ecc3ac87a9101e1e8421e8047079e34ec24a83e90a1a0a0c6af85e300161a9c28d83d91d6e341a771c017016512266848ead09113b1e77182709d8b1f3c28644899a1212240b08ee119f20eb476387071d562dc401d809708523bac63b815b063637b46bd86ef10023b143ba4eeb875a139c703448989123bac6844eed8ba2360c7674eeb850e027c772c295112912265678acb1a1205e463b818318623b945b880bd09ce122467c83ad006e126c3d987730e361d643c980df1abe0f0408981ff1dd30fa4047826719a512266c0848904f13b9e38d880a891310f45678acb1a1205e463b818318623b945b8803b09120ebc68083fb0b063a7a244c0bd09ce0a1c5658acf0f521ecc3b987ab101e1cb43ac88010f9e17842f18e4b1b5e357c2e985d11d921a9c19283751a0e157c34886970ad614cc35683cf095620f424a84890ecd3b9605e84e7050e3aac383870d1b661c943d48761102a174c725814b07660ec415482a70bc61a3434b8375033a0c1c1288d5a9dc71d643d94ee1887a011c04b4e078ee6381a76fc44f08a6341c0da8bde8af708242bd4edd8ece1fda76dc1771d713b662aa85309daf0a241384e079002381a76ac4e10f653b4e103802a9da3139c0a64ea382ee3a8a2bec57d0b0a18b2767c49b07891e3e3c786149d9b103c1e34ecb801e0852764c53b1036143a763cdb30f523b1628085d29d2f012474b4ec3902a178275ecd4709ce3af40a54ec189c21ea275fcd4709ce053c75ec0110ee5392e2738e4a9d77104c0474eb9818a))) (q (q (ReplayFast.packedGroup 6 0x6e467c8c310936051c0508ca916e204644458d01076e11840358fb107d20f8425586b1108e341c68484e10a8204ec22787cf0f823e542914fb1893600dc0de8f9d8f321e7438b87031e473c8c06f488b806e015c4454f358806211a791c00900f53aae3428fb09d0b01ac732c3b71e45251e05e8f968fd7056c29c83858d060e1435d47b18fd61ec20a3c9471a022dc45ef8051014232a46188119037233e47c08d0708ba095c0a38599128e34040508ca916e22f7c0288c3102323e0468381b919f2095c22e81471d0a02847328ca89d0b34242298589037233e40508ca91862014408c80371d560a1c38687090e16205437e87390bc23a1403c425780a200dc12b4f13870605724a3cb7117be01440508ca9186206e467c803711170fb412bcf6d0df608063ca81bd806e3cd20dcc0a1159a2b4421e804704023c4c12b805f012e062c2b08d070822022c44584671bf606e40de8e7c911734ec2b580a1195234246ab8dd50275158623281bf1bf5095e445843d008e080412b83fb079234ec323806517be0ed40508ca9159a2b4422f83e107c6122c2b08e3b0c5a1ac425d84371a0e13dc0cd8541031607244a3488b8402095c5ef8d09087a011c1fd80651e260ed40508ca90d62341c27084531f9e04ec0068fd484af30c41008411087a011c1e48d3b0c8e02846548bdf1a0201742268fc918ee3c4c1da8acd15a2127c12b8e3b1fb1095e5ef8d011a120a1c6a787071b66093e69d856b1aad08067ed820100d611840508ca918622dc408c8047087a0ed412783c907c21ac426084bb1a0e1504445424f87ee3f6a100cfdb014232a46188b710232011c21e83b5159a2b445ef80511f02341c22e8f9d18ee13cc21b83f71a760f242b18fd717be34246188b711fb60fdc69d843d008e0f2424a80a1195204640288f811a0e3e7463b84f30ad600bc5658acf0b06334c7a48079049e003c009802f0232037c38b84530402108a127cd091a7610f402383c908ba0ed421b856316e20144229845d087a0ed421b8acd15a23a9c259867f0a720634144848884031394271824f04ae114c0288119005e037c38c87111012352437280a91d6a080414581950baa1bac34b87669f3b0284654802f008e10f405e84e703223f0c0a583e90e4e0f2438a8f9c9f03066c2a08f809fb72dc4023843d1a02103c69d83c9092a02846548c31023200bc21e8acd15a23f6c6848fdf1fc2341c09d80570fa61bf47ee4fe1876a359c2e485c71d4d3f7e02b80a1195230c408c802f18ee02f406f87170dfe3f7603c82550b06334a7edc56b00ae02846548119005e160c66986011ab3095403c8d590ba13f666b38fcf1a0d3f5e2e48ea69fab35e42114fd38e0e3f466d98d569f9f04ec7ba8fcd8e1e1f627e5ced71a86353a7e4c0bd1f1d3f1e2f08fc5902a1c327bcc0511ef13f0e01780511eda1bec37c87251a923de27e0c3f707913ba61d7805d03221b9c7744fbf881e0f222b3c079057e09341144245848a159c1054fbd8aea355a7ddc407108d39f61308e7c8283050409682fc9f73139c7cb85411f6f351c7624fb5889e1dca16cc31305b13ece38d87d89f630e041974faf871617e27d6c4950277150409d4fab84f602d27d4c0c502b93e9e21b815d0d0a0cba7d2c1d9031a02e27d1c3c9079615e47534fa18176003c07c82bf042d3e7e27380a1195215040c98f971e5a076c05d8e3518613e760508ca9092a129461881191eed3e6e193877d0c293e6617281ca9f2f064c274814a9f2b1aa46854f9380ce01a417e4e1b837a386a7c8c4a507913e3e27381911e0e052a7c6ce3b1acd3e2e2fa85a30bf13e2609c812705f93e1e08e87770f993e166a180aa9f0706340534f819eea3dfe0ed8f7d8e721c2a6c9c03d1b250bfe08d81d905fe03727bdc06f05f93dd62288f749ef3064471280a69eef02f406f4f758336029a249c4af09253dce14480aa9ee3100c6804f6f80a201ea7b6c11900f53dae7768f698f521c1a423c45f108d3d9e29f850a9ecb0a0478e43258076025a191c323064a356a067c1ff0426033c3744f638b3216fa7b0c59d07c93d7e22f845d1a12341c1438f5d88a206840554f5b81e2192c0794f5986f60e8a7abc1b508ca37ea7aac4671d0637146fd4f5381e203cc3258d949ea3192416e4f4f858609ec2c485f29daf07fc76b4e11892a0efc70880f49e9b1ea43ee4f4b849a01f27a4c6f91a9235b26ddceed1b7601e27a3c025045935b62298d6c81f7209437c40f581f6006407a4f4589ea18b27a1ceb918ed3d066a48eec9e7f119c6fd448d891a3cf6278862c9e77126c06f419d8082067279cc41101113cde6d78c769e6b126c1e04f2f881e34ea795c3890d753c8e20186b09e4309ec1534f1f8166019c17e4f05881e0f2a776c4531d553b7e39484229d933a4c1e04eb388ca14d2753c49f094618b2750c4e7029d04ee270850c825304ec094420580821294788414787d23be2051c047087a0fe42c183ca8143081421f841f01423b8467c814717be028c0c68edf036a06a46848d0718ee1124680806b1d4e30c4750804304f20252750cad1159a051c5ef820501463b7c6848e830366107c21f80a11dc233e40c681a918ee06d468384491a0201ac7538c311d6602d413d8dc5008a0b3407d84951e0a20044028d7b0f2e09c40028ea09d4f) (ReplayFast.packedGroup 6 0x3d340a38115014232a40c681931e853e96565814708062272684ccd319f2067c565846100d60eb47d283e907c20f8c25985890b32341c6848601089e3fac1418ec39d861dd27eec00b00f93e960cf8147022a010c04e8cd319f22b2c230806b076e00cc0508ca904f23f7463b80c5005607f410e80f901e2125408983c10f361e643ce86ef0e721c0c138807f04f60a747d24fdd9fd6334c67c819f159601ac1d680a11952100c73288471a0e342422781931fd137a66f480b89ac710a40a3819f022a139c2708c771fba341a565cd01033e14845654acf87da00cc6b14acb814232a46698cf907da015c01983ad028e04540218acb159e3fac3d587b30dfa1e5c3d1872d00fa01ec1e18e3507820f6412c8251022e15b42b880bb018a120c63b8323029d3fae7f584e11a0d3fae26f8147033e04542738c771fbb06fc75c4ead865e1a1421b4147814232a408a817d18ee139c0a38cf9075a067c756846100d63f7468381930a823d36201884707c23424255844f1e9a14927f4c2831c3d051e08a8043087a051c7564e81826e3a027f2c56b1a753f867758fbc9c3f1ecc39687591c3d3f760cf8e851d593eb66b982149f3f0a3c05b4f5f88961ea2784c70300f93ab60cf8cd319f204541d6817d18ee139c2908f089ac7358c2ba8eac9e6f1c943a88e1f85fe052a669c1150373010c21e81b88f5f3bac2e844ed89e210da0cfc115008602846548bdf033e13b438387251c1e3d7c3d78d070276125409b80f30176031479b47af9ebe13b43838795033e387c21e8cf90852109c08a87af18ee031475c815d070606ec09b8043159a2b4407980f1092a3e4466982cd1d163b4c17e4f91807215d41e247af89da1c1c0cf8bdf1c3e10f467c83ad09ce1eba7afc4ed0e0e067c08a8bdf1c3e10f467c83ad02fa31dc2738f5f1a0e11443d44f5f887a33e41d687af8f5e340422687a89d333f5409d48a980ba113405344ed97be04540cf84ed014232a468380431eea013c02e8d01026e3a62276c8a91c3e067c08a8bdf1ebe029c22684ec9153387c0cf8bdf00ba13b63d78d00833f387c21e8cf9085210945ef8115008602845b88051033e1c1c38487951c1e1bf44548c7702fa031475c815d070638d41f483ed1a0213b40e7810d096f12dc1f044ed88520454062817d02ba3ae41c181bb09d938d601983c11c6a01ea276c11500862b3456884b31cca100c03782fd027219a407984db092a13b27b8c4e509c600cc1f683d900f603fc7ee48a9833e1c2c39c87071c1e1c945ef80a11952045470f804309ce22a47b88d071f5a3e7a454c19f0e0e04545ef8f5f1c3e139c0a280a101263dc40e488a89ee310f467c83ad084a1ea4229844d1a12340425984031e29067e5b88bdf022a067c7afc0a1195206447f08c769c3f2f7c08a8043014232a47c88cf91ee23d7c63b817d018a3f847f28e1f0e0e1c2c70787391fd2341c2a0813b03b638d624a8e349fd304547af8c771fca387c383817d018a13cc0ae831b1fcf1d446f64fe5818a05f4229844d08a234246808d07076e13cc6b38eb902ba17240e0832e9c3f387c7f0c17d014232a40c6819b1d7213cc6834f5f875a3f84683845109d23da47af4fe387d2023a7afc0a1195206447f08d070a8213a42288f75009e002402e8f971a021c943ee84050a4a12ac7af83e09fc32094680844d00ba139c0508ca903220eb47efcf69014d3f761e083c307b20b0c24c855d1ab93f2620d808e9ee304540218f711f913f6e1e284951f413dc65ef8f9119f22dc40508ca900a23dc468384511eea3f6638384e9075a1ea27b8c11500863dc47e4cc7702fa025a7b8cbdf1f2233e45b88fc91a0212cc0508ca90322139c22e83ad1ee20f7c2cc8d0908a63da475a4f719ee23f260508ca903220eb42268eb51f831c1c6cac4e70f51089e1138d949f230454107c0430373103c7c84147894a3f0208ac20f028e2b44566805f007604541f4808b037233e41208d01011204b473e8fc91a0e11241d68c31014232a424d8eb102753f5e6fd83871c813f2623281c51bf53eee29284ab07c13ac62708fd4841f2f7c08a83e9028e06e467c8c31014232a41078d0100ca3eec68384510336126c09d854109c21f3c6a487c10156149414384ab1d62342271ec45f1c793eee1078d01104a051a107cbdf186206e467c849b00ba208c3838751041e003c7d8c28104e1083e0a3803b186206e467c8037075a02043ca86e701c60f140fe82bf041e15ac6698267045d3ba620282408deb1bd41e0424188c201941f1824107c1045608a8d01028e30c40dc8cf9014232a43e28d07104b01941db84050d61206e0328fba85ff003c1384115828e06e467c8c31014232a408a82ff17be158468387c5893606f437ace470275157e348854d0a2513b629d881b0a251276182865085ff06e467c8c31037a20943c9411598ee04545ef849d05fd13ae17b8292893b06e467c83ad18620284654843f08ca341c4a384e91dbd0bfe0a3811517be37ec02f803b05fe041474042ff9bf639041c3805f00762b34568841b1cfa022a08acc3118ee06e467c80a119522b2c5678191089a017405e80371dd2029c38387090e16020439287950f461ce417f894702960b0c1ec84eb09da157c1e0849d0ece18543e286f5095a045406e81ff055d3e560ff86e6828f)) (q (ReplayFast.packedGroup 6 0x8aa408c0b3016a063413d8810a1b7119405950d98a7a435e2218470a1ab11142218d20a1a708dc2c8c55d0b2143460cd9082a19f11142ff8470a17b113485e4e71887239c241fc83f0d593d3e02e8d490f3e3d3c05450cd863e108c3ba87290dde3962858c395055942462a99090a007105c01d8455200642c2865c4e702ce052a788c03b087a3c424f9c1730a8213844f94dff9a8e35ec0a6826f031a37fa864c60d08e2431e38985d0a18b00cc1f883c0a187017c860ce41217f3f5c81e4fbb89c21f046a485411eea066c0278fbaa17b1e7c6a4805d206a029c255904ca1773fd411050b987fa11e2857c057058542b61e08e470a15428e3cd88090b9d3146857843f214631348568c47089231442a98db6a16f186425450b58b4611ea856d0ad18a211445d38833087e01ac05a8387214631341fe8ddb07c542ce21c83f5079142c621d840108f142b68518c4d0aa60ff485650afa14610ec62650ada146313421d90a3189a10fc23c50ab836a20ca358c3b707ee1ac2854c06b214f0edc35850a38882311c2238ba700d611a42218e65214542961fc8e70a147312c2228c50a14304043314f7b88760c927b0c06f1ec101b60368f7aa13f10f41e4509d88aa115c25c509b837e057a7f6cfed00f542561fe9094a133015c1f6807aa12f015437b4e578092395c11850958966135a3ddc7bb08d9424e035846107c13c5622f8f149c631d84718509188ae11e2847c4450c0e11ba846c04901ee422e012822ea113063408c81d8a10f12ac842c44d206914b60d08eb481db14b41c586be81cf03b4073802a879f15f402683cea1070144785807ca10301ac4b2506d81de41b2081c107020600aa83fc3f1006601ea83ec447015141ee2f483e2a0f328cc0288a08908b0adc15e8844a0ef00cc0188aaea0eb1ed423750738f260f02838c7290f7541be724814a9ae70f0c6b98218a0db192c16d40a580a20292835c8390fcd41a602e844d0159419e23780372035127631a849ca0cb11042375063886a10bc830c65d0cb617ba82fc05100f9417603683e2a0b701240785059818603c282bc60d1ffd2b4615480db0ec22b4282acf5d1a8a36ba829ce8b011941462228772a09f1834238504d831a14c2825c03b0111412681183eb040308043db504789c2110c3d4504580ba0b0a821c3870525410621d80969f87058c7e1503f887611ea81ec089011608f40a0503b88b611e281cc6a90a4d40de00c8096a06b01741ec503380820fec12050319c96038c19e8510a05f1a642884f2d89ce3cb2816ce470a2140ae3c387d8a0531cb43ec5027836e07e2812c3c11c8e1432811c3eb1951408609a901f859603c280ec05707b1406e6dc83c09ef304640b180bd01be1c446a48d471ef140662748e1e8ed700ec3b58e40a02f119c7205015846e096a090c1210aa21c843f750138056374412182fc8cf319e433d8436a023005c0108230a01f0a3c0d980b6a01b0a0c139500b89c21dd2804c3eb08d9401e33a8326a00b01ac23080b4a00701941f084c501110e6e364836f07351e3621c8e9e86131b5c18486510f1a0e6a800c60d01213ffe223846f1a0e02a2714c4e11c513f7e0d084e91fbd3ff629e846a96e32dc40484feb82f23faa7fdc7731ff320042e94ff788621af4297838b0d753fd6101823904e13fce37e8e349ee33b74382476980ae13847b8474b8e961da2789cf131d7113ee27d83c09edb00bc7b64ff189e63fbe0be8eb89fdb30c4236412b827e04ac17e4feb835a07ca785cf0b0df13e962118f4d9af2142a759c177035a3ae271ec465036a02ca6bbc6270b95341e38787be9a031dcc3da4cf9817a139c7784cd38322029a654c54b08d931de5ef87478e8e202a618c7030f7d2f7e0ff821496e31e8c3dc4ad18f7a11ba566c1b51d65204e6a4875a87070a046a48d7b033f35b40a3c00b04e104561db8e3c814333e45b8814700ca04540b080a119522b34568819f19a61094214816718ee031475c815d0706101c40983e107c6043c2ce82fc8e9f00e43a78d769597007c0464147828e30c46808d0717be113402e8aca9d6f13cc0e74d098ad637aa683cd01075e33e45b8803b022a05840508ca900be025c21284271c8209ec0b881671d6e30c463b80c5005614840fe8ec6959704540b08acb18ee03146b48ef70636137c0ae4cf999a604540b080a1195205c4618842902ce31dc75c80c502ba0c6c0c68f4d19a610f467c8d0907da340408a8161014232a40b88c310852059c63b8eb9031a0eb42128d069e9b3d0c5ef4d0999a604540b080a1195205c4618842902ce31dc75c80c502ba342418d818d087a33e41d684251e862f7c683ce4f00d6341c2a084e11e993d0e0288dab9bda0a04377870d014934266698d0100ae0284654811502ce31dc214816102e230c4062815d0636010c21e8cf91ac62f7c72785211a12341a6b1c44d1ad1342627083ad0f521dcc37d87931c69334e08a81611b0e067a565c1150142059c654425d806611341f68eb51b560f0a113c649044d067e6188147822a02840b88ca8822b2b3456881150086067c0a38acb16e2017c6c38095084a109c7eb8cd3010e097413c4cd395962dc409b811484bb098c12e821b01860bf2565c19f1596118403583b719a633e41d680a1195234242148d631f4a0fa43588d070a82) (q (ReplayFast.packedGroup 6 0xfb420a88b1090e33fc1f6845b087611ec3088d11008641040be8d7d015e0a0c46e4d7d89020e1c27581ca8bd310ec22d83fd00d643b46be883308f60f8c12183870bd20a4a791cdcb1a16121c67f8f2307da34148c9853b0aa6343c24d817102761f6439d9113031a066c4198be4a327372c685848719fe3c8c1f68d0508aa0fa421d84789e47372c6858f23090e33fc01985531a1e126c0b886f49e47372c685843b1e462f948c8c41520753c8e243825719fd251e0b189469b97121c67f854b0e3630dc021848719fe0fc41d68ad515b23c8c3db87b50f721e543cf86fd1b961dcc27084e70ed2343c63c8d051cca05f4062804f1c69463e0be80c51c693c8e2368dcb888e110c2208be51a1e3a146824dc987e243143cc87971af21ee46e4471b8a960fc4019849b023205c46e587030e363c8a8c6c54b231717fc86390cea313139c77b5187881e250a8c2c17d1c9d460e8ae8be4a30315ac8644f7782c63dda8bfc60d08dd45f60bc854b195d45ee86380908c6f183431b4487890e34ec2c18cd784f23602243c3f707d2360466b80a1077a341402b844120021edc3da8db30f3e42bc24383d8a2f300c431bc25521e9121e050860d1a0a11041d78ad515b209e410687730ba2174c33784870c6e15743d687f30aed45d62048d3aa2e336cc2e84cd7a2e2102c7388d3b19ae15ac018825522e645d4688517780f2002c10a517585062f7c15387410ebd45ce205843d1ac945c621e85fb0c02344422c840b08f545be03586b0a2db14f42364e718816160c738516b89760f7a8b4c3af09c2459e2248772878f15ac1e34eb389e63aca7a0cf410f691eee28684431af21eea7ddc4511f75459602083fb0791458e0c681911fe231e27d6cfad0785457e899916316ed44ce89980a103a6457c1f4803b1dc233fc1f58d0500ca36828b1d1330142074c8af83e907e233fc0238dbf22c3250c13c515f995e457468591339dc244cc67f515d8502111c306846f1ffe1edc005875104e1456e0de811ea2b3151423647e580a21f928abc3ed20691f960cd84510a8213843f251558aa63be42d18476a2a712cc26c5151888e32a28a7c451014d453637d87511ec93c26784879ca2671054899514588ae11f2899c43b0bee343c2288d651a2207ac5bb84e1075a3daa887c55908fd3ed62708fb4914f058421d8d05223605e461b8c79017a17dc6878281226517de22b910e83d700ec20c81eb011e229c04441eb8bee07ac687811315ae2b6c01d8f7b08323b5c5f28161009e019468291451f0232ba2fbc419007617da0f5c11315ae2b6c01d8f7b08323b5c5f2843b1aca34440b0845708f611e42fd853b03d632bc8a685f7811609342fb514d850e114c56a8ad9009e01946b68d050e0e1c3438583af1b661ea43b088150e7217442e984e509c60a9c89482a90bc2076c2ae86370ece0e4411b81950dd5229e0328d05228a32bc0278ad715b600ec20c8ed717ca10ec6b28d11049a099c66b8287114e35b4687870d08ae1d8423d85fb054d451656b8adb00763dec20c8ed717ca10ec6b28d1102c2446c0bc8c3718f202f48a68557228945366b28d1108f2115c8a2cd0f050e44ca2fbc03b15b62b5c2fb8be51daf017c74e87df21e117de2fb843b1aca099c6888cd7050e3dec0b0843b200642446828d0f114e32bc88d8179186e31e405e9132914f0a1c0cd8ed68bef10ec01d8adb15ae023c71f808b17ca018c09e8141212235946578d0f1a22066c14388a7070e22ea2f8c5f7086217c20e6d145039a1272771d04108b63b8a769c0c502ad0b661db806f1da503be32580ef05b1452e3188651861a19428a4c55908f9451e3a286eca28b18d41574eff83fe3bfc2e851438ce20c9a35fc3890d7d450636486ad8cda1ab289fcbe50342343a89ec03519f11dbe3b782ae9f0b35ec1394ed788a63e1476b510988a6442289dc7bd08e10c263178308a27319d4356513787fe211a3b8d1370295016602c805b0ee13d3e2268f4ea26f107c05351358e26174a81ec8390e911eae3cb87aa9c5b06a40bc8e2d012e007c21280b28fbf0e1c81e45e58bca1f7c29147e58fca1492899c1a11b5e351483450e989ce0c7c8748e7b20190c6618c82fca2630d4c1d2512f8156204c154512d872e1a5436f512b8a7614d2894c2a7060e0aa26c6c0890b76021a31fc25f0b3a3632162c2c50c7e18e42885097817e03f40a5405380a6425a893c06b005538e60898e38a24b05f46c3511d9dda0a1c88e5123903a41d66a490748a5b114429651218502447e40e911d90260a9a88ac0452229446e21d8d88a233152c2385117808a09dc04c4dff89ce0c7c874800f1bfd445613b809ca22705c46a850eb872e43aa87ac05707de43d2888c55908f1443e2ab8478a1eb43d4048510d86260b52885c45d1df1442687e80a8a20f00640ae510580ca022a75fc31f1d7d440e680846aa20301640ca80a6a1ff04dc0474f0b9e1601ea72ec0171cb943f638688150bc543ee2f088178eb2205a87cc455080201941f147e58fca1c3c05350b988aa42e287bc2c111e543d6618807ca1e7139c0c8814ca1e3017c24050ef80763502876c06b090143ae34a83408843108400890e9063e1cac3778274a1d30c7c0b6814ea1cf0c4416a50e5830e0252871c1731c3143861678228a1bf01ac42350dd8ad6) (ReplayFast.packedGroup 6 0x40ea89fc4df0d4e063489cc5530a6943ce062817f00920b3c07c4f4589ee3d1256ac05f15a9435e2a290d6a1e30f046dccdb908e543863db90d8a1a31d643df50c387e211ba85fc465036a02da164c2c90455427e062815e9e3f371478f50959cba02e2746c44f1d1941c68b487b49f5b00e47d6506d87fa455275fc16d1d7d3e8e2078fa29f1f059c7c74e87806e3a1a822c45121a1408e22090229ac701746b1500b8886402a7dcc1671f7134fe3008d3e860b11348ab41cd860a073281cc16721e510860098420a06b154c84a4f79805e3de2810c03d20413b3e01b8ecea03f0dbc8a0500f889a41121bac3752271401e1ba90069f1b119c807449389de124a725c16b1c953a2674483c29eab11940e2838901713b36023909e9d3f10f476645c7862641b22bdc5c70af524ce15882b304e92436499890d0dae24d2740ce8108dd3a761f4908e9d0336e41e14dc987320aa26dfc267011d149627085249b6f14fc81c4da1807a3a02688c139203d1db63b685ee9a1f01248704d0b8a9211c2682c4470c1a33fe7ef9118995f126c7c84c79808e36fa06ec11901b91e36206878c986f10f446a4c0980ae41fa5f2c20119512dde22083ef215d1f160b887c495b705ec19481ab02ad2b660d684f302f6056256bc18906492b5601e8c0891633a7482190f0914f0504046487780be3682131c12f1c1a098c7aa41eb83d6121c20d8b768fbf017c01d80970ed6109485f446d88aa0f820f5c1eb08da31e42438b7700762b6c56b87df1a1610ec8488ed7227e21dc0e488b090ef2b5c56d87df1a16121c5bb803b1ef63b5c5f29003114d1f7e0f5846d18f2121c5bb803b15b62b5c43b8be50fbe06340c8913f195e155409e81f9011e022418a8e8b06f60a0446e487783d611b463c848716ee00ec56d8ad700be022409e8137195e30dc86184651a1e38dc416d071128d1f7e2438b77007607ac458846d013e20b43ef8d04905b01944128089027a07223efc44703d601740538d490f6a45fa0f5c1eb014211b463c848716ee00ec56b87df195e20b467f83eb1a0a01944128241108e3a046878be51a2230dc0b180bd050e4152416c43d040a062c77047df83d602842438b77007604f4047808904ce019468283eb19ae33fa2c5c061213a136a236c82d02f232bc3ef8be503d602848be848716ee11b468288251a1e21dc8678db688db11b46e4882d02f232bc3ef8be503d602848be8161090e2ddc01d8adb15ae01741f58cff076a10f484f8e9f0946127c24a856b1f9e343c7c6918b1a2111b66e4882d02f232bc3ef8be503d602848be844702fa30dc0b0848716ee00ec56d8ad715aa2b64654846d0f6e1ed46878e0f0f2a35243cf81bd220233fc1da843d213e3a7c24a86470a26143434b868d09c6209424f8d051f1a411481a8d110b1635726e4c82d02f232bc3ef8be503d60284223817d186e121c5bb83e919521edc3ca81bd1b9121de0cd887683d7121c0f58b76905b121c5bb8f7b105a0282899c3eb0ead3f7e3da8d490f6e1d441408147103936de6db8d10905b121c5bb87df17ca44cc6578447105a1edc3069118905b121c5bb9133195e152c3a884470c1a0a0423882710f6a002c4164db7890e206c5bb4877888e1edc3da8d49014e0034823446d995e152c0cd8db708d214542ad844708da21dc71cd0470f6d36de223848716ee0fa423687b51a92029c02e84051a091f7e2438b7700762b6c56b805f0ac238b46878caf1b6e37ec72087df07d238e47bd80a10a8a110c270848716ee3b8467f83ad1ef63f7c0504e39890e2ddc6db8dfb007638b402f8ad715b639043ef83e9195e1584687816102fa30dc3e28dc9882233fa6dbc48716ee1584687845b08c2119c0508d051a220ebc270860721b23d7c3db4d9d82b210bc0594d6f8e821d4a243cd6f195e45b45f29159090e33fc6db8495093630dc0c1813303e607ec07a81b31b3936de6b78caf22da2f948ac848719fe36dc05083f1006643143ce87970e061ee46e490ed1a1e06d471e8e3903e537266db80a1090e33fc86287970f7235bc657916d17ca05846e4853d1a1e42ac8008d04a2db121c67f8db70142458e1f8915ca2bf1eac0de5159890e33fc6db80a107e2460c29d848719fe36dc05083f11ade32bc8ac88331a0a110423687b50aaa45a468751599ade32bc29d848719fe36dc05083f1075a06d40d48d0f18f2110c2748fdf9a0211b26dbcd6f195e156421d8db7090e33fc6b78caf075a10fc22d845717ca343c028915f02f23f7c63c50ed888645b2791c4b308063c5277cc06b1e6938de22191589b9701447ba4d7d882a11ea6b7cf23186e010c6e58d0b1df21be46a48d6f1a0a17a471b4d6f9df21be46a48d7d1b96342c21d84151b5234442258d6f20762f926d4c4591b513be62438cff1afa372c685803321da2f9402891630e0e1c243ca87a31df234141f6844d00f60f048ab8113092a12ac20a84d89df3458c38688150e0e372c6858d7d21da2f942438cff08760eb422a83fd08ee17ec3088d1108a60a1c3d485e109c2162477c8d0ea2c7372c6858f23186e35f48768e3797ca01447ba8d0f22c638da876c43b232135f66e58d0b090e33fc1d685531a1e13846be8be51ed301442288f691ee935f6687848719fe3c8c61b80431b96342c0e9904102fa31e40c985e91a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x18048088c4323cf47948f1c17d2307011413b8094a0230eb42708541093605c42868fb50f9d0a3e1d6828f11060fb45ab8b8b168e112427491930eea1ecc2fa87cf0dde1cb413b9183077e150470ac1670a19220e1d68cbb1706349c64284e9054a310c2fa8277031215040b3855b12a517d6050852102c90a96019849b11ed0a3e1d682a5051e0fb45ab8b8b089213848b482410eea1ecc3e78b350dde1cb44f980a104ee0b3c8c1856b20210a3e0348067003e15ec2338cbb1a4e220c70a813905fa386c1478ed31fde0ca46e38435014217d42fd91d89c2b05f40228f5b20b603cc16684a11c3618b427b8fee91072e0c6938cbb00ce00840228c431c2a220c0a18265062608bc7d2c56b1d9d38561d6818101421484270854109361a647d2488399760464441887f04ee05bc05042a5854a0fb45ab8b8b23ce478c59a817d0272385488a8ebd0141479e02291e3166a03140be905b059a385404b51e3971609045ab42a5875a32ec5c18d2723ce0a940be81391c2a44548f44e15818a0114213842900563fbc6fcc2071c350a960898cbb170600cc23391e3049a097c13281431c36032405c827b1bf20a941ca80a10302385488a4df98eba1d7c3a886fd1bf209c28f1cc43170600cc65d846723c609dc05091c123b1479e6938cbb075a479c62180c502fa416c16791e98142148475889f2a3cf32ec6938467075a04640598883031a09dc0508521072a05bc0ec8ec10e6947968ec80a0a3c7011424d8113078a15ac115822d057e0c4c0fe82071c3602e413d82710ea61c540b880e4a383182c695512b831e0fa401d8e3f0fbe43041268267188f10fc212846508ce026402f8da123be0eb47db81ff0aea00e46238215198a34cc6478c4d0e7a351c4a34fe189d23b127dbcceb18d6327476f8c24858b13a40ff919305893b161d68fe09d7b45a43e789f2858b1cf4763829f17bd09b627087ae848345a4270854102e2126c762418fa3a60fc41f5824123c2467c146818e84a7139c88c81c3a0a21ed20c7cb450c1a286c50b81c316c600e47c8857503fe46f44008805100e35ec3a087391af23c7413a8bdf042e09f413f831f04a60a742a584e702ce126c0ee82c5031e35520e1cb450c1a0eb475e827b0386013c2a584e702ce44ac13b8fb704da2ccc1678189202216cc4aa426d89ce0eb401b80bd093614343e78d470dca09b47254fb780423edc80c8b32a257036c0b28b6ea03309dc6874fb7875a126c767850d0ad61f3c72e877304ee14820e1c465038602e275ec60d0a96139c0b38ebd0fae143c3488b889d7b1d848f182a8838708345a2860d031a07140e182331d7a2ccc2a581671bd614844688277059e06244a6822b12aa20a42d789569d7b2d140b180bd0a96139c24d8fb7219508ce12f82329bd7446475e87b4851b18341f583f108ca06fc14691a9170e0fc41f584f31fde2ccc01b860d0506470c80c8b630ad60efc0228171225637ac12682a70ec24702895c7b7101e433c89585e2851b479413d828d19122d8a8f2c1bf08ca02da146c4f3037e3fbc5998171008a09ec147828d23ca20044058d7b0ec609cc154831b072a388c0c08b6ea3cb00dc27985d10ad60efc8f182a90eba1d446f5827304ca0c6c17e80c902bd478e1cc8b889bd702043a88271001e07f46f580e2a3c30fa412091dd88ca4302895c6a722554066222860d1aae4324400853b0fb614d435385e2991347748de424187d60fc48e98241233e2e1430690d70f6e20b61d690468483474c01d83e92182109404c8467087e1f7c0b08e3f04ce017c6d091df07d61834120882c988f00e42ba8fbd0e8e0852120c3eb2386326c1f583ad19ca09041418193203120b66238cbf1a5a322441690d6a3bf060413c51c38506470a8eecde31e3923de08c894702c602f447b4edf89d23b7c4a351dba3ae0ab28ecc9f30d32375a8ebcdb30eb905960b290cca38b05c48e251d58d5227828e9c3e923a3437c2cec46100d60f8c2ce9042a39f03140be80f2a39b09548e5c57518ee46f28e4c18901f1471e062817f20b50b2613b82c8a38b126c09d51c39e3a378c7de509f89e6427a8dec5750ba146ee1f883e900d6437c732846100d60f8c2c483ad237646f4222860d08c201ac1f1858916b20a0c2f0881523831ef488c51bd888a18348de51bb8c1a2d6c8dd8b90a08720cc8219004a37f36cc7de51bd8506138476151bb9c72435a8dcc2830bc146de0e581530055430602f803b2181460e02284e10a823b3c59a82cf031246dc24a918301f2064c05d90caa36f0f1428580050d1609d418d83669da705f476951b587320ab270cc1730a8227cc3e88e18a3673c7467751b180be00fc6e84f4780323d1a8d7c2b7057608c27a5c04f1e963972733c7c519d534f60df8e671a7946b632e865f00d60f9a8d5c4e709c22d22724c1bd1c923cb28d4c44508822e1a8d3c53d0a922e4a706c12f1c1946962a48b5ca34706f460b51a1888a110465f519f87e20fac5aa519d80ce070c25a80c3024e04428cdc53d0a92332a8ccc44b2039465e59a8b47128e2e2a8cac443232713a43b94e57859e395c1158113049a01fa8c1cb3521e62d1a8bec50f22db139c2708c8ca2b313a40c9814ca2af0af415c815c848329bc1f483eb048231a2628c44518a145561f5846ea0cb0fac83251418ab2) (ReplayFast.packedGroup 6 0x18048f68c9d241e18048f6805f026a399c6d08c24826b483c30084650ac237ec09a818d080e482a907d1bb19d9482e1d6920b23da338c635844b241d482e6448cec9f6f00ec1d6876b1c8210fc21284650132482c13c818123763eda90ccc8f243234ca911c60123d9488602f8da0a41700ec905521fa33a1e6a3a7c74f1e39467e8cf879a90f3119c909841b026b00ec02f83bd218218743148dd110f22ada092c1350249487600283c0a3771d5c8dd879a9b9f00fc20d8dcea3f700548fd521b89ce4142275c2f309d5486627090cc9e6717447448f331001485e6bd8270a42b0df41a983a0a427106c908c2671c7d483e27381671c3d483619f81cca417026456b8278a4130adc15d822ea3f7106c8fd48798b0e15d443c51fb8c1a47ec2339202a3ff09dc8ff42d5843e0c441ac82d4a40f11949005205883638fa901c6131221480620d90c0a3ff062404a51fd8e4a432a8fdc03b00be430442b8dd0a3f3183c6e451f78f6e1d448fac1ff1abd234e20d88d2a3e716248dc4d938836364a1b2c38d06c947c60bf815ca3df20543b087511b6609c43a487a9001613148f785e2914f0e5456847498ba209c415391290016080c12d82c30e921fd485d4125859a416a088c41b114d030e09280c3022147be28e83d8a3db00e48f0c5751d11476e27391d382da43320b2c4e702c91f7e1c08292802b00543ef91ad23a628841f68af4a3a70fc41f58a1ca35b11848d647df802a0fa402f87df007638fc044813704ce298c55d8c77806e15d4441d19f0f363b3a3efc65f0cba0fa402f83e507d638fc6d0860d049a099c52d8ab3006e472a0c7cc770ba100563ef818f002a1e646bc87930f36474c4418745237e0fb46238ce2a37f2d948ddc039233f15d48cec809051a1742441c80911053cee0b38033023202f479d512b84ee028249dc515041a2e0c49d8b8c9cc711940df8e629107220c89583ed1e0634aa895cb570e862d1c27391c102ce175484ac3bf0a211d0e0df84f322ee3fbc59a91c10e85220e81e83ed1976220c69389f3238a02848f18c42a07b2e0c8b48b8a988f00cc12a8c46a02b13842a0850a9c2b2d947de8b8c8fbf0fa471f818f04ce093400a879b0e8a1f7c55b8039188f15d45ef47df87d238fc0c78267007609348608c470fbd24ee22584c58c0220543b088090506174c2f185e1054e0aa4894901f207a4052146c6ef0e8a2f7c14f8f1c831f00543cb87b90f3235e43cd8809031e131449d83f107d6467c30690d7170a0fc41f5919f051a2d1430685d1077e152c6cbc4e71c2924ee8dd84c5831e478210cc27b200900561de801505de0b8c176861d0c52063c54c8219143e0fb457983b700d637440228043156e161c1358a5f028609542ba8119127508661f4805f007638fc044813704ce297c6578ab6831f0fa41f883eb031e281450c860d21be0edc0358e6514523744512804521ae28248df87b6831f18a430e83bd00be063c01d8e3f1ba2099c55885870aea21620c7c05f076e00ec6e84015a3a6063c89583ad043200541f68cbb23da321427385f507da131467182550aea365c6954f5597be1d1c2ea4d978c160e648ed8f26898b0fb423280451b2e125424d8c43233a0624167911501ea03e4214801f004a40641198f55038a14e426285349b2f059c273803307da11941e291ef04ee059c84a8c430312365c4a950958ad6059c2738119017a037c38c87110e2a1d846a387d31e5a1444286818d03ae173415682a9049a09ec84a51ef8a76143469587d70c160e64348876107a601dc15651ed837e13cc7f78c430232126c76781711f2215ac671828f01420e5434c83d31b2f153469543d383c21f44289401584320ef41d68b8316ae00546cb8f9122ee2d1c27383d30be93e863eb88091e4d0f4e24d8b35008645dc5a384e7092a0ef46cb81890aea00e41d681ff23821754400880510121dcc3a083d31f421bb28f5c60b171d45de0df84f31fde126c59a401597060eb48bb8b4709ce00542fa51e98c023fea00ad177168e059c106833504ee005459a91e7859e06244a68829171e182c1cc8f030d221534403880d0dc5005602283ad006e126c767856b017a059c27380150a2247063488b8e802b1f3c3e98d790ee61c541e980e3002a0afc0fe82309bfb182c3498dfd0ba545de0df84f31fde2cd424d8ecf0ad60a3c05086990e8705c43a185130fae20247818b8e8e8715345c7428f89e6060413b8e2302b20ca406482331e8d08661de83ad051e08643a183ed1b2e2e2c5a38039058b15d422484e9058a1eba3a1cb830e7b338c01982550aea2f7c3a08805238246f2152c6fd22ed08661de83ad04320fb46cb8b8b00723e442ba8449092a126c59a8e6d057e13840ff87730e7a085a10cccbb1706349c671803304aa3e442ba84950a82126c6218043018a05f473680f3057e044c10c873d0e861d143a08d7b0e721c044028079001609c48de85d5054214240f0428f875a0a3c31991e7054a0fb45ab8b8b168e064c27487730f661f3c39691970a82059c4f9917d1da20284345831b06c309dc167818906cd0a9631983ad19762e0c6938c85032613a415287a90ee61ecc62187350f9e1cb42a0816713e645f476881dd01421a2c18d838d04ee0b3c1b051e7a3d20fb45ab8b8b171a180412091e7166947a665d8d271a52)) (q (ReplayFast.packedGroup 6 0x11245c146e996ae1c6c3ab8a67171600dc59a8b65075a13845328773168e1f3c8f186e894cf00dc59a9185168e29960b38037166a2d941d68165014224ce13b91e68fff02843e4c69923d11c6e8f5871a8eef1d5c5b283c31df20f0424a856b075a45dc5a381bd09ce2cd454385f48e371d5c5b283c3078212542b58b570e362e2c0de8b35150e479238dc3ad22ee2d1c8e086f389ce3fea374c9f301411b8e20192028dc301ec03e8113049a4232063c4a1018d1aae305854d0dc51a3e3a887a92176139476e40d181620054068466f8bfe4782262c53d1c7211aa241c16d1bfd0bee257862c826b1a1419840d181a2131409a82fb0ce20eb43068a85150200cc6508393a11e1edc3ca83c30ada43143de88150f6a36cc3a88761088a15c433742fb8ce20bec77c8c9a85f717643388a81150a18340199001088243d43db87bd0f6a1ee412c82510f2a1f8c3cf86fd218a0f0c80e90af181215c42b6848301fe1c143fb87fd0ffe1fd43b387cb0eee209c25686ab0cca328c2a183930dc1034609a84c501a21a3c306846f0886423c0358ef905f51a3e262813501a201ac3db8ef90d1e1e547d490c48d1f111422182fb9cca3322068c60d01a24004239811f8a923302068c60d00661edc3de87b51b661d443ca8761102a43141e184950ad603448d0811f05f6468c54386af194d0bee01983c30ada15c4862879f0d1d047e8d080330f6e1e541e1856b218a125417d81bd150e3072068c0330f6e1e541e1856b218a12546d9860d075a176406891a3150e299c2e940d180661edc3ca83c3218a1ee437e87b50f3e183422090f5203a42bc60482590cae03fc38287fd0de6034408f468f8c1a0eb480e865706db24cc33742fb80661edc3ca83c30ada15c486287b50f3e36cc3068aa7154a32fc65690f5203a42bc2e984830e0a1a3c76e40d181a2015c01987b70f2a0f0c3dc83ad0dd20acc17d40c7818e124a09ac4c5026a183438d8dc10ce200cc3db87bd0f721e543b088150dfa43141e1863b0ada0db403583ad208e3994532471b8c1a370426281350e3600cc3db8795078615b4862863b0f721bf43de88150ec20db43db8671075a1f248238ce48f931edc30683ad208e1f2238dc0330f6e1e541e1856d218a18ec3dc86fd0f7a20543b0836d0e351b8e1cc86910dc51c6e28a87b71b66383c338860d0f92152c38d86af184633440c48e4f18d2139c0b3850f0d2233a23e4c0330f6e1e541e190c50f721bf43da879f088243d4604901d215e045c331c6630f921c12532cf3519e104d62628a650269395e30690b098a305f406280571c6904d63068dc10c1a00cc744856d0ae21edc3de87b90ec2205437e813506db11141b641358c1a00cc744856b0f6e1e5486284950e3604d45438db30ba60eb472b806b09fe1ea422186991cca343209ac795218a18346d985d3075a314409a51b79b06174a532c4c50c1a37045328ef91caf18343db8db30ba61e5486283ad14cf148409a4a6584ee1ee437e80330f6e1e541e1856b1e96431424a8e570bb246dc79a80330f6e1e541e183ad0e36411c5328a6705f631128dbc7b700661e541e1856b0f721bf486284951cae3c8c30687b71b66174c3ca90c5075a1c6c34884ff0f521104624514b849a08ba262c4c52295469602291fea29718348a588090f7a4694239514b9e062d7283fc53d16b137f61cb8dfc898b1314306867120fe1edc840cdb31e062daa83fc4730a9e2daa821c3990d521b7a7fac06b09660f9a7dbc59907cd13163068fb7098a38dc8478ff508dd131682187bd0f6e08341d687a917ca411c27384c517222d2c8c28b38a08711142218ff5a3523a145c84fb78c1a37047db84430882107c3db87950ea236cc707860d0ba2174c2b5868b037a410c1e0800504e209d413d831b20fe0d847fa507f96662cdc2a5850d1d4a059c0df8b28a08712548218a870a421a647918b72a0872ccc7918b369feb3be42904fb79f6e001401b87b70ea236cc30683ad04e209d42e987a904f60c6c3458ff506c21a6426f904709ce2dcc69e8b409feb137c82384e7166e34f45944da19b4208ba7dbc7b70f2a0f047d4cdb30c1a0eb43d484ff0ba52a1e0228277150d368601280f895930e5414182a8950f0624167896581f2009411848d382fa3ea243cc5811c751e3e8a587498ff620ba338c60d23d919be141900d0ee6174c15491290bc619c419c84850f1e0e6a310c461210109262309043049225921b6c795218a1d446d9860d075a0a0c499827104e646e43d485d322520aa47fa800b0ce20db432a848520fe1d9c08b86ea85f715b42b880330c1a0eb4800844121ea1edc3da8db30f2a1ea43cf85d3218a12143378f71215d04d627f87a88163005409a80b1242646ec55d40b1826a00543a4862105f20bd417d88790076017c149820b0ed63904058842d08ca46da43cc2930076017c3b58e410162109421684650132072c0a9821b24091d26306901704f61d246449213150d1d2680b827b0bb218348d6807310f21d2422091ed15651d26306846f0f6e1ef43da8db30ea21e543b0879f0eae1d245594879a02e09ec01d91ad00e621e4290827711a521e6306846f0f6e1ef43da87610f3e0e3c3b087511b6608341d685d104e20a9c8f7856b03fa09345648277045904d68fd801510f2484c7db827b241e) (ReplayFast.packedGroup 6 0x2fc37c83ad018102fe0c4804313ea0eb405f811d18d6031471a879301833ed48b480c0823b00cc03d81130326053c0b387930dea351c24a8de5219503069078ef919c5015602986e9029a00cc02a80a101821bec70787810f2a0f0424a89f3072a05cc34c834306820afc18f8e6d19190306374814d00a6015405080c101420e5401983ad09c227cc0b986990dea38643eb87cf092a063440486ef0f0a1dcc2ea83430a4215ac15f8ea50dc209ec0a340c9872a15044f981731b3503061ca804300660eb40b9869901823234062817d0192044c079905b092a0afc1e083430f0e1e72064c17d018a010c03d804f00ae349c1db8461080600ac1f0894f127208742608e6c81830e54060869902e6059418f83410412394a060c07b0012015c6938ef921d234ca02ac0330e860ccc3cd87930f321e74005804f00121bbc6a38d790e0601fc24a80551f72478c03f8495202a1a4464840558312445421291e3191a432c0c68de10171014e374814d00aa028417080530df6383c4f9405385c20e544fa803301822974530854113e605cc34c87d70fb21bd43c2873b09320d0c1a090e303c20dcc0cb811d058e1d940298c2f0ded03063e282e080ab27d402a8e67184902fe005804f00ae338c2308ef9080633b41f186011abe0a0c227858921f501561d682e100aa0a3c05f86f90f8a3ed406040bf830244542149157084a09dc01987c514c609f42b58f4b017e097c1328e1b02b202e40ad80c907020bf213ec3c31d121e4c30080c1a2d2313477c8c42817f060488a842922ae09dc0228f47059208b46fc815880ab0b8401981450326015437d87010dfe383c39287950ec21ce44a390cb07820f0c2a0816722fa297453080bf018212642b681db03ba1a342e68767023a0e4419186eb04fa0a9a02ac2e10326051401987c50a82059c52e8a610dea126424b831d023a045c191807d001201541b090ca864700cc17081670dea125c24c87c514c229742a08193028a09441b090cb22b2003c19183c30f361e64377873903ba0a7413843238ada0c8a1b0c7271a8e1e5c39987cf078607748be856d07221a346ad431d82ce01ec0ed800923fa1cd2170c777189505360a686e905c20534374831d1832461462f84e7075a3a1465d8057066602842908e7921990cce01987431d2601f403d824d02260f6a18eca9b152e119428a8033013e06f424d879b0f3220243778d79034a317c0df84f3063a028434c81750a22144c27284e31e0617542a885710ada1ec218ec18102b6056418d801f1bd106960de87991af21c5c3c98d47093605ac05e84e71c92392c06f850d0a22425c1b98691034a154439887ee85c300cc64e919f0ead0a3e3bb8c0a84131e140ea87d71869053637489f5029a082463591850eee3092104c14d0a2a1ba410480c7230a3a1453a8a790066321402b828f0f361e4c3ce88090dde1e143cf870300f601f4089811d022e093412883db014214841ca869902e60b0c1a085d3063a175430082e10ff642ea147cc8500ae29d453c8033075a0f043a183c30932125c05085210ad615b434c828f0df61be43cf82c31b66174c300868e851f05cc34c8395092a015c53a8a7914ee29ec01986e109260afc2bd8343191e377c30088070ba50826374814d1d0a0a3c3ce87030eee302c3cd86ef101200cc621805700fa082405086af0c16313a104c1bf041206042b58e230ba20c6c14f8272851f3a1401983c30ad6082405083950a421ddc34c8173181613cc14786fb0f020d0418d8e62851f1ddc621805714c229740b98699072a00cc1e1857113ea01ec03e811d022e0944147877f06860d04163831d1aa90a3e1d6879f0ed21dca104c04504ee46bc3bb8a63181606fc147414d8dd20534199879b101227d4104433393ea3a1467180570eee309402184e7075a17d40c4814f0df636cc104414f93ea00cc1e1856d0782125c24c8777184a139c0b38ab9156a01f403d8e3504b2094408b80bb0646053c395880904133c0c677414d8dd208243a987930f321e746bc87031d0a059c6a384e708ca0eb42fa84e7028a09dc0c482cf00fe445424a84290a1a144429d868b06c20da418d8379029a0ccc0c686830a691d4e74280330e86139c1d685f48927015c24a80330dc201ec15f82d3022e0d0c316877f0cd61e7c49d83d887b706241679019004a416a104c71b04121e6c404822a85a3112c3b9420984121bec6d9822b9e06313a104ce851886015c01983c30ada15ac1e08497093212542738a5f14c2297453180450a2a0eb403e807b049a09641288117064617d413b822b1e8e08b4168849303fa082431682750cd61d4c3d6893b0f461fec8cc870507b527d601987570aea09543ce8fad0e063f7249dc499092e3572499c7cb09591dde0198119037a126c0b88f9c80ff0b3c0c4804501ea03e4089802500fe093480c474387860f042b58495150d1c6e0de89f51e751ba6374879b0eee299438d8b57237e08344998b350e862d1c0b191c11cc11dde374879b102a1ddc49d8b8d171618041418e8d171d24ee4048e151d0a24ea3bbc6e90f261ddc77c903c8eef1ba43c98b57075a1dcc3a184e7168d1ba65ab87570dd21ddc01b8a65166a1c6c499cb65230a2d1c0b38ef90a420cd449947778eee29965c6844f08962e2c7428b828eef1ddc38dcef91716))) (q (q (ReplayFast.packedGroup 6 0x139c0d9818d1b8a04ac165839f01e203d40fd80bb092a14ec1e087930f32351c6bc81510a160c6c34583628d0727d4612427d831a3924162822b04f6139c0da83ad04fa46b45318af5160e469422480a102da387a162c2bd0ec909f6115827b072600cc2738e83035e06d40d9818d1b8a04ac13e8183234a0b3439880f5014202ec24a816d20de0f0213ec4e71c920eb46258ef90466310c13e84490ad6387c164816d014108ae1c9803309ce06347248e8308ce06d40d99005016a007c3b287670456371409582c5030603cc07884950d060b2c37083c0858b00cc1d68c4318960b1461247678cba196c53185f9085636223b2c2b714be04cc399c18301e108ae23380b5003e401474181b503660eb46e2812b0e62310c62584490ee62004115473183063a521c9c4e7031a392474181b503660eb4398827b09262e2c50f8a21166a371409581831df22e0c2248ec7000a07fc1c98b648e63139c7418467035e06cc72080b5143e288459a801f1e3e04ac0c180f301e23a5c24a868305962d947c886e183f602843cc853b02da1a64701463b89ce0eb48af4393a34a0b3405080f5063e12547c2907286d311940da80b8849318040de8d830d5d07de29091d281ef129c16980f6832f00540cb836907d60fc41f481f7002e00ec02282651c7a09241c98b85170e2d147f08b6286db1b848148f2c83ef0da41f583f107d20eb47168877049207dc1b6806b07271184419900507c606cc6ed436d8c1a0eb45c28b87168a46ac29e921b1d8a20043e78b630d5e1b845b791a5166507de43b81f686d30fc41f5860d08ce0fa41b480170076011405a827b19123be45b143698c1a38b443b836923560db422188771c5a3be45a2863b07251c0e6ea85d68c7718341d687af201615d44048b630d5e46945b743938a7a0eb459986e1232a1f3a1b6cef917090da643b8e2d1d063e341d681b52156155485f8a1d168a286413d84e7025607cc6448161030e1cc48668b6e841300ec43b4197802a065c104428f8d4e14ca0cbc1970c1a0da20cbc6710c1a065c01981d3075a0a3c00b80451c7a33c455e8abf07250a3e30681970066074c1d68e2d0e060a3c222908f0f6e1ef43da8db30ea21e543b08815243643141e18a7d0c7615b41b6428f851e198c6964703836a42ac2aa8e3d217e1ccc027827b0e06423a3a9c4c903f11d0e0de8e470dc1099600b8019035205e46ce419788ce065c00b80451c7a02d413d82650ce217641478ef919c9065e2ec83ad1c5a1ccc3a1806700d6065c338860d1d063e3423385d900660eb41478c8715f2339457b84e71e3e3a242b58233059214848e98d028e87119c05a827b0e86099622184e104c91d0e23380b504f602cc0c685d90e6638b4338828f1df2321c67284e71c92099462291a50a410a3e02b828e8e6719c43068515036a42ac2aa8e3d217e013c13d828f0e0611bc23985210a92061c04a827719d11c0e30680330f721bf403d811303e607e40c3838d15a10a3e3068033088202443db87b50f721e543cf86fd218a0a3c1e146f78166007c078830f03e11b86273849b02d61432132c60d075a1ea43b98ec70f6e20043c9800508d61bdc2e94209802a1b8413282088493111422191a921562e42104c4930c1a082400b804523da09245b14209892618341d68e2d03ee46ac381844304111c0e38184451721198e0358249849240120fbce2d036a42ac2aa8e3d217e46a45c38b4500d20a4c273837b23d207dc34c818716dd0996249860d08ce0eb41328017008a38f405a827b0cc6110c26242658dc2124c306826523da3be4398c52116c61bd613b90e484cb124c13246e189261b8437a472789ce47a2390c4e70f911bd630686f5002e011471e872120e20532390c66305062e4237ac60d08820eb471686f5098a1c0e30683ad17222d2414184e724363b1c3c987b523d2001423586f78a060f0237ac3ad08ca06d42aa8e3d217e013c0348293071214cc29a84ab09be0f643d487a08dc3119c249860d08820eb41328017008a38f405a827b098a198a132c60d075a1314716860d075a099437091ab16ce1bae2ba87ae8dc342fc13d860d191242043db846b0a922daa132ce2d1d063e3423383ad0dc2289c51291ab1e3e1ebc3b982650ad6200416486af16e51b861d681b50aaa42fc13d8f330ad61b84374c65f0cb614ca370ce2d1d063e343478133025628048d789fd09ce09dc0b590cd14191a3e71e80210aaa06d47c681f903e6061c341822f04ca0e8a341ce831f1a119c15b830f1e3d198e6448b668beb1a642eb45cd850607fc76344938076106c43b43e19cfa04a404743918f52203a163c06b058d0da62708443075a08221b0c54908e50d060998185059e03d2199c3ad1d810c8e34c816d0a1d0c763828d9122b50b863e6872122b50b1e25981b50aaa14cc1f385ed01710a3e019807d203a0b0c60480ff0cc50826680814c832f110c0b2c4e11a0243b20a7cd0108dd05362218ffc828f464c3c940d189ce4332058c65909b5014e1bd8292802b005405880d100a504761c6834081830f0c05fcd830ba9014e0a68053198602fc4008f03198d02fe1d68fb522d2331477c8cba80ab1a641e940538dd2053401989f500a6015467580bf01420e544f981730d3238643eb86f503261e1424a8c6b1e320d0a05fc9f519d6) (ReplayFast.packedGroup 6 0x174c40287411dc205840dc8a5305823d8c0078035042d3e7625288449f0b1a4c5544f63858200d4023843d0ba2201438a874101c63c3c24a82551d9a104c5024f598ad623527a5c3b5008e3742799c4a51d99371601a8dc49cc700ec7314f218f6a433a75bc2eb05de0ae415e81571d6e455a78cc31f2071387615c82bd031a06440cd8a711c3a2b9a786c0a71a921ed48a84f0b876a011c6e882ed05de15ac69d841307f201c238fc71f14220fbc56e471f87e21c7a75fc4412091398e15d82bd076e3c326edc4f31cc5226602f8dda912f0ae415b8899112e0cdc44d4eb9817a3e3a74bc4f30302455a74ac0f3062603e26f5c1671bd53a4e0069050879b20043e785d10a1a15ac24a83cc9b23351c6c88ebe9d13031419591f09bcb05cc6f24d778c4635da17fc2ff01bd3a1e2a08d349cf31d9c40487bd0121399e90d87b49cc317fc8bd4e4f8ad63cba71cc057012230c47b64e2d892a3b32715c4951c37103c76645278326251c27485268cd719ac3164e15863e31f26ffc0c523e137e627381670d05173e34885ce9bd305d46f2c6990a2537863bd83269bbf20043b247478e8e17426edc3b5008237426e4d1691a35371616082169b731a9c2974a8180722a02337c0390cdd149e39287dd0a4d367e2278ede9b0b4434047464d882e193230cc6190b9511b6167804908d925960c88d85219511b61e183c10ad612544b2440180ca10042364d9d888240226cdcbff10362fca123d013048e0bf26c8c31f1b2135f62018d7c8d4b1a940ac4d91883e39626bec55522a535762228bfe9ab7154c22a8d9e9aab09ec78e4177818a05dc0784d4d8322432a69ec1370c65343e1678d0f004a04dc0784cd19b720f0a61ac19b115130be20d90fe960f01946c94af9882e11ea0bfc17f1d71196632e86590b852bde15b82bb04512b4620b9090957f0ca40ae4ab990362f4255ac38b0a5d2a9e22d8d7c954b0ffc22a847a83530adc0d44a878c122d720e6c6c30399247e2c4910a92071a9c48186cf0da6247a542ca851a560fb45c74a8587d60fc45c44a818aea3c746b78bde8f6305dc3d84a7d8d261e1a53ac22b102a1ef48474a679f6a2002532c1ad1d212986348878694bb166479a845f1e2a1e742e184b10b0219a471d876d00d9289e0ff84888037008400d8088929f35e4288493b80ca0f9249cc1b70a6124461df85cf8bfa173a47fc0511e151ffe32d85f08fdf14ec0fd41c38386423a1b0c60906c11f36349892e8f63031474b47ab882a443a3d0c40312211e762018f628f0f17f42e9478180da429a3b4c31b02ad1d9e2ff85d28ecb17fc2e8468f8d4e1a3a39ec6731db91bd680d846e8dc3101c882468f8b12179a341c69111fd194e32986550bbd198e24d8b388c9b00f476b4633859e471a169c66705a6129c3264519849a3c821c9c31f1f090b362798d3c8597106c0cb42c5826e373a132c49b09c240ba0f0c39903c1077e2a3839903bd098e3058dc8845711142f042098b1217820d7c339055106a618782fc832f00fc6a6402d8cd2136a00ac1a9002a00b41f48209034a065c0d78b4707da167464241b389ce3a1a0d7c1a9002a00b41f48209032e0eb40d783ed0b3a34a40d991c319c607de02286f4835f2e3430091c305062d9402286f51c5602820d4c015005a0fa410481a5032e06a45a383ed1df232120d4c015035e065c01683e90412119c0d48833016e09ec0fb83ed19c6311c6b78f1c83ef2d948e08dac835300540d78197005a0fa41048e831f1a119c0c681b50352061c0fb83ed1df21cf20fbcb651716288450f91bf007215d42748f1f02561e6c1e28e87092a2cd416580f4835f065c00a80450dea06a605083ad09ce05b477c81ae834b09947164147889e464a016c197002a06a40168147002e011413280b318d6119c3ab8575191e1e6c4048d56828f00b40d48015032e38b40a38c8f0c0247b463586f5014209246058d890266060c21286f703e23d6405b4147805a00547168197035220cc6428a7714f63cfc7c68e83168e04ac0198c910c161a4478180c123da20042b58c6b22d21a3c646402d802a06a40cb81d3075a027c0fb8017005a01140218e3d016610fc23384e7072606940a381bc83ef06a44198197045607dc27383ad241e18048f68ce30506112c8f487750d221bbc8d941af835e0282115c0150352065c0e9809f08ce3cfc059801f03ee08ac1628133030602540f880f1069a09e2115c3ad006e06947248743037a14640a341f7802a06a44198197075a1bd40d9c0a109ce07da0d7c521219906a600a8197035208ac0d7803b008a2d1c4fa8c6a835f06d40d48c8d075a13840d78c8f0c02113c8f68c6b0dea1ffa0d7c1b5035232342708a7714f606bc0d98e831b8a098c8dd8c6a84c73a0c53b8a7b0dea028434c86331816060c1318e97059a2d1c0128033018215ac119822e8c670eb40de81751cc21eaa115c18d032e08ac01d804500863924162c683166908ae00a819704560b140c681b509ce0eb4907860123da33ac2278fb5050647a43c98e1f1d8e142490e439398963094626844f1d890b1627386f5014205b434c81a9036a0eb416286630c650b168f4921884fb0c7c806422b831a00540cb84671d0639241c98033045609ec162827d0d0636240c1842b012a09e4370906115761cc62fd8c888dc3)) (q (ReplayFast.packedGroup 6 0x340c22d8be11b861c1c6d98a6103d54026205824e9ffb0e640f54fe188123b327a0c04b1e813d8e21c8f629f3b102c6d44f8587fe36a27b9c4531ee53e061cc88ae9d933b247b74f3980823ce2795c6910d3207aa792c0191e490d8e34d836293f304bc0c281f093ef17ac79549e395120a4a36cc6dd13ba1b2e36e86d88d8b1b144ee86dd1f011b1636586d10d8a278a36cc6d913f11b7636e86cf13ed3e0636586c313bd27de36b89f69e8310247a04f7182e23e027b1c409222135160d08f2d1a8a22a27a0c4a5132d3a2627b8e8884cb05d41324e599c46395e18d900c92cb1c946a489649c7306043c14e1d8312361a709c6010d5d37d63068deba23235d640187b69a970a0478191d704c52f9683d8d4a96e30ff423d4ad783024452563c19111511d2e36b920c855f0abc3a5825a955f19542ae8f70955b01241678230820f041408380b2952b1b0c4854a8d8c1207aa544c0b5070e02ca248c183064907862a681e08217124408580cc88fb116c23e4a8380a2453a537c8c711820a8445d4a598e5a1d6472c4a55838e2b82502cb7116ed123609581b7091a3a42500c06b08c20f8a0a5c7250295271621e8d8891eb095447a47c3856e0af43e14905807a35d2453c4f305720af445348f5a29a417a477c40311dd1cce15b82bd00861cca477c5990b8523661f88f41211d235e22380512245231615d82bd076e449a45fc43d117b05e419248a7835a057a440ce13054d211608c8880810b0a0c4224083810a020c01548539bea47e2422c28114950cee2a5803717ca126c20f9024842f0fac33841c7842e398c0e38469067621144298a8d152a1074517485388d2071c10b833b108a398c01d8853107622f422088a7158a28ec30683950502387489748bd9a0a2902453c2bb056e110420e8a370c1a45543db87bd1b661d842e88e570ad6452a44bc8231a921ed4306915490a72abc5588a33083b0fac02e841c907700ec15d82b704ee20ea422c03b05c60ae415b805f1ba637441928099085a214c4288dfb242a215419b8015155e445c5624489872a215219dc20d042e398c01d81c706762a3456e860d0882122451d805f1ba637441928099085a09e46fd8181031a37ac538448983fe0a0470e805d09110cee23480150c1a19c464483eb0502290210bc1c708d2085c19d8a091422005430689fb090f0a04644433b838e085c234833b155e0fc400a84868677071c10b833b05c60bb413582ef04aa0e8454688970286062442284cf0a96231244bc2b7057a220408c8a59008606240784487946641e420ec60d05023ffa1d0c3f10ce10cee0e38217083a0bac17183a105da09ac19d8a89155a09544608399090d0cee0e38217083a0b8c176826b05720adc19d83951506095445e8337117d0cee0e38217083a0bac17183a105da09ac15c82b711de23d4460833b063e095444b8a83155e29bc1f8817d0eee295220ec2eb05c60e84176826b0c52187415b8a05141228341ca89c50b0e241210bc2eb05c6085c1d081c70c4a187420e8a8d1fc22b1220ec46905da0bac00a8291008a10746e88469002a013c17582e3042e0e8445383f1140a28344fd83952011229e234801505d60b8c1d088a705720adc46b88d911b60cdc82b8a36914f0bac17183a10c4a18741408a2f1fc228da20ec2eb05c6085c1d081c705da0edc21680230e3e107414888a7076e0ae415b885310a221544278337053a0a845068ac7006643d2453ca3b15ba28442238fdf200110762348015016a2a34562827b0c1a229a10bc045056e0aec13b8229046216d42d98335041a0adc306892d105223c20e3c2bb056e011c10b81c704ee160c11841c7842e10f47a582ed05d60bbc20e805f05223d8c0e38ad714022a0c5198a6f050206444554a01883a38e45004f6383023ada71ccf4b00be398c0278e391482111c140881d1e17350c78e4e39887a29a67ac844114a7152c8644a019e96107402f8e631e16294c54a8a2f006a208c8ce870c883b085c7a58a01083a0bbc17181431506295450481190c1a29a40358ab11b830fbc71c4a6985da0bac51982910502221220ec21714020b8c176826b1e960bac20e8a0504aa00c430690f5152a01ac1488f85145d28060c48f9c883b107477049fd8c1a43d220ec2ef05c6050c176826b042e36047a5804f02c206041a98a69140227f40ff84e7017a00d4306841d07d20fe46e08a190f6e0ebc22087a8883b18342a580471a760f342b586e5083a432267fc7291e5929a612a88c111020e6408c8a6894af0fbc7b642179e9611a410b8ffd0c1a295c731805f01b633fc51b4a579ffa18347a5804f1b0209e452b8ac700d628dc1408f631ffd295e7fe8a0d0c1a085c8bd83ef0ad638e474f84a514ad402614088da9ffb085c17582e30742189430e8fe1872a1a8c7eec2b9056e3eb647788f5067a242a7d4ca2904aa2b027c2c28111752716460821111dd085e54482eb05c60e847a5804f042e2a0c3068f85140a271454a806b145e111c51782ed05d60adc1488d690502236c19b88d6938b183402382bb05720adc8bd90010ad61edc3de8d3b045e36cc3b0824d0b76174c156833f067227127c2c3b5236228bc7318a95088e208c6a487b508de3d8e1f489429e1715ac61b42179e96183410b8f0b00be01ac50291791529085e544860d1f0a) (q (ReplayFast.packedGroup 6 0x28244ccaef1ae22b120f1c6110076290400a805f1e7e226452a8dd31b1a078c1924dff830e09e2520c81b148123f6479833711f935c61cb8fdc94830bb417582911ae237fc5278a410882152487fcf031e171c4c8274dff8c4a187434d8dff15fe0a0434888e89bff246c8768549158535c65798ab7148a246e1408f0b10451a261408a448b8f1e4400b83f91e2a10ac2e483c90796122c74743518a9a152429f8cc2869f1a24297431389e637fa0f4c6811ae103ae07585c703d20d341a781ef808a0252075c1ef01d607a41a6834f012907be18981ef028607a41a7834d0a0507be0f481ef06a1140e01d809486a30d3c1a88502913f10ec04e483986f60e9a356c1a106d9123e08580cd091e135a284c54121fd141603480b28a07141448d43778a360ddc356437590720dd212dc30d046a096a0f4c6a10a120e940f480ef113e0e940f481ef0a05453e0508b6d07de33da450c0db1be9140e45085031149142628481ef0749452e55485c48a1314241d2499b8c020a0c4cd51478a7a43b2284c0ef02661914282c1610a12141289dc54321d944be050817502da302a893c425085214d2891c42507c506a632d837f03512636361898c8a1314242838916a2230de4197491b8a0a2284281889e8a0b229448d8505124108fe30686011a3908ee11f823a9c5b0fa47164ebb827a3aea7e4c13d1f91397e0ff914717bd377e90d8dde96e7023c7928e5f16e5101609e8065080a412a0a0c41b02812f965f2859ca21f0b4440051058b9210da755cddb1d5602da0a0ce7d028143fe8e281710fb21cec0ed50539cfa414a87dc1711f9d41360f58d9d8d2238a2619c55321792f96035845517ca4012185cd490ee6029c26f904c85c3110401983ed00ae367461987b70f6a1ee43ca879f0dfa0f0480e807d092e03fc18582e1095943b62238fdf209d04ae095802ca1cb1d443d482831de53a0e01d80988633119c02f8e830112022c5448107063108ee11d802aa19b19fc35c50b184ce30ba7f6c50b0ba6107c7f64e55875a3ed2680c4e11a01378e32582308acb00c403c420b8aca082a5b8c1ff0baa378c13a494f929e201a555c45b1caa1202554c2f105ca09aa326c43b2236432c6658b7116ba449470e8c6503d61a8434c864d179607240d088b88c9b446c5548aab0c992dc688d90cb199613845b890e517952dc6270843b2236010c820845b02c206240be81eb18ca108486690b1089217ec5b88cc0a1d31384872c4511df5432e21d90b5882a424247ac03111e942c62738043208205840c481eb0d320c7c2e9909794b2202a568c43b15a1423652c87d89d5b13cc7f788d303822b5c7564939888e25948a84669896611740998555018e100c7328d7d2216136c25385970cd218b403684f112713fce3ca8ff29e434144790458b881a162c3c6508189e63a42532c55509e6299283dc9e1022941e621c8409212141ce023907193ee10f423184ec9d973b2c06f506f80ae30ca836c43b0bed41860f9818703d5405602e913c9eeb10a42764141811e022c031814089db0ed42768fa293ef10ac80a458b8082265c24f8559027a3d8c0478f390b6a162a4f0c4f709ea3a3a4eec5310a6613c44fb498584221d2a36ec2550c0e2612344c42f08621a221fdc6c513ba1b744f0419d80ca0fec020819d011613042d3893a9c6f38dc6838f749edf04647b74d8b9b16005282bc43d0649358601882551ac1415602083fb00ca023266ac43b19a92be621d8af88d8b1a9c3624ee9918a3ba2169c58105a50b1e22e82c681ef012407b48f7805e23da824c54b23353d7e1d78f5e9a7f114c69f4f13818a3c4a819c89920653e3620c9210818701840614a99838e2a62408c44f1021384601c8e108bcb113c2f246bf8cfe10da076c0ed0d7e02da7a9c13d21f2023c2d6847e9ad705e482048f5904635ac47a4d03817a05ac82a4cfb88aa41b266ac455216a2802025c04b026612947514cab8266010c7514be188a235243b9800d1ee92dce0478f251ea6087c0784a8d88ce3a0c7c68f1e845717fc11542d1875e0b423c3d1f314011b6e5b986db17c21e1c00a8cfb087a0284546860700be111446a856b1a051b6e3c380a1151a1114303828707063f7c400875b219e1d9c15486db03d52a365b98a8d19aa32ac81ec13d2073106c6df502f849a013c88f4cd596e62a3466a8cfb1a1b104c4a14cd58f0e028400a8be1088e33524b2c7b712ca1ed266ac7870142152c82780151fbe2f82546cd0d19aa2a3466b8cfa9a072dcc79c813d19561e1c05090c722312a363c380a116e600545f084471036340c89987970f722a348aa50298062095403e48f591ea09541f48fe517bd40961448ffea02b17247d150139fbe11ba7f6c80922752dce5b9878701423fb467d83f1002a183446b8be09fdb3604775c40f22c130ce22083ef1fd92a967758d568f0f10ec8098aa519aa39c40228cfb204a184468681eb0d22105423c80970a7605843c39015100e446c6bc8c330936144a812c4150876404c23d501b8eda0a422f7c5ef0eda265280cc43b201310546b24aa5a0123434308843b1aca2a9420584191a0633ec5678b72a013404c80c8cfb081640244038d7903d63b3424a843b0d2211e4770853b02c2144a80cc6010aea1bc4619911b202b32ac0f586911c41404e22c8d0d08aa) (ReplayFast.packedGroup 6 0x317c63187650e26423a2eec3f91a7600c412a85dd18c61804301911d1755180e6318cd51402317c2d385a30db917762b583f921be2eac82f86fb1b663c9c63245d792362eaa10dc4390435168602280968a530b3c0248da0870f0e1c78b435d86ba366227cc4450c06342a1f0c01902b10dbe1f48d64825304a4031806107c104a6044808b04c204a21abc3570d3d0d8e1f690ae867b112c3d9430d88a61eca183c2c113950af622b8e728577155c8a242b98d52149a15bcfc31c5a3de212dc6c50db2279a11ac46100d6424c2d583e6843710241e541e3852642fa0e6cac5039a078c314862505da0bac21d82930b962aac0e68ac508b60bac0f182ed052602dc240801720820554312862b09f214a4562843b232207360e6821b03c616ac2d1823514960aec69d82bd146508d60f182ed0c52168473181e30b4616ac2c4821b0bf608d4514828708a617844078db3057634ec5048fbd142108d60f1821b0bf608d42d185ab0bf60aec69d8fa9158241dc8e58ae8839b2b1420a81cc846b01442ed8255060d07360e68ac503c608d412d8a4b05da0bac14c808505720adc339818714663b8415ed1c314750ae652786250c3a0bac17183a30d3a0af451b425b83c6021411a81cd05da0bac0f18299158a0c34514825b056e061c7708a110ce6470c50442b78c4a187417582e305de0ae415b83a7028606241b1430d839a086c0f18ac50bf60c3415482a704aa0c1c5888fa9072e19cc56943079dda1c1c6d98b0b14c22b0a11ac1cd046a0c1a12dca2d0c4a187417582e3141a0e8c34e82bc846b0bac0f182ed0532021411a8a29145a0e0c12d423583c617ec18682a7046a2372186c75d0eb636cc6a48eed1e062c42183c1e305d6086c1768299010a27ec46e88bb046b01dc44241cd839a08d2180c4c1079108d656290f903c6177411a8a4f146647d46bd825b9002298211ac1e3010a2b1487c85fb08a608d45588aff238647d41c18add0ea220043ad878d101e0aa42b585e30d92175a11ac1e3010a0bac562841905da0a6487c862b05de237447183d50876237c84884b8839b01cc10d81e317ca0dbc10682ed05d60a64312861d05c60ae415b85af07461a740e6823512d226a44d789b5136e0c0431c825a846b0ae415b830d060e0cf44d689b3138626fc19b863504690cf618382b9056e0cf44de89b1135608dc19c8639055d0cf615c82b70dae1d2c0f58339134d0c364b3896b0e9625b20e6c1cd053a25bc5698287146d073617586250d760ae415b81cd13ca27244f389cf13b6260c186862f04b70cf411ac237055d07360e6890b046a0ae415b825b138e27341808639067a0aba12dc62f04b61b0c3a688310ca1073615c82b712e225dc4bf8981067a07321b7c21b007e09dc57b421b83c616b456285fb0c4a187417582e30b660dbc10d8b11107e0e8c34e8d7115a520fe0228277235d19ce21d9116857b0e5c34989b6843717ec0f18ac50b5a16e42dd821b08aa0f8c027824d05da0bac14c82bc8bb70a1c229911e857b0bac31286bb010a0a9c47388e311d61d742ed8db3223e293c36185d2843717ec0f18ac50b5a16cc1b7826705da0bac14c82ef057a01c4042884f0436233a1b7c2ed05c609ac87c878d05d6189435d824d05320dbc2eecac11496246c57d436f86de17742ba8a3312ea2ac22eeca3b12ea2b721b7c92311c217744934059888a20043ed865310161d8c6a482871a7e35b405582a922520dbc749851f00b219cc41f466d888a194c6a482871a7e35b405582a9225219b41b78e930a3e016441f4be5807e48223fbc55d0fe31fdc3f885769617393415d4aef986e1c1c2b58fd095cf20046bd91f4920b0adc15e890492eb01742268287223d25be15c82b712ea0ae415b8339067e25ba562c1e30c2529c62e88db51039204e6a7881304c5289614085d123ae0a9a38fc75d0ea23c722f5c3af089a40522a1c1871dc10aee0229208845310e41fa8be483c717ec0f182290576150c2f583bd0e3e2894527854914e117ae2fd81e304520aec2a18ac50bd61c7e791871e8bd70bb417785ea958b0aec17682ef158a17ac51d4ac58bf6289622390128bd73d2c79180708a8717ac512844315ce150c5624ae7949e2b9c5164a25949228942238ae79fbe430a562cac507e229c2562d0ed13f529c62398a558f6e29066d98f028bd70bb417785eb1e9601c41fc8ecd128634ec24a856b0ba2201c6bc8a410d2215247f64a41958628b448ac031120709540c7489984aa20ee223911e8bd728ec577913b15cd0aee0e386110bf600540d282bb0d123be42f546899dc236048c38dfe8bd72b745778a710e3e2b9c1d784410a8613a488142bb838e119c308801505d60b8c71e90ab036a42fc00b85eb057615548938099012e061c1d1827903f2461c26484c715de1c7c48189148577189430e869b0a7227742148099012e061c0f68279230e2262114c611161608a400a8ae11e9601ac57983af0d223c0c400880722d235e458282bb0ee6148474b8a77081e3ccc7668a5f092a05ac28842bb85720af426f84e7213629da114c1e30c22287c58585fb05760adc522868900a220ec054911f0e1a093412a8761156e0aa40228397225608a241dc611148a11342288af31e462c120f1c61103c6099c312861d10761a7417182eb07463f240e38b0b1ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b471143c58e0e1e541e247e789c214fc856474ba05a3b3a351c28117d919f622884e11ded0e367668d3b092a15ac381851085bf0fe478a42218aba1fe43c482df04410a8e1c685fb054629ba31ec27718f1016630080590ecd186e33e86a28b170d240f544dd807a2dca157c447224102e67c980b8842318f410882ae89b300e437a44b9888e259423842fb89ba136433382fa86eb10f470e42f39dda0a1c2298fc685730dd43f34241849a17ec05884170b6616e413085ad0c2243e445890ef08763dec13c913106be0d648488161031206040e482b904820bcc5dc91c317590bce1d684e709162f445eb8bd908961a448f4424185e600fc2458c6d18d20904602448b8072472a179c2f3091633348e18ca28917064445788b9116a22b445b85750e950bce17981911f010bce1798c1123863072179c69109ce126c28887d70fa620243cb8a611f22328215cc1c9052a0ae4245828105e5122e6588c99182a11fe2f5803e85e7236c45583990336348a15ccbe717de2fb45e08beb173e2ec42258541057107e63ae8db314c102c620b813d0ab202c4047847f039a0bcc6bf848b03f23a2c825448b8ab2105c7a942f38ab2105c23f813d011e36c42ac8417027a02c4047847f039a0bcc30d810f1cfa043c0db84b90b5a43e21bfc041132d0bce0878559082e11fc0e6813d011e02c42c585b909ba122c17984b9095206dc01e812885e73a6c25441f98ab2230c23f82f303f20dfc6d888d7091616e426e48d78972427429a40b18cbe02c2461c42f085211e245dc5491e163c9a44bc4e702da1c0c2874885a21e2982440c1b503e921e66a48773001a35b243ac65f0cba0f7a436c415228120fe17482e5039d19260c4911487770b0401a87651dce038a1dcd21f0ead03ae16082551ae500a61da8bc1005203ac5de87570f3600e48ce83b5178215d45de80eb87720e9413b858680530ee41da8bc1076e2f0c014801d00460fb458b83bb0c9215d45de8dcf04ce04b4075822e87770edc5e183b517820fac5e283ed162e0fa41dd43b9876a2f0441f83b9177a1d5c3cd886d00724672436c3b517820ee42ba8bbc907f0ee45de83b5178215d4324c3b717860ed45e083ed162e0fac5e283e910b20eee00e8023085a2be42d9808a87730ee42c382770775161e213801d01310eee5df839717950ee641f83b517820eec00e802707722ef42ba886f0b0e191c324886d23922e62436c3b517820ee45de857510de0eec2c38647093621b21dcc83f076a2f042138029003a0ee488a827703122e6424d886d109f12a42c08de2907f1a845df8bcb0d2a2f2c5df83a5072e21d2418c4e10d223d9a38fc71f054d1eee12a80310a2d1ece05e84e7093606f43c987991a8e1c5c6bc90308f0f11041f78ca88edb03a4886474d888e3c32246c48d09b51b862fe86dd8d221c0c6ce46d98a7a13843dd46d785123f2a1e3c495078d0236032840701191a7612a86288a6f160c20785368ca33944827452d8a5a068427480bd0297052c383459f8b5a397228eca89039509b6037859f07c506be728846a807f09b462b803f230e316a01fc03f18ba06bc59e83ed04da315c3288bab1b16005413b845b18b24064631844b0c020a0c34e88010f3e1f6c168901d0bc6137c25586a70a3a31842a9852e8d3b29f46324651807e317441187070e1235243ca86fd0f461ed40d78b3d007e317422683ed215e1624019805700fa09348008c5f078615ac20a86510b7e184463141af84da315c01f8c5d0d3a3e348778bab0bb609dc4118c6318b21c1c38686010506358c6d98761035e174a34ecd0d18b6317c00a8441112e2eaa01fc69d04da315c01f82670dc11a7634e8403167a317c306826d18ae250c62d801507e2235c5d5469d87fe1a748e88baa8d3b09b462b843b08aa0ffc59e8a6d14d6194463186110b323c546d4905d14ba12c426182330b7a21e43b6465180a21804776828722121c1c3868db30ec2174c15486c918c918e63de881508061e1a315c88123e9180e1f5866e8a2f01447a4905e84db145c1f4826d167a00c412a860318b634ec2b5862b18be18d6306818e8c5718ac63083e91a7615ac766849518ca18be2708f270d2214fc7a688068c570fa469d843d008e0ed45368a6b08ae3e8c2a984ed057a19e433f85b30b5e3194348898a8c53180488e460384da2cf412a80310aea31942ebc60b031d09b628b83e914da29ac2eb8c5f0c1a180c631881b18ba0ebc1f5844118b634ec839856b04da318230ec2870c1a2004405880900b21f6c3b187bd1a7e0aa436990ce8c07175c62f860d0076145c3018c5b07d63ef400a8c5d10162eac3708763050e3ca2301c51707d234ec2b585dd95ce355a2ebc03b0a2e0fa45368a6b20063b5c2eb8c5c8a2f145c62d85750eae1e6c4048d5718c627d459e867118be176e20c843b1ac9145e2ee8c5d0a2e2cf401882550bb627f462f45db8bba317428b8b3d00ae095421e80470816086c8b98c630c02176c5d5845b08f616cc46145178a2e318c301917318bd180e21e88d50ad6177462e860d0882431c2374517887a23542b584131d9a177462e83af008e29b453586010896180c5d58ed71c7e017c62f85b3011243043b284c108ca2004404905113d231843de851708d5180e2ee891b18b917761fc8d3b0ad6177459e90031036) (ReplayFast.packedGroup 6 0x176402b844107de0ebc87a8091140a09643db87b50f7236cc3ca879f0dfa407403d80ff063a2a2c3d485d30ba213942718697155d0c7618e8e8086cb0ebc234860d01221edc3de87b51b661d443b08d490c8e18fc01983648c8f183423480910f6a352431f83ef088202443da879f203a015c3dc86fd00f603fc3de87610f6e1e543a88db321ea096450283af06ca3a0437a915b092e1c743fa82970e0a39542564365996e486c357828304e6174c01f8ca505520c6c345827703020d9231fcc99194200546e18bbc8c6b191c1f88cb107d218fc64d8255006234ec2b586348c8f18fc64d8255006227d4658860d1936393c0c74643887a011c2078fa31a761a047c5463fa30e32c41f88469002a45745e1462b9aea11ba2ddc28304aa18aa2d8c6050b6116de348860b1ff516c622483af056b0a0c1c88e8c85670acc15a86e485b7192c18882da880313dc08a42f38c8e39aa16bc40121f21e341bd85a7098241520e7c699112d04362b59174820b0074062804311a6056478981cf107e04140868f5b05ae03c2072c6c90d9e24c2070c60105e5000e072800301c10cb600e89950d7e0cb2268c3ef1ac103e607c84d101e1162e30e85d08b0f017433e452b8c821a6a244c48907d60fc45c244898912349a25ccf911b0646f2244c3ed1715120e27e87a88867445c0c5434582da0d12216c4351fed109e0199098867b0ebc19e41e98cb607a219bc6d1066d0dde3638376876f0d7c35043b58b0642921d5c043239d0dfe037863e86f710341bf426d88be09b2067c741019d04c609886f684a717fc12943599a8e120a1a2cd7b1b210cee32c8e76866f17ec365430f82e20cea06ec02f01b90a8630b84a8846f068401f421186f20c3c1a283a2839714ac0e54127846e0cdc108401d803a05842dd401d803a1a4442588610d420d7c2c34107882a0af2075c37b11f220e2014c6430951009e70a80a080470a0c351401d884e007404b809900460d641db8d2b1156331c013801522622ff442a8395014209dc48d8cee8047008c4558427003a026404b913110a9008e0758023004e109c1db810703d609dc56b86491b1600a40938b89169a2c9c59d80bd089a01747c7412787560edc0938c4917ee322c24d8f78824f0fb43bb8ba9181e11347e08ac68053008c01388ab086610b41db8cc116ba049c01f802907da35140de874319961e4c29d90bc820f009c455839500462d7445583b719820fb420a885681d7008c01388ab076e041c07581ea820f007415081070312227a075c39519822d74651812700660fb42ba80ea8543109c13c8e1d020d09063838ff30e11041e0118027076e041c1208ce907da2daa120c0390aea09044418b3a848315d401c825515020a840c74107804e46ec01180271156328c5b587771855008e08381eb21de09dc00e83b5004610b420c8af90482022a083c023020e10640cb41079ef622ac8779131020e1224093c64d183d041e0138f7b020e0b0419a801d004610b420c8af90112022c3b685b30aea21a2083cf7b115643bc89884891945009e1ac83b51a3e009c8778f7b115632e4213801d004610b48988855072a105c0f5808b08f609dc120402791560ed465c83591a3e00748208027030216c2013c359076a347c0138bef170222ac65c8127020e3102093c8ab076a32e42138e1d0b61041e011842d151202cc21381191092041c85a81ca804f0ed45c084b907d222ac1da8cb9004e310408c83b71a32015c1ac8d1f084e3dc48488d22804f22ac1da8cb9076e3464226809f0866109c00e80270b6e05f47898fef11a602740c68eb50e0e1c2c6d987390f1e348c0e78541024e438c2c580f08f1f0d641da8d1f084e0af42fd88dd0d5e07aa2dbc09f11560ed465c83b71a320d6468f84270756320c56381910e1e16dc0b384e710c6072415e8611061a34922dbc3b7076a34644558cb9158e1c1c39281891e3207aa25cc3b5170222ac65c83b71a32015c21384b9188216dc6418ac70e121bf48148ce10c9216c22dbc3b5076e346422680570866234c18d8d6889730ed45c088ab19720edc68c844d06b2347c219842d005e3dbc08c86f911fe066c6198d2286b311a445583b506b232e445b88de86b30edc1da83591a32110442e85fb075616dc25c846f0f6e16ec0c08d95190516ee213801d012d12e62db835910ba17ec213801d012e0ed41db8d1907de2e041f48af11156071c21681812182320c2a584b917dd16de45585b086b322ac1ac85b183d60e942444359876e11a400a835917ee21742fd842711ae22e4338911519d116ae32e82f505f2196c6ee435990ba11a430985d907d61e3c0f583590b56109c00e809906a6025a1acc85d08d2184c2ec83eb0f1e07ac213801d0132025c42b835f06b216c42dd85b710c2214442c884d130a217a3c7c8ab066a0e541d285ab90d616c42dd85ab0b6e21bc433887110e61e3c38248df802a4574014485d8c1a217246ec3b7076a346421391151236338246bc8b708d2109c1db83eb002a2fdc45c9115090e33a245cc4470302322c4b29118916f22ac1da83b719820fac65c48b58c0e4552458c00f042522be09e841b2095021e1268113010d22b624d90669157109c00e8097030e07ac350869910c11ece0c3904082d305a401b87b2844b11942789104843b0874112802a8ff3)) (q (ReplayFast.packedGroup 6 0x15cc346827f09c63e6a397cb690a96110482787b714160ebc0e3904720e62d9a389c11f0a961bae220904f0f6e19e66d98f03170113462688678879b031478983cc8cf3110433c8047087a152c2079181079519e63c3805707de1ee437e8f6d0f6e2f3c61084411c1e0ebc33c8ec119b919e68c28c6702ce139c3418ce088ff068c633918508fd066608f83eb0882152c75f90230f6e1ed43ca8d490f3e19e4375805d1c6e24e43a68d4f2202403c842818d033208e432a8713165a2d9c7f88b3e8e270ebc019906f218a0acc7c390a08dd71e54234801508820ebc58c8b9b006641bc8628113092a0eac6ca8bac8cf3408c3db87952265196e00c8aca8c7f1a9c8934603872a3ff2268c7871862134227ec2c10d2a0d0a23fcfb519b90f6601d8318851705cc0b38b40843b139c7af41018bfe017422083af211e068c7ff84c50f6e1ed41458f5f1a921e7c27188a902020f6200ec01d0439042600e8108870f00741c34247803a091a041c01d010511b600e8eac8477007411d4103803a040a073c01d01cd10de00e8dd0883b007433c43cd803a3e9a1ddc01d086d00ae00e802a86cb298438984f884df11041d791f50b9a1bbc6bd87bd1002413c27e8766844b0174890403d807a343a102d0e71b09065e303902482a30a040a8411f823e3b8421e8197088e089410291170302326c01f81ff0502139c763800d1ded08962368196840b047c6c086d10449080635090f68347399c847411f832e089401d865b034632c4306811f007e060404a82770502322464d411f8c1a0eb40cb8447044a00ec273811f012a09dc3758c9a823f139c22381610312305c24d811f0ca1068e0d18196833f01742239188832f065c11283cd032e08940cf8204832f065c5e18bc107d61cbc137860d234a41941008b98844b065c1b28b1716aa0eec7708d81087a08943018b511c3a09dc0c08b2b08fe2d3a1ddcb17083a2d4a112c22516a6280c3038dc31a921ed484783e9077634ea112c4470449180e5ad8699140e071c30183e91a7615ac83985d516b245a44004603888e2a1c315426f9782085c5de4151863e13a40d08f5d0e0e1c943a8826f02a108560098747042911b6223805d10461c1c6d9860d21da3bdc27e85d2879b007421e803b032e071c5e18a31075e1104306846d007e3d643d784e1079a2f1a236c60d08820ebc30141a38c1a111c4118d490f6a11c483281a2833f4684306819f08da1d6465f838310021ed423783e90c7d1d66236843d1eb2183441191710e0d11b621e860d032e2f0c5e4846d007e2b5c5de82831e3a35ec3a1c8d510023932236c3af087a23542b58dde833f18340cb846d0e862a4c65f8cb1050e067c0c0829521da322430e87671936141c13b894a833f32fc65883ad050e00fc273830d0e1e1d640cf47438c1a46841d788230e0e35246b187b5056211c483285490906016465b446d8c1a46840cb8bc317922f043a183eb116a06248f687b7177a1d443ca827708da0a0c7984743a3422f0c5e48bc11732181c1f588ac8cb71cbc223865b0c1a3f7c08f84708cb718343a184470cb60fac6ba81a308e11d0e20e8ca48e5f065c5e18bbf178211041f5860d0c550eee2b5858a840b10f43068197177e2f24357880510121d043de908f07d2343446a8ecd177a15ac24a8205173205d46e2800f0775143624d850c8e3b04dc1d546f78d320e3232dc44120ea208a323cdc31ebe1c1a137c00f04dd0cc67838ed0844b370c68388b4832f065c112901704f63cfc0c683311dc2058421e864706ea445c0c0803f09ce196c60b8c9b0d973cb473d8f1c8cb70ebc2208e1e8c8f089419886d11b0108961b28b5508820ebc198843d032e3b842338225222e38740c08b4f165600fc0ff913d09ce013c7d58ec6844b00741b28331087a065c5aa846716a2191c30686af100245a45ac8ddb037e08947cf832e8c8f0d945a88331032e3b840b08467007e0c7c1ac877f21d62d721e6c9f71acd0cc60cb8331202e09ec79f818d0076071c234801519622a4430683af08820c641f484c5196a158401f84e71c3e1dcc88188010a0e174a198c36508d200545a942cb8d0e0cc20cbc19723420b2c1e68cbf0c1a3b840b08d810cb643943db8647007e15840c08cbd194e053434c83e90719191e3068421194e09dc64d91f51af6200432344218842476a1e6cee11b020f3436581810da3343413c46cb875e011c21e803f1bbe15ac20883ca879b18341d78ee102c2011c301803f0ac23324270853d098a45a41f483cc8c0710f42738f590f5d0b2e0cb8ee11b0246841b28b5b16aa0ebc165803f03023baa165d1db09ce2d442e68277169d065e234801523420d94658823f196e2d4c02f83af059600fc3018561193232d40cb83e909890b2e27385cd05963262301d1f50dde0ebc01f85610c06402c65a46bf858223c2351c80f2371196e27384e1007e158465e465984fa00fa326c7d30e2a000a27dc4e7063e296419e42e18cba1ffa0d1c5491971024622083ef075e024426287b705c21e5427d87a8820304040d1872f0f8e12b231ac55d0fe242ea1b2c6350c1a0d9404887b71b66191e207863f9c9a34ea1b2c3650c6f00c431b436586ca176422083af0c7e00cc5478a8b0c1a400450287b71b661d443d485d30ba242ec27284e30d2e157476e463f8c1a) (ReplayFast.packedGroup 6 0xf44002818303721f0c0808441063a0fac1f7803d142a119c5468131036a2e048d390fe863b18340dc8441075e11bc3db83711b6618342348f03098a365431a8015164d08fe220846f0f6a1e7c80e8a050f721bf43db87950066302487a80ff04b20c72093c463024d0406080837107a200140c18043088211a40dc87c309f611fc1f58b7f047e2fb402e8fc9049a008c88f44fb802a36245bf8aed084a38347eb826904c23c7a23fc1b907a20014080915d08822fb410b860d17ae07dc3158be282030dc40dc83d1000a04041f483eb09f611fc56a8365170113ee2ff8441075e370c3838d491b661ed482784830ba511fe1f583e9007a04bc6df826f179d04060dc85ff07a200140c18469075e423c0d187bd0ec2040423f81a5002a2d0c70685190ed504060e9810088ff06e41e880050bfe110484787bd102a194c3db8db3075e068c3578765147215bc58e812f05850dc60dc83710c6e08821b8c3ef07a2001423483af0bfe423c3da8371034a005473c81a30d3231cc31b81f708fd0dc61f783d1000a060c0e9813302020ebc1f781a3211e1ee437e87b70f2a36cc2ff8057008618dc35782c3006638d487a80c5049a2eb41ed8bae85872f3c5d8863317b50886153900081cf05b427d403d87d60fbc58e400581ce00f408f800508823f7c2a58441209d00168c3811f0a9600141f582c30a9611041d7904f0f6e08843d442c387de0fac37542a78c1a1722002c11f088232a43db85d9075e0a9c3d4800504431edc6d9854b0c1a174c3488501010e2fba002c3af088232a43db87a909c613946ca87b50f3e1d446d9854b0c1a37d42e885d30ae213fc8788005000209d413882c306e2450c32a82210ef5021e3df873b0f7a1d842338086854f183408f844119521edc1d78deb1b2a0a9c3db85d9041a172433c42a78f721bf43db879508d2005415345c9875e11043db87a91b6617442e9869709fe172231acb1d16fa46145a145c98f6a1e7c3db87950ea22ddc862863483333a2c0884125808a05f406288d3024a3c4c18d8e8b04ea07f4015412789e217241dd403d81ce049c08f91871a0a06643ac826708820ebc129876d176237d45ed8277030200f414a8023173e05c44a5403d82fa09dc01e476d8a96433c3db876587d61d446d985ff08820ebc6af87a90ba6001427f86f48eb311042a590cf0f721bf43db8795075e094c2208df5054e2c745ed805714ae46945cf42a787d63afc1538b970bc32e74219c18123050a9e02291a5163631445d7419988822fb475f9023174e1edc6d98199164a099c3068df517c609dc16790dd0ba1066681187b90dfa1edc3ca8ebf174e0fac22090c5092a37d403f8be282ff2e9c0be8bb8824f039c219811f230e152c22083af08d206640bf90cf002a1ed47da854b219e1edc3a882a702e20a0c093417f88d205fc00a8d20833311041d7846900ae1e1c3db87b50f721d4437e8a57033200547da82a78a9630f46fa86db04ee1d920ccc7870f6e11041d781991d823482093c5ff219e1ef440a85e10ec21edc3a880811b6643248728d5f0ba6403415482a72252001400784ff024e038a219c0e7023e10cc21e8759088237d42208469002a08fc88c87b70ea211941d7876d04a61dcc3c681bf030239623c6c1c7168629cc900477396da1584639476d88ca071c5bf8aed24011d662198441023e37d41f784410f0e1ed43cf901d0956015c3dc86fd14ae10f42148465075e11a400a8759185a30fc1298c07037e06043f5475988d200543c387b90dfa1edc3a88e0f0a960fbc21e8441230a1d6413b807f092a365c6408765a192357c2b581fd15591d6622083af18e6094c67e4433823e461c23480150eca1d643b683250ac210ca3b6c441075e2dfc1298df516862b5c5b6476588d2005411f8dc108d2005422083af0eb230fc1298df5180e2b5c616475988d2005422083af0c9246143ac82531bea31ca3accdf519f91d363778d7b0f7a2004847876507d23f92304d1f721ad0f663048691226a44620ccc4690029039e07383d90331193e21e905723be3a0a1ecc43d14d2047a073c11f0332039c194cd05023d030e25a80c281cf152c22081c71bea413c3db80e703b7085c3a8860d08820ebc0ff826f04ea0ac42b7864f15d60f6451e40878076017c7208dfb04f60634153808703b5039e2a58441209e11a40bf876d0496039c3a685611d7e2f3a0bfc3af0882152c680904e81cf1edc3a884411bea11a43b6874d01ce10a4125856102fe2f345cd8bd71cae0c4a125ccdd002a2f520bfc03b0ac228d45e68b9b03020c4c0bf80c51e260c6c0dd902104ea39f412382fd1d1607f412540e780761d6400a8a35179a2e6c5ea81810626031404e831b06520d24810827501e239b474581fd01cd1db63db8441075e36523accccf1c3a30823a6cbad002a319a3a3c17102750f6680b83d904f60fa478e90d108dd1cbe22083af0c1a413c2b787b68333047c68281988e271a64023843d1d9a0f2c24a856b1cfe3792268c1811dc10f5e61a8fcd13e5066608f819909a21c4c1eb811f0caf152c86787b71b66393c3b243d7823e0f5c39745738d32275a1ebc4410c1a047c6fa854b209e1edc3da879f0ea236cc1d781ff0ba209d42b582b11a7615bc1f486550cae0f5a2b7c7511b6607fc2e885d31e3a1ea413a8d950ade))) (q (q (ReplayFast.packedGroup 6 0x1fbc54f8bc70b1633223f7c81b07f234ec2a5856b231643b45ff47b1823e00146828bf28c73005469a87b1196a18342a580051a2a1fbc69090d50c72433a3f7c0051df234523e3c03b1dd11ec669a87b1087a18343e3846100d60fe41da83e31a76169c824855b19e62e4c12a89868fd746345c847c7800a2e1430680050f87103c79991871a76311467287bf8ad600bc48147b1808e104c02f90331d9a022408f84cf0c1a152c48e419d91aa06748b2478f80b21d8440a834e8f1b32d41f88b588f0f33741f88b668ef7038c7d985108ee718042dd4537892a14da3b6cf730ed71c3c186476590ea2bf23acc1670a1a3ecc79d46b9a19a1ae434083ba84fb1bbc13e42b589c20eb4302844f05691d4e70788428cdb0a0c33691f48e5f0a5447246ad84aa4482258cceb19b614fc258466d902e178a258cceb17a631ac3568c2487bf12c41ef42a389861d4a14fca6f0cda0a8c14f466d920e0a7447245ef8e5e0eea257c4af0cd910be21785ee8663059c198466d88ca1d62179c65f05e517fe22085fe869f180433640cf806a033a129c44504a50be6278834e85c30be417042f58bfe349c2288bf085c30bd414882e0853f0a7c46d4759836a3b623a5c11f19751b562aa8acc8443088482d44b78ab6243c1a8c351096d1b163628beb196a064463f46c5846e2f040c98bb087f727b41fd89ee896f41247438cc680db01b425b82fc8d87312c31b8d1a87f71b0c4f8433981ca0ce40f540e5921a039454a8908867f262c4c6898885b3012406282d90f610ce67d688fd06720cfc4764337896614e212dc6c504b60fec19b86d513c91cbe343832e8dd704640288f708d6b06dc35b85328d2b152c83f46798a922e2228ec51d0165196e40d811e8ca709141f3414f90a6053a31ececf1c8e143231bc49b0e9518d60798e11049a196a315c53d09c2394486c45ff8886111c5f941b1863e06c2091c049059e06140919058836305b487583930efd030e0d880c289fb05d41cb86951c5240ac27e45f996ae05c459a4331889a01741984237833608da2f9ca6314be18b22e4c1b70fd907761cc854d03b90cc60c88330807b00f440e42a18c460a82298c0c50055124680d85f287df02843018e5a86e300cc78483c2865715245f74247848e02e2191c1330c650c76167818520b50bee24f83c8854f278c05a426f8d6a17e2112c6910ba505ee273832282b705ec195815a84430064845420189ca1ea20a5c14b115107a62a48b948353411c870414f8c1e342a098c53109b6199c0f4409192661ff2031cea705f500f6718870c800b0f4400281a9207a0f440028063040206a42208469075e0f441f783eb007a2d0c8ed81f7229d00f610083ef07d606941b8803c80c7074c10081a9041a04c40d2817922ba018c048829508820ebc306846f0f6e36cc3ca86af037a2f6c0118277029e085e2e98501129502462ec84410c1a11bc3db8795037a0a9c58e406380c62c4c5cf80330c1a0242100c1a912860fa410b41a9844a08841e881a9000a0fac1f4806308820ebc13782c3063a080418e803b10ee04f44578a3b147e3c940278129227a2b6c5d84201807621dc7e48bdb21ce1a64100431d89262f3a161c493173d09be1f583ef00c611041d78b611662284c507803d034a0b0c8ed913d0e5e013c29e8e3d16f908961e8800504de18347e4824d044909be11081a907d60fbc48d8b6084430f440cf8004842f461c0d441db979e06f45cd41a9844245740d4826f02620f440028179117a10a48ab81a500c6110410b860d173e11bc3db831d066a076a18ecbdb0d3205d435088a484df06a409883d1000a0694110915d042e0c720d4c13107a200140d2822122ba018c2208bcf03522e6a110d15d07a2001409888bf034a0884248863704de2c92248cb1909222f5a110c131117e069422082210c1a11bc3db8a41164d088609881a5117e18dc2ec8221163112467278e6088ff007c457422588820892098c49102620f44002847f0882461c306862b03ee31ca111cd8108223aec1118d3a8a33061c31e44ff8a96047a27dc03502ea0b0445882c11e1d131601a805719f112461e880050262457423f84c5033e1242262c19f058512462498bb088ff139c22083af029f18340a7431d8c6e2c72161cb430c6e319a11fc0351f29067e2a18cd682630f440028441035204c40318469002a45745cb413183a604c41d781a3047d04c6098806308d200540cf903d162508fe306823e8263110409881a9806e126c30686f48263018c098819f042e3012098c469002a085c5cd410182f238ba043c32502c2021a031c2c307a200140c181310a061244080804300c604bc22083e909ba3c94078834d13f207ec0c6853b115235243da904e80c710ac212812f088245fc3da8d490f3e3d3c4548d4f201e36340c6827b0b12007c030806303e217e40d480f0858711a4161801507d60f4400281830262140c4e28441075e0c740fb917f0f6e1e54823847f22663acc125447f88820ebc3ca8d9522662eb218ec12f08361372161c3d1000a060c0988503025e271402182c307d22b5426e8dbf1e4a2f3c51c8a3d066a03c41a687ef0e5d0b0e1e88005026204bc4e28183120a11041d7860d08de1edc3158d9503b648841614131837204c418e83eb07de0dc641186790e0d0c768ae81318086) (ReplayFast.packedGroup 6 0x4f420d801b1e4a00ec6c4818309ba03c47ad80f3084a10ac04a834d13f212842d58569070e18b4137814082ef40f406185fb17fa121c67740d78d5219b2061c0c30446067c061c0c303ee067406b40c38186035c0bb82af092610143078be70a921a442208211080a2f9c22083af147628fc09e803b07d23c9409482c315b61bcc5d842c3979e2f6c35084dd040a0c1c16142af880a0aba011c0230e5d0abe002809f0a920a320cec6a1033905de00a860f080a05dc7e4824d03a20fac220860f0a921a44108d13508d507462458bd082ef3f2412688af009e183c15740f5a1463b3a06cc2c104f2268206bc0c30c16101409e80d71a261a4406c8c3b01ea061c32285d303f620042aa8dc881eb1a4430587b081b3035c0618691027a182c01d8d890852036407a892e81b3060c05086a1072e257c4ef816d18fa05dc10888d281af1f340c381f703a204f4061860b1f9209341aa888d1146035c06c88f105b624621aac48b1849074600a813d0076030c6c48183085202543e680f5115e007c03080f301e20d341a4865d13f2234c2aa84cd03a20e2c12d40f58076060c04a813d06b60d5407a80f10cba132c79247cd8186182c05086a10f991b0e3488ffa8c8b1b0c1aa8645127e255406b899e8d8725144d2895f01ae0d344e546bf8d221b743614593991a31f463585750c5d030e2c980c2833b1834795892e8187067411c8f57080a04f42aa8feb0d7e2fbc5fb8bbb07d6030c5d48e4902d2063483040c39eae15545288a4f01851afe2aa813d1fd6101422380051a32322c4248c4902d610140028c490936183483388a307d2061c81e820503d61afc6744849880a001457f8b030aaa030e01d80c311f606dc0a0474f97722e9c0b48be288ff013c6b6439f873e0e7417e419d84723d5c5fe847f117e06742a18c911a560284327c3af089a476a23fcd1f0e9e313c24d803708fe07dc3278cee88ff347c3a78c4f01423cac0ba847f1922139c31b8575207a33ba23fc179035a11fc6fb474f9eae2ff40978eb30306324442481f719de0a04540874f049a3f8a424c0a10d423cac0b688a4908700e4327483f875e173241cc4471ab9207638790688a07390c88944dd830604bc26e85028cbb04cc0c281fa87cb19741f2481799b22f9c34e8d168fff43b45f747f1963e0e845e840a7846e029a3f7cd0901c50236133808c8c9f15d490f8f9085df0bbc1768071086d002e53888010016485a146d0ed17cd08e611c84e1051a183422190d90c9e1eda3f5c7c710362fb23eac45f1f6d1ec6350892e851b0a3468f801517fa08e41d6845109c20a043d0cec7001619f23c7c2651c8e06f23b5c3ad0ed63bb23a3c4e108a21d1a3c6c3af0f911d1e0cd8ef505021d1638380aa8e3f04dc1ed45f58ae637542fa46a38ed6370a327c85b0f51147e28f8878851b08e4146853d0886460479741af9a763a7c24a83e9035d147e69f851f1ee517e629e90c88b6b0fe482491811a75063e2b5818e8b1701c40154587889e4394351448f85021c7a1dac19b1c310a3611c828d091e0fe47668d3b0afe15ac21e83b50b8e2e3c2c584e10b0e114469b88791002355a2c3cbd30b0e2fea2c5c3f90b39123e8c38239051a067c2474587889e161a247c40f1d9a125469d856b1e66123c2078f331d9a125469d856b0b6a10f402385f90af2162c233864f156e2aec6128c9d1d4e27dc47b83bb09ee31aa2c5c40f1e663b3424a8d3b0ad643a42c5464f8062095427084950e8a193c62747458e960ebc22486d1a33a1dd2327c03102e2046409d87d70fa61d1438a8eca8bf334a46768cc5189a015c12a8171023204ec3ea85648b6b13842278d57100e35e42c38c250e8e32722c3c60104aa00c410a8aa4891f2d945ab8b350bf2123a146c19d0519123e01a864f02750a362c98239091e18042098ecd092a34ec2b58d0d1e6613842da858b08a2161c6718c430cfa00d4146800d0ee9162e5e98ba30b1600d4327d19d0fad16d6686805f1e7204b469b84670c9e1472247c2390826138424785b508a2138469d856b0cfa00343d745b589c234ec2b58bf1075e11243d7458b978a1d1c5d1448f88263ccc7668d3b1a1a017c82b8e3f1e72058413085b5025a133c1c6869901420604247820b01050d3e8768bea833b10f40ce4239869e1b4411c8d350f1a30042c5915c8f1b00142028d2e869f0d3c368c689047118e60288a708b8f127c1da83f90b32117c16f826d10ea12fc477826b05c604542e3842e8b2736042a186d08b17348c1f88b92869f0054691429b8f7a1e3c3da4239847234d431c87b10c1a0a6c1a7878d0f410d3e306854b0ab6247214dc29b19950b5630685750b150a6e69a86390f62206c032860d04720a6c16a82671b9e0d3c22285930b1244643de88151802170e143822a8b27101c49d84c90b850d3e6828bfe85ab3414125429b8536152c867918b0f6e1ef43da85751b661d8440a8beb15ca0d3c3b3429b9a422ffc2ba844714a508e669a86390f620fe469d856b1d9a183411c8a9f178e162c3f88cc884731fbc6c08ee10c1a0fe469d856b1d9a10f41da83d11e661fc43f58239118e09545ea8cf1157a162a11cc60d0ad616d455482d50b4e24b414d88f11252239424e8239104e1fd48c685928fe30fe42cc845f22d6412448e47ef8c1a0fe469d856b1036)) (q (ReplayFast.packedGroup 6 0x42348015000a183401983f100323c8c3f8806f1742126c6f390f080df11a400a80051d662ecc5fb801d89ce001401983f106c21a442a487b70f7242b470786fd092a05ec03f8bdc803311a400a8005074218341f88bf5149629345eb8a651772100c334910b174e08f42cb816b030e09dc4ae85ad00dd000600c809d0002007434a90ec8197184c11c409d803202740bc915d050e000423480150c0e00742ec83bd01e2288c16a82c30f0e1b6c13b829521da152402c85071295027600c814907d2006400282870002181c00e8445077a0eb407891ab170a0c3476287c91d861c3c3c386db0b1241f40228277030e013c891809c803311a400a8001003a2c8c1d6860703510006000801901960fa40cb8328819700048ae801988d20054303801d088a17640d18b17223237d43db8b1b1b6643940c082830ba60a542808894800311a400a801d0bb20ef41158287000a070c2798eb3035a05e40ac8019004a032c00083e9040e285c59982d509362d8c1618b6f04ee213c14a89988003070c1158005050e181c00e8a750caa00045328a16838708ac002801d088a0eb40a483e90aaa065c50b8b4505aa139c6ca8b630eda1f24407818d16de34fc0c3863f2229065e853910b009e16246b68fc50b8505261438607003a0eb48478197038629d43db87b5001219543928d4900023dcc15889ff02923a82115c469002a00741158b1514ca001458f422b88d2005400e83ad24361ed41cf4207888a442c853858903b63f1411541db803e013c7c18df6834700742ec83ad06562c5a00ec469002a068c00e405b8cb22efa00ec3a107e200cc22286070dea423c3dc86fd0f6e1e546d988d900b612541de8e13093600742f081da803b010c0be839d07020314736809509e6013c0ae801d06922f320d1c469002a0fc401984450c0e1bd424a908f0f721bf43db87950f6a001446c805b040e126c0d18ba0840f016c1f88033088a181c37a8495211e1ee437e87b70f2a1ed446c849b034629941c541a382f20fc40218381018a3acc736804f1d2600ac74a8387059e137c10386a480b70fc401984450c0e1bd446c805b075a068c24d8b9680b70e841f88033088a181c37a8495211e1ee437e87b71b6623641d681a31c262eb403f8bae80030a1c3038005088a0eb48478197038629d43de800100b6205474086f51a7e15c42b68591090a1cf2161c6990c3a1d9a0a6c2c302990f3e1ca9088847b2f8c5d3874f093605d453286d917fd02e611e80b88747111c2218b22826304c4299432b962a094c592428b86560a2c5a8439f89f22c9a1cec04302fa449404a84290209079622e81e50cd10426035846110661474087865302110c3e002811f061e2e821c7cf23023d0e2e72a8ba4870f0fc41d6866f1f6a2f521c0c043231d0df624a81131af90de60028b7885b7011c21e845f07ee04ac69d887505b50db6018802f185101be2018e650aaa12cc885806f1cba16942c0848d09ad051e0a3880086b7197c1f24355846e2a0a157c381055d09be56c826e869b01341e7857d097a0f2a0adc4f3035a056c13c432f88c206fc2798ea50bda14e20eac16709ce0752195c17302da00fa192c4690bf6183c11c4307a0e62e1217dc6a90bc90b6e2be858508010b0e6d28268855f0cbc34285ee84473d1476d412b87ee0bea036c3f908ba1ac4259855510ea01bc11181b7025601b2137c4f31bb6371c36a4269888614f4292422388ba155435884b31d22005c35e8f74842304fc01641d583aa15ca102cd971f663dda0fdc1710c9a37920f8c4452232436408f8e85196907b62708be083cb100c43a41d5863e42320e8c16b0a5906be01c8fda833b02f401b84e702ce18f476781b303aa363a0bbc6011c260a1c4058763071d050634c80bf8aea02fc7c8413da05a3e42097c37906fa427a094c53d09c206ba061c6991ff5006e061801b082234ec2d98eba80c3110c41c401b8926101481e80c3039a006c030812f06562f9c22083af147e28e451e803b0bf62f3c0a08335030e15bc19287b7084a10ac23583e902520e7409e861282832f6c13c8421012a05e45d8412f888e17ec14088af205e3f22030d03d0036030c2fd8061025e00148f68bd0825f0fac7e4824d03a1018600d80c30bf6111c002812f00c211bc3db8795037a19c461140618186006c097803b039a0fa40308141030e0c94212842b0b5604a41ce813d85e204f47e481f10b5a368c7d74141840a00142ec86a11e5623cc09e8fc9111e16b42dc85b3060624ac49889250aba18c433287490b1904be0028447007617ec09781831b1a007c0798495028211bc26c87b7148233a20a0c03b025e363402784470bf60fa4047824d224103c622390d901b3138443c87b480c3184c061401b892601845f48ae30076030c0e68405027a344c81e841b1f92336c0948f250b5a16cc68f861300361a4461d80d915b617ac63e40d981421a8410280d880c3030c0e681770c263f242d685b3003622bc0308261049a04f420d8f25207a00ec2fd80f1030e0d54192849b084a10ac2d58141073e2b6c0fd81f10a7615540c6836d0b2503c60bb8691018607343098fc90b5a16cc00d8269049a40f401d85fb01421a841cb827906aa025404c89a302ea05e421481ed074607943f684b122da15d435f401b915e01847e4826904c2) (q (ReplayFast.packedGroup 6 0x14009828c80ff126c0ce406f8712449a011c2c103f5006604390d68027000400c84690002006c08f860d0026152c011401388d2000400d811f000a183403781c70026290c2088f331e222e8424a81710c5641cc5f9406f9a0a11a4000801b0cb6004a00cc81b0027004c23480010032006c27f860d004710f402f80410826235404580891d9a133c2d9891c8033008c0098019023d008e2a58013000a195c8768bf48027004c00cc00108d2006a009c013003201842da4013904a0006000802300260de40008023002601fc29e8b7d00de3c8c5bf406f8002008c009806f163a111c03f854b16a614f45be8a651686139c43c81970f6a3a72037c0010026008c03f853d16fa12cc22e854b16a6183403590a9058e0da41f383e900de2dfa03fc0130002008c051807f1df20004009802316fe2df4270844308c201ac306846910664014408818d04f61aa411c8235095609a40a687e107d220541048a0080ff42ac0098023000201fc051d0ed163901fe009800100460f44306806b01462df486c87b70f6a01fc3e08b7f02ca12ac3ea41658ea2110c2708269031a3a943d4827b1de5028e23080130002008c5a983d10c1a01fc5bf90a909660fa47fa8473065e1edc5a18e0f1bf22e0203fc4450145004e03f81650046001450e8a19002614f418340138046001450d8a170c1a068c19a854303e22d545c290d90f6e36cc30685d30d2e004a0f8c0050046059450e8a1920e5068e00280230c1a11a45b780db034505960028023170e46a450b816509fe07c458f82c316de14645b1874d23e907c62a181a516de10845a24165800a008c5c391a90147413c3db87bd1b661d4440a816480ff01fc00c80a283d3352428f4165800218348fa81e88147008c1d1860d014604a61fb8d3b0ad6002a051c02307462c8c29e8f1b2191002e140800b0ba101fe00c8f23014607c2009c68d09c21d446d984430c1a17443d4856b00260ecc1d8812904e209d43c4816704fe378200cd16f003101be13d858914e9008e03f806f0046000430681650a7a436452a87fe8387061c88a4165800237341a7407f80de008c306807f0bfe103c8c38d3b0ad62454002860d0c722f4203fc3f91d9a125469d857f0af2028c21e804700de008c0b2859908be1e4416f916b07be21d402784bf1e66171c0e685b3022a0bcc4fb84df1e8a19ec340864304f601fc2218d3b0ad617e203fc60d038601fc2a4889919e5070e30681c304aa20ec19f8c0083872f546138c6d088e05ac3284165804601bc1fc80a302ca008c1fc8ecd092a183423490d90f6e383c41880ca82cb018469d856b0c1a05942dd860d0c722f520b2c63917fd01be000806f004600140b28d150c1a43643db8db3044a34620b2c40323a101be01180050c1a11a420791871e663b3424a8019033e1d2c3e1860d21ae1edc70780050c5620c40b88c488033103c8c380470c1a11a486f88c50031008e0378f2300de059405181c308d2184c000860d004503be13b80ee82cb01bc79181c3040601bc000860d0806429c0278165032e16ec5e74165800218345f6816519bd080e03781c303e33b846c0804707f210f41e5829504f20d4c88585a30b4e0a7a0e1ce8500dd02766fa817311a101be037809d000200140e18be71a2e205c0008eed0e1a205438387511b66111c002860d041a07a20adc15b1b0107a60f485d080df027400080050c1a070c68b806f088a0004002820d03e206940fb8c7b084233da0f8c0010c1a13fc0f887b70f7a36cc3a88815088a0014000860d219207a614185d304e246e434b82030291070e20791871a7615ac0cf809d09fe183448a80052316339a04ec09d000200140f48be7088e207c6da81c283d30014023840f05de34ec839856b1486111c45d8b02834718346ba904e82cb111c356409d8002001404e81b50aaa069447d868918f630e4273816b0386346440386910a92380a04ec001000a1834234874b038e059427f81a319b2027412a82ad0eba36cc0e141a3834630e40b881190386201c39c81e11a31070e7818d18834708348c28c7b02ce075467b8277059e06244a6895512a620a44ab85b909aa0f6a0b2c43d20e6103c8c3820f1a762acc3df8a5a82b301dc43f41498fee164204ec00507323462037c5bb19b1007627983ba8033067c21e846107f234ec50090931d9a15e42d285a305e608e420e84bb06a21ae41fd4001803201bc000869521da0072000c001003a01bc682838e800301bc00e8019000234145ad406f803a01bc00e80050032027433c90ec813b3c8c00e8005088e00640008a2914562e1c532866916962ce433184e702d607a4328406fa1da00648d3401d88d2005400c801d16460e8c30683ad09c21b0c593401d803211a400a8005163e00047918b248033458c234801907e201bc00e8403096d007630683f1003901be30684690032005400283f1023e1fc418791a511422f7200ec4691e461b8a00cc0190c1a11a400a800500660fc403787f105ea1bd424a849b17422fdc09983ab003a2eca037c00107e20064037860d08be11a400a803307e20eb420185991e6a354c78a887507be013c03f847321e233443da87b9092e12642b586fd00fa09343ce85c1039a130c33389eb1c760acc55785690cd501fe29e8549180101be2348015075a01840b28bfe8033) (ReplayFast.packedGroup 6 0x12c40054135826a0b2c1dd456f8d32382a2b4c0a105860a040d883648a9f081c00d854e87270a041c945518d221f9a2a7c91b02c9152e21c8f9c8a530c7c6d5447780360dfa1f1c4950c5d088620584590872184423b859907c506160198185059e14a4110849502263b222a4c25503fe2f7c6b78fb08a8b19f45ac453d8fae202478145399a1a246c0a743178322066c649412f80860314097817d062d149602885248a630644296c1671bf21f440ee452584aa45342b2451f92360daa283c22b123609a21a3c347222113fe8c482b289f3028456b891b033913761b583650502204a02ac39500a90f4e1cc869107a513661bf832b056e092a269cdd50abd13364038d791bf1132e7bf88a8890f18040a791c323ea0d846bd843d0e8504961d08a9908a618042658361075a121c0a78125007e10848d280a0824b049469e80a0824b384c3e4880109be35ec09244cb887a18042298f59001512fe7f38706897b46940b244bb8e0e35b2235cdc308d63dca238c19108e1007622b801c85bb3d4416e864b1d3d01c60388530897336543838cd2896f006c1bc44b18bf6182c11c439b9c261a644a742a9850e180469f85d322520aa41cd878b203d0d3632f834c83d3114c0f444af8c02161a082c17d0209029e22880a68933139c3ac44018a8e12621fac62308010f8e1fa83e2885f10d421744a189de12ba031c40f00c5126630290428803187c200449388a621e21f7c3af0d46137c1f7448d88420282081c41d0d3501c6081807085ff1abc0ba8801100a35ec38a82fe85f7181417d4215800e0852245cd4f0e95121611b838088e700c402882551b7511c60cd824a88df3cdc383446b832208aa1f1c45507c645ac00b90b288d32d4c34e8c98888f180425c438387063fe21f7c601050e01746e191090e121a9c3d190870a5d000600083ee888b00048b64443800239a2220c0010be5009e0008026883f000489744138002465a090c0010241101e0008a78880b000450f43fb800228821f9c00114f5028600080a087e3000458243eb80022bca1f2c00119890f660008a5e8767000458443b180022a5a1d1c00115350e860008a9c873f0004523438f800215421c5c00107e50e1e0008d3487030004661437f80022e2a1bcc00116f50dae0008d1286d3000468d43658002347a1b0c00119650d6e0008be8869f000461d433f80022b82197c00115c50cae0008c4a86530004626432580022cd2187c001189d0c260008a62860f000460c42f38002347216fc0011a650b560008b8c858f000469b42c58002331a161c00118f90ace0008c0a853700045da428d8002323a134c00118d5094e0008a7684970004646423d8002324211ac001168d08ae0008c84844b000469442178002349a104c0011885081e0008b828407000467141f180022bd20f6c0011a55071e0008b8e835300045ab41a38002336a0cec00119d5065e0008cee82cb00045b2414f800232720a6c0011849047e0008cec8223000455b40f180022aea06cc0011745028e0008bfa813b00045e2408d80022fe2043c00117a501960008a4480c300045f8405980022c8200cc00117f9004e0c4803b1fe203142798f130376408482940058aaa409a000c013000211a4043801b064a006402c800507a2206c3e38061052a019404690d70f6e027441687ea813b1edc27090e4811b004c5e083ad03510196009800117d62f1c6cd83ad0a96094c867809d05062edc3db86db1e4236cc13b8181042d001602c80010032021c19284690036053408f83ad002a152c2ff800508e234045f9405980020064234801b010e0c9402c8d050002047c40d9147199101666828447000211a400d805901b20d448274059800200ec234801b023e0234203806506b60a1c2ec809f04ce071c0098cb5153e0b0c36d8277058a306c24d829506fe0e0c088836513321d6c1b5805909a60aa4184899c8033021c19284690002006c078819d000a006400a80a321ae1edc3da8db31caa065a051c08708d2000400d832501e2067400c80150a960014009824b0146366a00cc4690002006c0ce80050026053c0b290d70f6e1d440d180190fd610945f38d551c81068e0028609029d06760098001023e206c3e38bc1177a2f241d685750972377c3788495007e1c745cc4197a37a2ae45eb4019800a004c00087eb029e345c5f38545003105960098001179e1f1c66c414f802600045f587c71a2903c60438325029e03c486b81ed0f6903c623480010036004c08f881b01e232dc2438ca0829f021c192814f0002065c40d816521da000440d84690a9e032a0cbc087064a053c002848719c9053e22384690002006c0098ae5196a001468a881b1a420a1c0a7829b22310596234800100362a7c64f82d51991050624d8140829b11a4000801b0c1a004c08f80051a2a435c3db8725013a33dc8d28277187207bc4a3818118f5021e00084690036021c00a8825023e00142a5816504ce053404e8bdd032e107c38f8ba102e214343eb88091e062fda0cbc00507b22fda04ec54b0c1a02720b2c4690002006c412811f000a183401d841b002a05345e885750ce205945ee84b9237a1bc424a880517421d0409b81890c6905962a5809c829b11a4000801b104a0ca2051c5752315021e23480010036071c0098825023e152c0028adf240e))))) (q (q (q (ReplayFast.packedGroup 6 0x33745be82811eca350c05240278026003c1b08071012a02841ca8173025e0b0c0c882c301421a640138e5308410256007807106c20254161819101ef14b41b240958312010c19f832f018a3fc41898d11031a07040dd831b05fa3d0c6b1823b06f22c1c1b5407186d21d1c1b0401380e2169c07b80131e46076c28384850279004e04f800f0086004c03980f71e460bbc231817d018a3fc4279912502ba02540c681c1037610ac08280f90d420e94791874b1cea07b207cc0c502fa010c68883490b560bf473680f904da12544218202825f05f4097889a81ef003c8d282708027169c007801301ee04dc0edc14f1e460cb209bc2711e4604dc115813d8a6207b209bc1890086141c02e844d03222b1c7c7852d0e0e065c39f87950aea06ba07bc2271e4603dc1068207046a12f41988443014103de09b826707b609c2009cf23001e027c0be8ff11d6e07040dd80f7002606a41d0874b029e1c7473e844d0aea00e424a8d93078a076a009c4f3018a05f40ae831b1e4607bc27980c502fa057404f8eb71e46010c09b841b1eb604f4009848503e103de00780f7044f42c40d440f789e6003c062817d02ba0c6c79180f703df358c10340f789e603140be815d026e34f407b813d825e028430d8699000205cc4ad410580a20fb412088a8814f129c87986a105a501c60f78071044e04141d286a1014e332c36d8693072e242a082c22700e6003c04f813d0d420412113c073001e027c09c813d0876192414880a7197a246c64f40a7807e01442288fd9014d04e6274800e80e307bc03883a50c061a841998dbd0db5041621d84151b521844021817d1d6e227c12281050272135426784f520c610bc27b8e6d0b36165431682271f120b4c8a542458086031475b81051eb6418c12f842e80e3003c0218073013e0624199813d0876184420a889f0c920b841488071048a06446a58c94848b13fc643852d1a5d04f6007809f027a0e74238407180860bbc0c480c51d12041427a842f0b361654122862d00e23d6a09ec39d039204f2199cdcb0e0e114419944ff87da11340198eb504ba420c384856b049a1e8c2e185be86cf0eb476a425f8b2a3d120f7c3ad001e07bc2ed836716b21144270825f09d3027c1ce43678bb6164a12fc237106907be007809f03de06a41bf819b076a0e7405081c9046a06240b3889083df07bc23883ad04be0e0401f845109d220d212fc1ef08e21d1c125852d070d07be007871d092a04dc1d681ef070212c422884e104be030c050425f8c66210c0a741ef8e8e352c1c341df80020e9434c89d8827b156c1a888b2805310ec8a4400f83be04f42d3813d0052003c0288f2306d6113477b8d6309ce0c6c2d282c283bf04f401485a706ca352c1b0413d805204f40ef8c3c827b003c014813d09ba43a41b4413d801e00a4028813d0cfa32d209ec6eb0217352c6914029827a042c014800f03de3c8c10483ed089a014427f8f230412155423184f3217a0c3c4008f0283df042c007830700523c8c1048acf029a07bc12bc0a1072a168a0f7c277061e14c40f78181056505a62be83c08217042c09ec5a70051042e014800f04ae118c019805100e63c8c2aa849b0616042c0de89f50f261e641018d470e2e35e409e822b017a139c0b581691c96144407180a106361a2c15f818704ee0d9a09ec5ed0d2207b2085cf2307d6126c2aa8463075a027c1f485c70bda08ac05e84e702d6144431b813d0ef61f3c3e9856b04060afc6a48d470dca1c54022857b0ee207f406f818d045e044c098825f096a042c2c545ed82f21fe40f6831b0c1617964bd8dec86170fb40de87930f3e0c14255844d00a20eb4185425780e63c8c24d85e10e96046412b817107a62a122f0c44d07da06f441087928b8f3c8c3488a848b8716241b143d38a9a0f4a014d019005116f620a903e8b0338ec2c085bc805300a40ef832a891313847b44029801e00a40ef84b1070e1a4424491b7037912261c386910962126c244824b088a05ac6ec448980e6122479a801f070e1a4425881790b6b0a042e988011a9235ec0528ded031a1da20efd0e9001d00a600780290702046424d8171070e0d441e94029801e156c1a885b507d20fb40ef845f0b323c541ef84ab0fca0b1424d8691122e00a449045b588a20eb4270915e83bf1d2c0f681190336372c7be81de8b4f10ec2c3c611020d003e80c800e8a8b02f40b181910295137630887aa801f003c2a2820709ba06a42c3805d089a3bdc6b184e7063608d42d2c1790ff1161e0078586807b0e5c01e44dd801e352c0e3400f8a8a003c2ed801b09ba0d82007c5db0036003c1838d4b061d003e00d8545001e169463b814e8b4b003c2d28c770405169600784848b47380405044859236352c0cb400f8036003c3a58485003609c605086990d420e94000890a801f003c0b7cd4b03d9003e24280a102de00ec13380370502208c38380810ea21e54138800f03fa126c3f78ece890b00ec13b82670502208c38387510f2a09c40fe8fa504590cb648d874a85230ff4136843b08be18442cc8f151e463e1426188ef15520a4419685f088e311c4242458d969a1a4c5a045458b1a206c2c891371e46013c2a285938e8e352c5c945918876156485c458d90363c8c2c3c379075a0dfc258845109c216167fd8691038d15f6723855e8597) (ReplayFast.packedGroup 6 0xcfc2aa8df1031a06dc0d682c304660dac259840304221e02119c4e70466075a122c43b026d09060d69126826f04dc0e1c41520d904de00184b703ba1c1c6d981d7026e1a7405081c3034504060bc9037020108ee22e8336805b10542a984570966356c55a84b31ec21e047c4802c84670a2440e833c846310c421a83cc844f13846db41fb89c613943d641f5800632fa007c00f196d07c62b18ea683df17f474641df846a2094125411b877e0e2c06f80e30f4a046c3b741d9853a07620eeceed03ad076e11282df076601b20ebc00f05e5074682686da8383381c09841bb8bf6041a0aec6911729054600d82d48297384c6ea8572827b1084125413983460dac12a80570ac904de70982f2825f2714179412b89ce0ebc22585cc824f16ec0d1411d889e1732082c6011c26475c5644003801e000c082810b8ab2152a082c10b001e10f409380470006155400d8105013e103c791820f1d9a34ec177849f094615e4839844107e607c437480bd02d6139c0c6814a8217003c21e80470006103c8c383c9079612542b5811d00a2025433e83870c16042a08ec01b08ee18bc0e34105801e000c0828463114e06b42798df320e50416082800f081e003c001801b1d9a127c2519187001e34ec21e811d08be21d483d8f4b07e2013c33e411d8962080c103810b84aa123a082c00f081e34ec2b5844d0595000e001800f0216000c00781050006003c08e8f2303e20fac839411d8256003c023840f023904ae00784d104e104760078f3300ba1134095811d07b23ae4129412b87e63ae4184411d801e41c4001410b8872161a082c3a1153241ca001c00f00063d04204810b023a3b3469d8495093e128c2b58105007e05ac60d862f183d041600781611d9a12547bd8d3b087211640b0809f1d6e003c2b5812b15460412095c62f02550476085800f0006102476684a3093e10e422c811d15462a846658e3b0776137c348860b0719047600185db023a04ae8748b5c823b000c00784091a7615ac08acfa11b39042e00780031e82102408581151d9a34ec24a856b02e2059c606862f181d0456085800f00063d042048ecd1a76176c24a856b022a04740918c95056e314a08ecb3717262d242a6839903221c8c7964115801e000c2ed845908120452085c00f00063d04085874702e2352c629410b801e000c204810b023a003c00184091d9a128c24f800f1a7615ac7668495087211640918b0d161e0412091cfa10abd04760078459022b3b3424a819b02763f3c3e787d900a201747dd873b03ba2e22085c5db0005041671d89e10775004e0c08f7a8007003c0dc800f020a000c00983070702042c0e8803e821710f4023812b07ee3b34251845f10ea2a6408a89e11a75004e007800307ee3b3424a8073002613641aa87071c1e15043758d970565004e007800307ee3b34251843d09a202841da832b07e21a6416d83f505ba06741d490f68007004c00183070e960e0408e800f09a2138418380a102ea1a641d7800f1c3612547ea8510800701cc007800309b21bac24483af0411000e00784d101420ed419586990232085c0b9800f008e10f408584950246067416081fb00061c6438887851a920d0c0eb88a88247461c007410b9f7e003a082c00f020a117c1fb8875103606a4202837f064a011c21e8ecd1a7605c40958495094604ec08a87cf1a8e27842094105801e04140d4837f064a081c1eb80a109a2351411a4105801e3c4424a810502160c1c3a58381023b351401f410b888a042c08e90fb1f9e059c159411d801201747dc822a82170cac10b85450495041600781050a721d2a082c55b06a2041405086a103bd0416007843d066a1d1c27c821681f336f40f540c38d22425479340a58162006a013c2b9071d004e04f844d05e9003e00780132236004c01380a5001e3acc2b480a5001e3acc00d818302661ccc0f280c3014215542ec869900a203e4115816d063e14a41c9818d0efe04740fa40f98d3200cc028844d07da358c41184211dee030415883210e0e1c2420384e30ae215b43d687510f461fec85d83628187028411a864f040d029605280c30346003c099873303ca147a061c0a5001e04cc399801b1d660794061803300a2141c27380f90aea152207cc203089a3bda061c3ad046a05940e3820709ce15d4305844d0f5d0296007813303061ccc2aa911502460f6c2148df10b9208ca013c013004e0da487484b6804f029401380a1075a006c34c80c301f2092c258831f0bc903e62288051088a3bda013c00f014a060c021801b026603e4013849501e602ec22283ad020a014401980950aea12c477f410586fe08d422881a1106903e60078043026609dc16783db063a093401282310ad612c451240a5814a0eb4050800f0306006c00780c501861a6425885b481870dfc22884e10962030a052c00f02660eac24a801b0646009e01380511086025633e819c804f210c0b24013804e169c009407188de0292009c027002601c409c8095196a00fc0098151194902563a3810a80e310ec007809f031219247bd80950d8a01c45a98cb5193201442288281144d01c604f80950d8a01c204ac00f03123dec04a8b5321d232d204ac00f0086062444f843b1ef6192403880c50312010c0c6819b1da633745be83491c121492038c00f031210ec7bd86490e8e)) (q (ReplayFast.packedGroup 6 0x11c21d83cb0ad6461c2a48ca0815b002c0588417200602b42b58d3b0196033e1d683af1961032e0058417015a15ac69d80b115a210ec0658453019e32d42ba8c9f2162445c81c8c1b0db6044c1438601006e126c17f40cf882e15ac69d80b115a23ed44008a610f9e13847bd8161087632e42ba8ca3222e1f240e840cb801602c45689003000607d4664844d09c216dc66640ad801602c456890030006002c7bd8161019602b41d78cbd0dc23302065cf7b02c2332408a8ccc815b114c05680c389c22a92056c45300163dec877809f19961a4489891e9050e139c01f80130db61a841cb8295136d02ae0b88122814b21f433b887a812b139c7ea8df880f73f4c77640718c0a475202ecdd514c1003627083ad00b90026004800d08a604c4004400b814a002c2298071015601c4005809f073a02b405080710016006c0618323012a01440b2407180e20294229807b00da111477d847680f702941438453019601ec6a5823c819702b405080a50c02002c092803f03520dd427391a50ed6049a056c00b014a02b40bb812501c501c6052807108a61384872870680e30a1c7768f731eba08d400d82368013139c22984b9061a00243968d4c8017032c00580a1019e20044038d7901c61f6c6a480a5050e1a640bb8d3f060e05d40388381104a122a038cd4908a601c2071c0a5019e20046a48eed02ee06a2067ce130149032e00580a1015b006c0528e13100235243ed849303d23bb46e18f731a7e137c23b8207031a1a9c11d407189c23ed4287800d0a3602b202ecfd504c9002e071807101860834052848700e2002c02e80e3104a0294143845300f6033c2358aef058501760528453088e488c762849b07d2139c02e82b28017038c03880a50c02114c06584e12386002c20d8fe506d1032e05280030926200453080ca81c701c406180a50d3a0a1c2298003013e06a4192807b02e2048411a40c3814a1a74106860108a6006c036847709c23b141bc81290a9d01c6038801b0186059403680510129030e038801b01c609dc28c806d014a030c07e813721d20de2061c145014a18041438003013e13840618501070504de1d680a5050e114c3d080fc81c702940718269046a01b428c84450ed60b0a071c0a5050e114c27380e30a3201b407e8f5d1a061c3c1b3834e81fb0dfc3b5836881c705340368d03033901c605282870006027c03880e301fa05c4090826904ee0a54467412183023b9207ec14d08660aca061c24b0302030a071c071029e10cc01f4071814a0a1c229814509ce01ec183814f02d602f413b8d8106c201c41d6803709361dac40784231a7e1c5c3948d7901be038c7968daf0a1a144407e83030d8e048203dc07b001a04c60088f8e819f029420d805c814b000c05282df00da0f946a582c681570a042798ff111a6063418d84bf01550296001874707ca43a40a8405d80ba1c1c06780a5104a370c0b740a580ba13cc383828908a63aa405240cf80da0174383828908a6033c75481a8819f0174383806d104a370c3a5405d8512114c0a2806d1b661d443ca824f0262033c1d883a3060e0d841d681bd1d9e1ea410085710ada138c0fd86150f4e1df409b838b00ba18046f68e13200e0c9c1b981ac826f0fb43a5910b0b120382098c4f30382234a067c0cf1b66298418740cf819e05dc05040dd8232159c06e40cf813e06040b88db305121d4478e800314c2065c13b80c3852a252a054c3ed0785029614484530e0e203c0548dc30156013c103818d08ba12cc1f3868f047501ee0c88d950e8901c61b0803f075a3652036c1c30006033c22e84b314ca029403d828d02b6100c88585970aaa01b401980030386126c0b583b3026e02f4273828100e20634098811301be1c6438a82c710121f4c061415b8386000c03d83b3019e0794194407b814a033c259845d00da0eb42aa8453050e3bb4383870d102a056c0528eed0e121bf4383879500da00cc02880cf07820df403d415b87d2442c2c487a909be36e42f340a5819e299405281c300da0eb4001851505aa077c2298d9503860294067840502b60794192415b8e0e000c0e180a505aa114c067851514ca077c036863b07d211fc85340cf814a070c03685550006033c16a820700ba12ec16a8751043a08d40bc87f9063637b2067c3ad019e056c2298eed0e0e06141f682091d663654115418582b6114c77687070ea20a1c1d687bb036e06140bc87f903830c6c13941859dda1c1c0c28209043a0aca0c2c0330a2e093477687070f2a0f0c2b58db3030a384c05041b7829a3acc6ca826882b70ca41128eb3089a3bf414640cf819e178411240cf80a20eb422982871dda1c1c38687090f2a20540de83ed02b6080c2398255019d056e6d983ad0c02178c3578d950d4e028411581870482445209bc0bd093606f47248799031a1c5c0e0406d826e01b4204906c80db04dc0db91870a2a075c0ad869d04060444036415b8a2a006c0eb8047087a027c1e882ef0dae03c43238fa309ce056c13441d78006076c8c388f5023d06de09b801b080a01b410383af00060b542298047087a0fec8c3840f1f4634ec2b58aa509ce056c11a4137848a04dc25b41ad88a643f40564137848a04dc2aa84250852000c0d685351d2206dc0bc83850ff106de1b583af03ae114c1618d950e0e07720d6c245026e) (q (ReplayFast.packedGroup 6 0x166c56b827705923d1c0cc8429157d031e24a8f1100f902b6001841b049a099c043809f015a0d6c01c85d7003102b6001841b04ce021c04f801b013a06e478880d9092a05c40918018814b1aa422785470a4d027e001856b0aea34ec1ad409180060164048801506f10246048837f09c212c404f8207075e11242c2409f80060164048837f09c220dc31082d50b1212ba048c003008e10f402c846507f610147d184ed230e1a140cf8ddb0352000c02c809f22de081c0488234813f0fec202907281230ebc16a844b012a071a03cc02f00f101f600180d909360d6a002c45b036a0aec2ab85f7217e14144ee829300a6131c002405188b62c02007c3ff0b39002e06583ba8013181406b4003801e0144001800b00fa05dc00486db0122352c64a8013172502460288003001e05dc36d8009001610ec34e8091192a2b5c679409180063bb438487a30dfa1c343f187610e0e36cc070869d0c020a1c00780510732173c35582ab0aba18c412c8665104e20bc3fa82970fe6434c2bb8647060a109c27180ff095901f6865800a80f3046406f40518e8e003a016c7410f2e06ba001c003001e002c21d80a5005a01e4021809f00a20fb403e8255012206340cd83171da63fbc678817d0d0e1054324889f068e180c36d817312b10246052805100fa00b41f68033089a003c4548da704ba23fc38387090e0a045c3ca87a30ffa0f0418287cb092e0ccc2564051813e002c03c8f41014a0144001867d1a4101f6016844d014a0144007803307da0dc4841807d208a065437d86f90f2a35243cf83c11a9e0d8c1828497050a1574048858e813f031c005802d00f23d04001809f015a246c66f40ad80f200b422680a5001e000c01983ed210606340c88ff113ea31ba04fc00b08ae10ec20a80c700f200b422680a5001e000c106846d013e00cc1f69083015a064464b40c7801601e401680a50006003c0e9843b04aa027c1f680c7082a33d432483a50c0607ac350869913a5031e01680a504aa027c1f6800b082a02b600783990a9a002c2a9800303a6274407580ac813f002c22b80791e82003c001843b1a4a337c2368531190101e6016844d07a202940288073001e000c005843b013e03bc07180f902e204644458eb900f2095406384571a4a011c17780fb003a29fc27640fb8016102421a800b08760af40e684570aa637bc22683af001e000c04f8ecd01fa107401e8685052a0be489c84c1031a22a426587070e16120c39c81d91281031e00180c7230e33c203cc00f005a029402880f9005e046407d807881fb011c1e581f11d9903e6077800318a9038e07780a50a2a038a077cd4b001d038e001800f1a721bac62a402d814a014433e802d001e000c6a58d38818f000c0078c3f0dd63482056c281137500b6005855308ae02940078003087610540838765039a02b4259910b0b2e16a481a849501c603bc2988f7918aa031c01684a71e7903be00780031a96325a071c457003a13cc065c42d007a14ba056c00f0006352c69840a5813e000c14a80a500163dec00781d321de44c4801800308760a0446d86030732004c88b8e1d18aa33d469885eb192d0296001800f1a962e52036c1d30d420e943018e7501f100f6278867f0775003e005800f0b22446c2ac806d015a000c01e80a5170a2cdc5c883af089a105414388c317261a4406586db0ce6150c5b38dad16f9032e0ba87c91bfa46ac18d8d6b02f2441a052c4e108a2002c2c8911b0ab201b400184150f56230c2fd80cb014a2e1c0ae83af1ff502962708451050e038c5c486910d5214fc74680a50721038e270800b1ebe1c1c407906903de06340d081eb169a1ecc0c383e0819713840658b390f1a2cca065c69909c205d41c680cb16fe0eb47fd40cb89c21f24006807b875e2de201ec00f007a0144005859100da000c03d867d123634b203dc05100da000c03d8699066a000c04f8281052a1a84474407b801619f467886730db500f622980e11dda180434e87070e1a1c3c6d98761102a384c314807b0ba60aa4128869709c20d9c3238148801f038c01e800b082a003c05680ef169e327c77680e108ae154c38385891b66442c06585cf193615ac1f78d3b07da11a2077c0e3007a002c00780ad0d3a2d6422b80cb14c220046a487db09263dcc89f8d3e81c700f40058415001e02b427080e30ad634ec22984691d8a1dac5a740e3801e138401e80ad0196173c24988008197328c34e8b5c807b002c20a8e71007a00fc273809f00060a540078453015a032c0718efb16a5038e00780ad075a0a1c22986010ed6191c7618b59123e2d52065c287007e139c04f8515046e072407180cb04ee258a01ec00b1ce2003c056843b15ae00f427080cb01c743a45a940cb88a60eb47b587c916a100f6007800b08762b5c20a80ad2122114c5ac86db19960144300803c801f000c00580e3194202b45ad843b001e30743248cad00a219f4664845708da04d4350856f007d003e00180ad16b60144007867d1991003e07e856b0016000c065800f015a2d6c0718ca1082a011421d84570aa6041c18581f5214e12cc88580210b5a16a4116822f09ae03bc26d40fd8006032c00780ad16b6002c028843b1d9e1e6c404867d0ba206ec66440e38196003c00180ad16b609541408a808197000c0568b5b00163d0460e802f0812) (ReplayFast.packedGroup 6 0x37c08f80f70d32017409584e702da049c0cc911b032904ae01f911b03f5017600180f101be180408f80f71c2620143a087150876004c02e81df03b6011c12a84fa81ef180400981bd02ca0954023840b043615ac10a80f680bb05ac27386010d32384c40082d100ba049e205838c823f075c0dd81b702da139c20586f681e3000c06f8601002603c40d0819901fa45d412a8031031d03c6009911b0a8606540dd814900ba077c1d7844b0989037e20a8003010641b406f81c903ae002410e40df89ce0eb420a843b0ab211e421f8ec523d21a4407d4083a38603f2001c6731ce2000c0f2815d09ce10542c8906d02de07ac2d886da8007384c4008d7b000610542c8906d028e0eb47da812c80bb04942c8819880270174686805d024e004c047840d1d9a12547bd8161023e05741cd84e115a204da009c05d011e3dec80180f104ee004c0c38127024200fc09580fc80bb023c21d80f100ba020c06f82771c3a470c0d640df80ba023c56880b11ef6037c0be81f5040207c430091d881bf020c1d6808f15a202c4801812d089e138406f87c902b904b60a286db0272072206fc44f09c215040a58083075a079404a81ea810701740478f7b200606540c4817d028d01760478ad101623dec0b0900301be113c270805d024a06641d78edf0a82052c096405d811e2b440588f7b02c2058c041805d0335058e0478f7b02c202c4568901101bf04c409b849b01be04a20a3c12502ca039c0ef413988961c82096c1df03020592093c08f081a34ec2b58ecd092a023c568808f1ef605846ab8801100e35ec6bc813b23ea03ba08fc0b1011d044608880fc822706247bd4111a23606b207bc15d1ad641b46ab81e5028e1b6a078d0ef011d033622784e10d221aa429187dd1c1e36cc4888830815b189c85b401180223ed2041c1371b3a066a02dc1d300b60284048808f015a017c07b8015031206040408411093e461c61b8f391c7e0984105812d019a020a06fc4d314c1016e048805b03a6023c06f84a50159016e02d80f1011e074c00a8105a30e0202078c14d02e2023c08880f1015a125419a81d30076041407b8081031610442b08319033a047c270839a80b7024419a820d03a6041466b805a820b005404740f7811e415c06fc0150101032e08280a0818f0064854838681270fb438d801501b10206049805b03460d84040816702e20b0c8f1834e810302041b0849506ca14f42af405b80b60d3c040849506c2031c0658379023205c41e983648197032c10340c7841a031c06f8378818f0bcc1068233024d016e040849506c2031c3eb805b06d220c41b2405b840e461402d82c28127095c1b0408186ca0d84049834f02e202041b484e1015a0de408c80dd83c21cd47078682819315044a381930a05024e040836906c2024c161819301ed024e1d581131cda0afc056837906d2032405090f3034600c412a81ff04261d041b288051e05020606e834f06c204e405080ad06f204640498081072a0e9449e4139869e08bc1b080ad06f204640498181010205c449b4093845e024c103408181ba081c040822f01271e0c27981bf08ca06040498eab0775037606e82068103081c040878301020d840c082568103081c742834f02260d841618163017a020206ed185045d020604081e106c90206056837906d6015c1d7802f0e6a1cdc04086e70dfa07f409c804501b908de35784e7212d08d62908420845f08bc119c60b06c908be1b082c306ca08b63488dd71bf1031e40480c680b737e41b240038006016a0bfc00302fd08960018a48843b000c5dd421180062c92104c003073d081e001835a8407000c5d4420180062e920fdc003172d07d60018b9883e3000c5ce41ef80062fd20f4c00317c507960018bae83bf000c5d841dd80062ee20edc00316290766001829a83af000c5d641c980062eda0e3c003174107060018b1e837b000c58d41bb80062f3a0dbc003179906be0018b18835b000c5cd41a180062c5a0cdc003179506660018bc0832b000c5cf419180062e9a06cc00301b106160018bfe82ef000c601417380062f22051c003014505be0018bdc82cb000c5ed415d80062efa04ec0030139056e0018bee82a3000c5f6414980062c720a2c00317e504de0018bc6811b000c046413580062c8a098c00317d504a60018c00824b000c5f3412180062f0a08bc00317ed04560018b12810f000c04340ff80062f5a07ec003177903ee0018bd881f3000c5e840f580062c9a077c00317a903ae0018a5080cb000c03240618006018202cc00300b1038e0018a4e8033000c00c40e18006292a06bc003145d00262278008815b023c00a8f1101ae02b406fc2f30346023c3e3836b08960ebc197805f007610dc2e684e1083647741b440d7815a3c4404780150346032e80b827b1e3a35ec400808f002a031e7818364815b484c047c0030032000c056841b003602741cc86910a9a032c35083a513b230bc04780c7099e2752065c003003602742a686910732182c19a85d31002201c6bd8d79101a37e435586df0536198406580d7010e3c748fa8b7104fe028c803867510361de4030883d22d20f7206bc003003602743058691015a174c4038d791bf20a6c40686ab0cc2032c8c3871f06b603d406c40cb80060604056803b08360e7c032856b013e17142e080870c26)))) (q (q (ReplayFast.packedGroup 6 0x10e422d8d3b01263b3423c85b3099e211202ec02519e603846298129070e03c4697806b226e017469c40f181ce332c0718b9301c2222c62940e781ce34bc1c38129004a33cc0718b9308b63d8c26e8d231a720fb491140e78b220e1a012c0251a72038c5c980e118a604a41c3843b222e07ac7388d2301ce34bc1f6824881cf01142f440258252039c012838681cf18441c340e3870e04a45878b0d083200ec76b40e1870e446c06b806d1995037e204914081bb000c10840cd80b6037403d80df03a6076c22d843b207603845a2853b012617ec6b28b4b169a112c1cc80e321222d2406686a90d220f5436f85df0fb62102071c1db24462cfc88b8d8b0b4216341d283b713a50386035883321262a2408781ca81bf105402d40dd969a182c02d84091e8241e45948b4902e21384348838c8187116c7b1407b86f210ec0a48379154e01ec5bf861106f102962668f0280f70de40a4807b014a032c5a1828303622e02052c3790876052403d8b7d0c02476404a80c301ba40ea03dcb6d01ba02945be84e1089e17641bc81490ce62d842ce807b0b9902961bc814908b610ec065906d014a11e206ec41506f1035e21d8e1c818f0bdc03382a6818715641bc40a5818602945be40c3812a154c02d40a59686025429d8b810326113c02d843b0c0a1aa4052822716621f8470e87e3225a2db204ac0c716b602545ac81a90342116c270843b018611ec81d85fb0a762d7435c86a90d22204449a80170d4235041af9040812b06a40d0845b0876032c01f80951b0e025c2d08b2b002e2d3c05980b5031a09ec365409583520684065803f01ae063404a803f16a20c7c0b080c716b63b4413e872a812b06a421d80c716b606843398e1d169e2cac79684e70e561cb4377833d012a3c7206bc1a90342032c01f843b018e2d6c22d80b31066013c5aa83af0896035c3398e1d169e44f459540d7818e2d6c0738b50819710ec22d81bf1bb638e415780b6818f40640d440c3882a06a2005c6bb038a002a04ac21916a9024e22d903e810b257c4ef91311349020e0e6802b0876041a015d019005501c62248ffa805700ac0e6805101c60bac176829901c2089431286c1039a1aa43028085138100ae17586250d82073417185590056089407080d701c60e641d3807080570734012c45b0b790036006845908b600940018176802702c40e0400d80560034009808d0a820272009c02b001a0094212846708c2020c11c8015075e17ec040840f041e013469d856b0b6638fc0488057012613842a0801281270e04195819d005e04646ac404d8b060134782400d804a00340048093014501fe21081d8801b00ac21f800d00fe0da40d28543027a0282006c09509c211842338425087e36240d2800d014207dc00a836b05e620fc0d1400d88420acc00682c2812b118421f8095034a150c246822a812b13848b487cf10021094770854302c2028434c840f0a220f1c2ea409388ce0062041c2170a821d2a015c02508ca115c00c40258056009203fc08d08c2085c23b83ed084a10fc6c481a5065618ec125402580fe14fc0468461042e009416f8351034a1114442407f8a7e009422d807980120612015c46508ae118c00480a2804b119c22c808c803b0c7c11b401387ca053c08e8380802313ac057851d054e054c121802a80170e2405b40098bb2000c0058009010e0044099801304ee0c741ed8025155a0a542d9899a8027002c00180110142384c400801302da07640258eb3040e395404640138006028400580110306384c40085d9052a0a0c43283451f6a0764759808c8023000c0058009010e02748d280ca8017000c00480870026016406c800b040e0eb403e8011014210cc0ec816b003a061c04e80930232367c3bb83d300c20fa4063401d800603640098009010e002c103807d0022028421981d902d609dc2ec82950506252a008c60100b2384c12481751006201c1f6839b0e6a35e403084e709c237a40ec808d0a76299484083cf0139002e0018009230e021a004c6010026000c2dd80588007000c30085bb0006105400980090ad615d469d814880131774001c00900da000a004c00b000610ec00983350022007488a82770c92058403c8009032a077c0ad811909ce0372004c601075a00240fd82030d2237e42a68399012a14b43eb844f089606343f18201038e1b7c2a984b3051d002608c849b11161ddc1e9800907d2045c09482bd2216429c67d859e80f305240ed811501ea0eb401b807f017a126c6fc80950ae205a43e9844b0e2a046a00ec0110c02000c0eb822d01f50046001843b15ae0a0c07d81f904c5002e00186011ce2105469d856b05061744405876304c603ea004c13b0f9e1f4c6a380110e2a3e5c0ed807903f5000e0018009008e35ac0058e7101f9002e00980030012011c6b587730341002600481990106002400581f5000605f40cc83ad087619240ae82311c2600744008fb5026d002e004819900260684001843b0bb2126c06180fd15ae05740ba824907360fb426f84e1024204dc22a85530966002a061c0090332017624d8446801310ec0018d6b008a040488d8009022206541008575075a113c06140099ad6011421d810100ba06ec098800902b501766b580450876040424d805d093635ac0228447056a03ea02ec44701dd000e300800301e2) (ReplayFast.packedGroup 6 0x5ec24a816b014203641a0808704aa311c7aa820707f2027a024c02d013a05e4016809d0092081c026804b01b101360248207087a0154026808680ab006c017869104aa3d54207809e809300b404e8005011a0ef402487991af220c424a8cab00f901261de802d013a0014046869100aa021c024807d10621f5c4048f008093023c011801b0af600cc016809d00ca08240998049014e3a8c1118495034e06ac77782d900c1015600d808f004600cc2ba8caf1f221d5c05480d9092a0fa403080c50266211c00b80f2805b1a4400d805500ba010c1ba8189040e0eb40198063010e15d40ff8f550182175403a8801100a00b4372406380aa469402ec06300ba021a031c01b01b204640b880550a9a09dc03181d909a2060403e893712a6133c4a8406380360464017854d0932081429b820680bb006c06c8119005e01542a6869100ba13440ec8e2b04090176103807d017d015635081d3074a39d2011c009014600840318023032205fc88d818902e607a403381d48047008c0a88161093601740b9811900ce12640ee818100aa07a202ec0a3000a061c2c8818503d207bc1f6878e8047028c02381b91ce2064407f802302e600143d9818500ba07a2011c0a3082a3b3424a81b91ce20db407f81910232019c10281dd0302008c0f440678a9a05da031c0a30876018c88a80ff01ae019a031c1e9014610ec2d08d871dc203fc031819080cf0644770817702a21a4424d80be80c705040a8405d89fa05da003c0071f69016630591b480a314f441840398c2e1862013c45b077500860488021004e00e403d840920f245d47668b670ad60f8c5b540398042009c01c8095012210ec0288e1d165a05c424d803700b22da45b5836f02d1016604a8171012210548488b6b16ce1a446ce87530801014604a8b5f0d320e54028402780b2024402285e9087616840b091170072025402e8063004e009475e8b88804f00e4048843b222e025402c80450bd201742d0816100c60e9435083950d32182c2a680a51e0602144ec80cd100e11d489280271af21c4c6f2849b00f5018e36d8b6f22d21f3c0e8405da196024202cc039012a024421d8021035e445c0de86030d420e9479580f50c1615348ec89d90aa604d201cc091087600840028591007206bc09a81c10b42445c2248179037a10840ed4039812210ec436402780b604545978b3301963af459b402180420254048843b004e016470e80391dc208a40c080cd021a139c0528b3b171200d41d7919d0eea41e42248024807301ec01c857500ba0fa41dc405d80f6024421d80591c3a009c0108095012618442ba91c31672198c0558b9480b3009c01080910876016402e807b0aea46ec1f480930bf618445ba8fbd0de2201c5978d79224a432c14581d080bb083466b4059841a016466b807a80b3024421d8021004e02540a0857508b6432c20a809308f217ec29d81cf0bea03342709125166d014613c86a1074a268a013c021012a024421d8027037a014403d85750282045489280cd01ea139c305854d0be90146048917301b9009e04880dd0876387408a8c7722e601ea010c091223600840138115037a150c63b807a804f00140d291ab2236009c5978b410db605ac0f5860b0d221b742ba812700f5009e0d2845b22361ecc2a18187002e01ec77180b50aea063413d8027169a06cc59d40278c163222010c091223608340cf807b0042050408a402188760cd410682790136350400b819f00f6116c24080b304f6079c39880508037023c02c40058386001400c801b0012028c032820920e5006e0028f03100a1e5c3a0860b0012028c00d8059040e00cc62380871e460184777849500fa0d0475980a101b601fa002c027217e155c01081b500ba01bc0024027804206d423280270a0a39bc85f40278042184c0108555004e06d456684f1224e1ba40338e3d002e00547d182f2804f3d5c0488063004e09542aa8acd086a06d489386e900ce119471e8017002a13b40d14063804206d42aa8533159a13c489384a100ce11941a681f70a0a42fc00a86a100a60d94151825a804f00840da85550a6612d4259802702c2018c02e82f100d6131c264833a80d705840da855503e5018e0da85550dd2019c7ab84651552018c09f83151101009e0da85550a6612d456684f10dd23d5c033846503a614543008027155235fc031402792c2261c4a4899300d626441ae8973012e0e3c01387e912f220ac1a5849d0d3e199c4c740978d9a1b4c4c7897d0c820d5a035c6c706ee41ac1c7406785d60172031c0b905f9017671e806903c6008602e85550041017603180668043019c061805d0d6606d437480671c7a1284010405d836a1ba40338e3d159a449c27884ef01a2008602e802080cf38f40338429002e01ac0c3809680d7038400a806709e60b0c71e806b046a0282070c067085203462ab861108f9019e0da80670aae206402840679c7a007c232801506ca182c34890bf04f609bc2e982c310020d646bd80a11e3a07dc0d14063a2de020c1f583af114e094c2a189c500c501760338017003e45bc0da85550dd21194099813f00ba091c1f588a704a60ebc2a180638142107c29080d080bb155435b86b5224e131c18040218042005c74789f71d5e018a012c02519e6038462980e3172604a41c380e71996017469182550816)) (q (ReplayFast.packedGroup 6 0x33c00e801f004e0c7c34c803118ea1082013ccad09ce112c7f4401f887600740348007001e033c019800300ba4104010803d007e44940aa8027007235dc254801f18263294656849b07da0a0c20a89b8803f001c00f8cb5196e112427087c8803f0fb400f8cc90492306a00fc44909c21e3c3e48c1c803b01a4003800f019e00cc001805d208205846588cbf2386180464d8673006e329c01e8e1314ce32f2001c02b087602648208415011a01bc1db853b0bf6000c03187df00c2007c13d81610042003c0348007003a19cc0c090cb007e00ec27386910a1e00b43e78cb1197a395465f403b9946322465c402d8a1e244c3e783ed00590076034801d007e057c26f809c803b01a4003800f019e007401b844b1e561c9a015c43b0132410420a806f076e000c03182930712014c3ef8097006601040108069005601cc07484d503120ce2015c415011a008482080970006018c029843b01320edc1498389219617ec3ef8007007619cc0488181011600ac00483990096211408c82551112126c670403b8092026c2dc833880074104019806900aa432c0014021887600cc02f80950076024c03f8d651c8a008204ecf2b1c09026e188821f0115025e17382e505250256019805f00c901ce0398142811701cc135402181160082049c419004100ee01d802080bf017c010401b8046006a015c0070055004612a8010806305b411b400b80161ae2007c031001d022e02f808a8123035c011408f896e0202041c023069d01ee011830e80f3008c183404d8046053201ec005009a00fa005c03d001501a621d8415010500c61ff8068804701e40118031138a00541b5407980f200c60dc803080f301dc002861304720054201807b095601e42c481b900e204bc1b4806b088a14fc13d82fa804706e40118031802a0202011c9c5000a0ebc00a836908920054002836909c212c4011401180620ab2001c0110005002e0058002801f003c0014027804e000a046c093000502260848002810f14740014085a2de000a041d141000501fe544800280fb436c001407ba126000a00ac015000501e6310800280ef3be40014075859a000a038c1a5000501be81d800280d740140014069a1be000a033c8330005019605a800280c701a40014061815e000a02fc05f0005017605b800280ab02cc00140518902000a026c1bf000500ce22d8002806300c43ae875f0e7e0a92003c00322ea15fc738840b000e074c01980210872116c6c08ee11d9a024c8b9903b092a040c2fd85af0b6644c47a09091099e03b4024818101ca0094025884511ee0954638404b98aa16ec61540498c060026443890100ee2302003c0030872037c0018e7108b610e4205847b22ea45cc2b585fb207614ec76684951dc2058484880330042001c666862f1991001e00485d10d2220040128ca3000e240a019c40d006501060638002803b00746564037803a329a019c0030082017c21c837b2076133c044402d85a232da015c003054202b471385cb004d00a60b6801c80471b0c1b2401b9e3a2a043aa8cff069d00661748f9880270d440098d51058a36741c04013861e3674195400d913a056444940098e06144a001c019082a00247a080830876446c006815b0336000c0bb85db0042004c08b83ed159e03ec32486a1074a180c79589d2801b002400c80290106006c011800d0026008421d864900561a443058033159e03bc270802c806700cc8e680f8805b0eb4038402b8d22002400c80290106006c011800d00263d0409281310c160ebc22484e11ff500a600c80030d22002488d83a50d42182c01481731c2e0572014c0190d22002488d8e208037002408980188013006c00c8ad10011006e00c80090b4e008a006c0190aa6115c21d8e330b0e008a004c009005204c400d812508920ebc2708195001a006421d815b0a7e1a440158021005e015c016850b0a1e058406a85a11de206ea016c009005204c400d8125075e1124758402b8d22138400c845915f217ec7fd4029803600340158201028a006422c86110bb600a4010888b026d00ae270802b038e11241d685b7040500ae015849b00a2045a015c0190bb600dc01083ed0056137400c402b89361f142a8819a80370064006802b2006004e00c83fd087609b422c88750c22166478a82911b520f7c24884c30b01003603c8009003200340018190801b0064006800302a100360118019082e138421d90031ef600340b0850d0f9e39541d684e122ce07ba004c00900f200640048409040204a4016813702e23b348ba84950ad6048a004c0090032004c01182d7000607ba009c01300960082009c01b0026002400c81c7024210240b88119022e3b3424a83d28027002400c810b0025006e110801880270064011807305ae004a004c009003600ac270849f0946006422c849508920ebc8ba856b1ec6012c01080490406182c3d7404b8bb60062024c01908b210e402480eb033638ec47b83bb13c20872024c4e108920ebc2db40098012006a006c53b001a11e2004c4950032008c7bd81610162138422483af00123a640b9402b80560062016c10b0031006e7f080198032006c016809d0092076402580330062081c0438519014205b4305801c8097182c02481d9005a0274002808d0a7e1a4400d85d31002201440391690e8235e403088311b3a) (q (ReplayFast.packedGroup 4 0x1e001801503a60204000805b00f604640038009802a074c082400780f6065c12a81ff0ee60b1c03b81ed075e015c2b286fb0e021d4411f87611e3a09d405e82ad04f60c6c11e80750961000621e805b03a60e640008007222a065c3b982c7001201dc0f6400980b61dcc16381ff04aa01ec08c802f03a6008c1d780570aca1bec37f8e0f0e7e1d4411f87391e3a09d405d80bd04f60c6c11e80750426034c0ab818d0025001e02d807b005e10f40238181047a032405e8025010a07b41d78057230e103c0cb83cb04aa15ac72f40038876402401080690876001c01980410006005c021804500a201fc13d80971c8a01cc006800b074e432c20a808d0bf600ec00782550012233436486cf1196232420e852a801f326465082b5193d003601080030086011400b8051006601fc72280690082025c03983a7001e180c1cc90cb082a021c04681810bf600340b8804a801f105400440038042003c019800300ba06340328063087602648208069000e0074339809103020d4c1af90cb003239d4045829f0bf60094025811901921424641401d80da003e019800300ba06348208021001e01a400380cf003a007c33980910302432c01f84e7004e326465a8cb708921732013c3ed23763924608401f80d241040b08033000601740c68007001e) (ReplayFast.packedGroup 3 0x600540008081000a01c425882c3000e07dc01480a0800f020403882c3011e068c12a800706d601ac033827b031a006a003c083010201c4161800506d2023c1d78057089244f2000c0030002461c0cf843d008e3b846c0816104f2060401f84e7000e1d2c0428088800f053c00383af00f202f401a81ff233a1b4439586ed089238940278381031a01f2003c56b1e09000600180070012000402d8119009a095402c8a410eb900060048003000e182c00a81d30102000421e804700b6103c1e58ecd0ad6125400883d302e20132004c0030011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34056 : (runProg 6 (evenMask 217) (s34056,get4 s34056 0) p34056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 46] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h54 h70 h72 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u54 (R u24 (R u21 Z1099 21) 24) 54)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z840 1),Z5966,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1851,(R Z7166 u128 128),Z1851,Z1851⟩,(R u54 (R u24 Z2863 24) 54)⟩,⟨⟨(R Z167 u8 8),(R (R Z4735 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z6293,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2063 u72 72),Z7360,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4849 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),(R Z6599 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2339 46),Z7697,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3357⟩,⟨⟨(R u70 Z705 70),Z5371,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u91 Z1590 91),(R Z6847 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2582 116),Z3599⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z6000,Z921,Z921⟩,⟨(R u37 Z1882 37),Z7205,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z318,(R (R Z4761 u8 8) u72 72),Z318,Z318⟩,⟨(R u24 Z1210 24),Z6330,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2147 108),Z7409,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,⟨⟨(R Z590 u44 44),(R (R Z4887 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u21 Z1456 21),Z6740,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2402,Z7761,Z2402,Z2402⟩,Z3439⟩,⟨⟨Z739,(R Z5441 u22 22),Z739,Z739⟩,⟨(R Z1653 u88 88),Z7044,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2646,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3887,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),Z6134,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z7256 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z424 1),(R (R Z4788 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,Z6394,Z1324,Z1324⟩,⟨(R u108 Z2253 108),(R Z7460 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3263⟩,⟨⟨(R u108 Z611 108),Z4977,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1524 u22 22),Z6768,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u46 Z2439 46),Z3491⟩,⟨⟨Z766,Z5583,Z766,Z766⟩,⟨(R Z1734 u38 38),Z7072,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2697 116),Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1025 116),Z6203,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1997 101),Z7302,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3052⟩,⟨⟨Z482,(R (R Z4820 u8 8) u72 72),Z482,Z482⟩,⟨(R u27 Z1377 27),Z6538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z7530 u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3289⟩,⟨⟨Z671,Z5204,Z671,Z671⟩,⟨Z1548,Z6796,Z1548,Z1548⟩,(R u121 Z2516 121),Z3550⟩,⟨⟨(R Z803 u8 8),Z5749,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1813,Z7123,Z1813,Z1813⟩,(R Z2829 u53 53),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z5974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1855 108),Z7179,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u54 Z2873 54)⟩,⟨⟨(R Z189 u72 72),(R (R Z4742 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1164 21),Z6306,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2086,Z7368,Z2086,Z2086⟩,Z3155⟩,⟨⟨(R u91 Z550 91),(R (R Z4856 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z6622,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2348 46),Z7710,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3385⟩,⟨⟨(R u70 Z714 70),Z5400,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u91 Z1597 91),(R Z6855 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2594,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,Z6022,Z930,Z930⟩,⟨(R u101 Z1891 101),Z7213,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4769 u8 8) u22 22) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R Z6346 u128 128),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R Z2168 u110 110),Z7436,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3219⟩,⟨⟨Z596,(R (R Z4894 u8 8) u72 72),Z596,Z596⟩,⟨Z1476,Z6748,Z1476,Z1476⟩,⟨Z2412,Z7774,Z2412,Z2412⟩,Z3446⟩,⟨⟨Z752,Z5510,Z752,Z752⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z7052 u128 128),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R u116 Z2678 116),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3976 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z6150,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R Z7264 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4796 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,Z6500,Z1344,Z1344⟩,⟨(R u108 Z2259 108),Z7481,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3268⟩,⟨⟨Z622,Z5084,Z622,Z622⟩,⟨Z1531,Z6774,Z1531,Z1531⟩,(R u46 Z2449 46),Z3508⟩,⟨⟨Z772,Z5607,Z772,Z772⟩,⟨Z1760,Z7080,Z1760,Z1760⟩,(R u101 Z2740 101),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4448,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1035 116),(R Z6230 u128 128),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2011,Z7311,Z2011,Z2011⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z497,(R (R Z4824 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1381 91),Z6562,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R Z7538 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3321⟩,⟨⟨Z677,Z5329,Z677,Z677⟩,⟨Z1552,Z6804,Z1552,Z1552⟩,Z2537,Z3568⟩,⟨⟨Z815,Z5764,Z815,Z815⟩,⟨Z1818,Z7129,Z1818,Z1818⟩,Z2839,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3822,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z5990,Z898,Z898⟩,⟨(R u108 Z1859 108),Z7188,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u116 Z2891 116)⟩,⟨⟨(R Z193 u72 72),(R (R Z4751 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z6312,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z7376 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u54 (R u46 Z3172 46) 54)⟩,⟨⟨Z560,(R (R Z4864 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1422 91),(R Z6710 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7732 u128 128),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3412⟩,⟨⟨Z726,Z5413,Z726,Z726⟩,⟨(R u24 Z1614 24),Z6876,(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R Z2618 u52 52),Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z6112,Z934,Z934⟩,⟨(R u101 Z1896 101),Z7240,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4774 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6366,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z7444,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3237⟩,⟨⟨Z603,(R (R Z4901 u8 8) u72 72),Z603,Z603⟩,⟨(R Z1498 u85 85),Z6754,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2430,(R Z7796 u128 128),Z2430,Z2430⟩,Z3467⟩,⟨⟨Z757,Z5529,Z757,Z757⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7058,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u116 Z2685 116),Z3668⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4000 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z995 24),(R Z6168 u128 128),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1973 37),Z7285,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z463,(R (R (R Z4801 u8 8) u22 22) u72 72),Z463,Z463⟩,⟨Z1351,Z6504,Z1351,Z1351⟩,⟨(R u108 Z2264 108),Z7513,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3273⟩,⟨⟨(R Z644 u5 5),(R Z5093 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1539,Z6782,Z1539,Z1539⟩,(R Z2460 u44 44),Z3519⟩,⟨⟨Z776,Z5710,Z776,Z776⟩,⟨Z1765,Z7086,Z1765,Z1765⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z3743⟩⟩,⟨⟨⟨Z139,Z4536,Z139,Z139⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6254,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7319 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,(R (R Z4834 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1387 91),(R Z6568 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z7559,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3327⟩,⟨⟨(R u46 Z684 46),Z5341,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u27 Z1564 27),Z6831,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u54 Z2558 54),Z3574⟩,⟨⟨(R Z824 u72 72),Z5849,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1831,Z7137,Z1831,Z1831⟩,Z2854,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z909 u22 22),Z5994,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u116 Z1863 116),Z7194,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),(R (R Z4756 u8 8) u72 72),(R (R u70 (R Z296 u69 69) 70) u72 72),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨(R Z1199 u88 88),Z6318,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u46 Z2134 46),Z7401,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z576,(R (R Z4872 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1428 91),Z6734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2391,(R Z7740 u128 128),Z2391,Z2391⟩,Z3418⟩,⟨⟨Z732,(R Z5422 u22 22),Z732,Z732⟩,⟨(R u24 Z1626 24),Z7038,(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u116 Z2626 116),Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z6129,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1932 101),Z7248,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z352 u69 69),(R (R Z4782 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6371,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R Z7452 u128 128),Z2222,Z2222⟩,(R Z3258 u128 128)⟩,⟨⟨(R u108 Z607 108),Z4911,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,Z6762,Z1504,Z1504⟩,⟨Z2434,(R Z7848 u128 128),Z2434,Z2434⟩,Z3472⟩,⟨⟨Z761,Z5542,Z761,Z761⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7066,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2691 116),Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4028 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),Z6194,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1987 101),Z7296,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z472,(R (R Z4814 u8 8) u72 72),Z472,Z472⟩,⟨Z1356,(R Z6531 u128 128),Z1356,Z1356⟩,⟨(R u108 Z2271 108),Z7522,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3279⟩,⟨⟨(R Z666 u69 69),Z5138,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1543,Z6788,Z1543,Z1543⟩,(R u108 Z2479 108),Z3525⟩,⟨⟨(R Z798 u8 8),Z5736,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1787,(R Z7094 u128 128),Z1787,Z1787⟩,Z2806,Z3749⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4568,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),Z6263,(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,⟨(R Z2059 u72 72),(R Z7352 u128 128),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3136 121)⟩,⟨⟨Z510,(R (R Z4844 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1391 91),Z6584,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2325 u110 110),Z7689,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3351⟩,⟨⟨(R u70 Z699 70),Z5359,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1580 91),Z6839,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2570 116),Z3591⟩,⟨⟨(R Z828 u72 72),Z5872,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u116 Z1847 116),Z7147,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2858,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5969,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7172 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2867⟩,⟨⟨Z175,(R (R (R Z4736 u8 8) u22 22) u72 72),Z175,Z175⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6294,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u57 Z2067 57),(R Z7361 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4852 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),(R Z6600 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2341 46),Z7700,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3359⟩,⟨⟨(R u70 Z708 70),Z5372,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1591 91),Z6848,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2583 116),Z3602⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z6009,Z922,Z922⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z7206,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2940 121)⟩,⟨⟨Z320,(R (R Z4764 u8 8) u72 72),Z320,Z320⟩,⟨(R u24 Z1219 24),Z6332,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2157 108),(R Z7410 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z592,(R (R Z4889 u8 8) u72 72),Z592,Z592⟩,⟨(R u21 Z1461 21),Z6743,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2403,(R Z7762 u128 128),Z2403,Z2403⟩,Z3441⟩,⟨⟨Z747,(R Z5462 u22 22),Z747,Z747⟩,⟨(R (R Z1654 u88 88) u128 128),Z7045,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u116 Z2674 116),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3888,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z973 91),Z6136,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),Z7257,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4789 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z6398 u128 128),Z1329,Z1329⟩,⟨(R u108 Z2255 108),Z7463,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3265⟩,⟨⟨Z612,Z5010,Z612,Z612⟩,⟨(R Z1526 u22 22),Z6769,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2443,Z3493⟩,⟨⟨Z768,Z5584,Z768,Z768⟩,⟨(R Z1735 u38 38),Z7073,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2698 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z6204,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z7305,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z484,(R (R Z4821 u8 8) u72 72),Z484,Z484⟩,⟨(R u91 Z1378 91),Z6540,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7531,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3290⟩,⟨⟨Z672,(R Z5208 u22 22),Z672,Z672⟩,⟨Z1549,Z6797,Z1549,Z1549⟩,(R u121 Z2519 121),Z3551⟩,⟨⟨Z804,Z5750,Z804,Z804⟩,⟨Z1814,Z7126,Z1814,Z1814⟩,(R Z2830 u53 53),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z5976,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u116 Z1856 116),Z7180,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u54 (R u24 Z2874 24) 54)⟩,⟨⟨(R Z190 u72 72),(R (R Z4744 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1168,Z6309,Z1168,Z1168⟩,⟨(R u121 Z2093 121),(R Z7369 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158⟩,⟨⟨(R u91 Z554 91),(R (R Z4857 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R Z6626 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7711 u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3386⟩,⟨⟨(R Z720 u110 110),Z5401,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1598 91),Z6858,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2606,Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z6024,Z931,Z931⟩,⟨(R u101 Z1892 101),(R Z7214 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4770 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z6348 u128 128),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2170,Z7439,Z2170,Z2170⟩,Z3227⟩,⟨⟨(R u108 Z598 108),(R (R Z4896 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1483,Z6749,Z1483,Z1483⟩,⟨Z2415,(R Z7775 u128 128),Z2415,Z2415⟩,Z3447⟩,⟨⟨Z753,Z5518,Z753,Z753⟩,⟨Z1659,Z7053,Z1659,Z1659⟩,(R u116 Z2679 116),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3980 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z6162,Z985,Z985⟩,⟨(R u37 Z1970 37),Z7267,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4797 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z6501,Z1345,Z1345⟩,⟨(R u108 Z2260 108),(R Z7482 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3269⟩,⟨⟨(R Z640 u5 5),(R Z5088 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1536,Z6777,Z1536,Z1536⟩,(R u46 Z2450 46),Z3512⟩,⟨⟨Z773,Z5648,Z773,Z773⟩,⟨Z1761,(R Z7081 u128 128),Z1761,Z1761⟩,(R (R Z2748 u85 85) u118 118),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4516,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),Z6234,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2032 u38 38),Z7312,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3105⟩,⟨⟨Z499,(R (R Z4825 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1383 91),Z6563,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z7541,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3323⟩,⟨⟨(R u46 Z678 46),Z5337,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1553,(R Z6805 u128 128),Z1553,Z1553⟩,Z2541,Z3569⟩,⟨⟨Z816,Z5769,Z816,Z816⟩,⟨Z1819,Z7132,Z1819,Z1819⟩,Z2841,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z904 u22 22),Z5991,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u116 Z1860 116),Z7191,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,⟨⟨(R u70 Z293 70),(R (R Z4752 u8 8) u72 72),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6313,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2112,Z7390,Z2112,Z2112⟩,(R u54 Z3173 54)⟩,⟨⟨Z565,(R (R Z4866 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1423 91),Z6731,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7733,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3413⟩,⟨⟨Z728,Z5414,Z728,Z728⟩,⟨(R u24 Z1615 24),(R Z6877 u128 128),(R u24 Z1615 24),(R u24 Z1615 24)⟩,(R Z2619 u52 52),Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z6114,Z935,Z935⟩,⟨(R u101 Z1898 101),Z7243,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4777 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6368,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2201 108),Z7445,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3251⟩,⟨⟨(R u108 Z604 108),(R (R Z4902 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1499 u85 85),Z6755,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2431,Z7810,Z2431,Z2431⟩,Z3469⟩,⟨⟨Z758,Z5530,Z758,Z758⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7059,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u116 Z2686 116),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4004 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1000 24),Z6174,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1974 37),(R Z7286 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z465,(R (R (R Z4803 u8 8) u22 22) u72 72),Z465,Z465⟩,⟨Z1353,Z6526,Z1353,Z1353⟩,⟨(R u108 Z2265 108),Z7514,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3274⟩,⟨⟨Z645,(R Z5095 u22 22),Z645,Z645⟩,⟨Z1540,Z6783,Z1540,Z1540⟩,(R u108 Z2466 108),Z3521⟩,⟨⟨Z777,Z5715,Z777,Z777⟩,⟨Z1772,Z7087,Z1772,Z1772⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z3745⟩⟩,⟨⟨⟨Z141,Z4544,Z141,Z141⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6256,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7343,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨Z507,(R (R Z4836 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1388 91),Z6570,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R Z7560 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3337⟩,⟨⟨(R u46 Z687 46),Z5348,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1565 27),Z6834,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u54 Z2559 54),Z3575⟩,⟨⟨(R Z825 u72 72),Z5869,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7140,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2855,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5995,Z910,Z910⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7197,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R Z4757 u8 8) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R Z1200 u85 85),Z6319,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 Z2135 46),Z7402,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,⟨⟨Z577,(R (R Z4874 u8 8) u72 72),Z577,Z577⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,⟨Z2392,Z7743,Z2392,Z2392⟩,Z3420⟩,⟨⟨Z733,(R Z5427 u22 22),Z733,Z733⟩,⟨Z1629,Z7039,Z1629,Z1629⟩,(R u116 Z2627 116),Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z964 91),Z6130,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z7249,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z406,(R (R Z4785 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6372,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2250 108),Z7453,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z608,Z4946,Z608,Z608⟩,⟨Z1506,(R Z6763 u128 128),Z1506,Z1506⟩,Z2435,Z3475⟩,⟨⟨Z763,Z5544,Z763,Z763⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7067 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2692 116),Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4035 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1013 u52 52),Z6200,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1988 101),Z7297,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z475,(R (R Z4815 u8 8) u72 72),Z475,Z475⟩,⟨Z1357,(R Z6532 u128 128),Z1357,Z1357⟩,⟨(R u108 Z2274 108),Z7523,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3280⟩,⟨⟨(R Z668 u69 69),Z5146,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1544,Z6791,Z1544,Z1544⟩,(R (R Z2485 u110 110) u128 128),Z3545⟩,⟨⟨(R Z799 u8 8),Z5746,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1788,Z7118,Z1788,Z1788⟩,Z2823,Z3750⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4667,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z6264,Z1148,Z1148⟩,⟨(R Z2060 u72 72),Z7353,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3137 121)⟩,⟨⟨Z511,(R (R Z4845 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1392 91),Z6594,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2330 46),Z7692,(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3352⟩,⟨⟨Z700,Z5361,Z700,Z700⟩,⟨(R u91 Z1584 91),Z6840,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2571 116),Z3593⟩,⟨⟨(R Z829 u72 72),Z5958,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1848,Z7150,Z1848,Z1848⟩,Z2859,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5970,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u108 Z1853 108),Z7174,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u24 Z2868 24)⟩,⟨⟨Z181,(R (R Z4737 u8 8) u72 72),Z181,Z181⟩,⟨(R u24 Z1154 24),Z6295,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u57 Z2070 57),Z7362,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4853 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z6610,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2342 46),(R Z7704 u128 128),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3382⟩,⟨⟨Z709,Z5378,Z709,Z709⟩,⟨(R u91 Z1592 91),Z6851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2587,Z3603⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z6010,Z926,Z926⟩,⟨(R u101 Z1889 101),Z7207,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4766 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z6341,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2158 108),Z7434,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,⟨⟨Z593,(R (R Z4892 u8 8) u72 72),Z593,Z593⟩,⟨(R u21 Z1467 21),Z6746,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2404,(R Z7768 u128 128),Z2404,Z2404⟩,Z3443⟩,⟨⟨Z749,(R Z5504 u22 22),Z749,Z749⟩,⟨(R (R Z1656 u88 88) u128 128),Z7048,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u116 Z2675 116),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3890,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z977 91),Z6138,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),Z7260,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4792 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z6494,Z1330,Z1330⟩,⟨(R u108 Z2256 108),Z7466,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3266⟩,⟨⟨Z618,Z5052,Z618,Z618⟩,⟨Z1527,Z6770,Z1527,Z1527⟩,Z2444,Z3495⟩,⟨⟨Z770,Z5594,Z770,Z770⟩,⟨(R Z1737 u38 38),Z7074,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2699 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),Z6213,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1999 101),(R Z7306 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z485,(R (R Z4822 u8 8) u72 72),Z485,Z485⟩,⟨(R u91 Z1379 91),Z6549,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7534,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3317⟩,⟨⟨Z674,Z5266,Z674,Z674⟩,⟨Z1550,Z6798,Z1550,Z1550⟩,(R u121 Z2523 121),Z3563⟩,⟨⟨Z806,Z5751,Z806,Z806⟩,⟨Z1815,(R Z7127 u128 128),Z1815,Z1815⟩,Z2831,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z5986,Z883,Z883⟩,⟨Z1857,Z7183,Z1857,Z1857⟩,(R u54 (R u24 Z2875 24) 54)⟩,⟨⟨Z191,(R (R Z4747 u8 8) u72 72),Z191,Z191⟩,⟨Z1193,Z6310,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z7372,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u91 Z555 91),(R (R Z4858 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R Z6686 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7725,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3388⟩,⟨⟨Z724,Z5402,Z724,Z724⟩,⟨Z1606,Z6861,Z1606,Z1606⟩,(R Z2615 u52 52),Z3616⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z932,(R Z6026 u128 128),Z932,Z932⟩,⟨(R u101 Z1894 101),Z7238,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z326 u5 5),(R (R Z4771 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z6358,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R Z2193 u44 44),Z7442,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3234⟩,⟨⟨(R u108 Z600 108),(R (R Z4898 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1494 u85 85),Z6750,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,Z7789,Z2418,Z2418⟩,Z3449⟩,⟨⟨Z754,Z5519,Z754,Z754⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7054,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2680 116),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z6164,Z989,Z989⟩,⟨(R u37 Z1971 37),Z7270,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2998⟩,⟨⟨Z455,(R (R Z4798 u8 8) u72 72),Z455,Z455⟩,⟨Z1347,Z6502,Z1347,Z1347⟩,⟨(R u108 Z2261 108),(R Z7488 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3270⟩,⟨⟨(R Z642 u5 5),(R Z5089 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1537,(R Z6778 u128 128),Z1537,Z1537⟩,(R u46 Z2451 46),Z3515⟩,⟨⟨Z774,Z5660,Z774,Z774⟩,⟨Z1762,Z7084,Z1762,Z1762⟩,(R u54 Z2764 54),Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4520,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1053 21),Z6236,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7315,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z500,(R (R Z4826 u8 8) u72 72),Z500,Z500⟩,⟨(R u91 Z1384 91),Z6564,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),Z7544,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3325⟩,⟨⟨(R u46 Z681 46),Z5338,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1554 27),Z6829,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u54 Z2547 54),Z3570⟩,⟨⟨Z819,Z5847,Z819,Z819⟩,⟨Z1822,Z7135,Z1822,Z1822⟩,Z2850,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z906 u22 22),Z5992,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7192,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R Z4754 u8 8) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6314,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2117,(R Z7391 u128 128),Z2117,Z2117⟩,(R u46 Z3174 46)⟩,⟨⟨Z566,(R (R Z4867 u8 8) u72 72),Z566,Z566⟩,⟨(R u91 Z1425 91),Z6732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z7736,Z2382,Z2382⟩,Z3415⟩,⟨⟨Z729,Z5415,Z729,Z729⟩,⟨(R u24 Z1620 24),(R Z6883 u128 128),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u116 Z2621 116),Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z6116,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z7246,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4778 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6369,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),Z7448,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3252⟩,⟨⟨Z605,(R (R Z4903 u8 8) u72 72),Z605,Z605⟩,⟨Z1500,Z6756,Z1500,Z1500⟩,⟨Z2432,(R Z7811 u128 128),Z2432,Z2432⟩,Z3470⟩,⟨⟨Z759,Z5537,Z759,Z759⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7060,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2688 116),Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4008 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1001 24),Z6178,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1985 101),(R Z7292 u128 128),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z466,(R (R (R Z4811 u8 8) u22 22) u72 72),Z466,Z466⟩,⟨Z1354,(R Z6529 u128 128),Z1354,Z1354⟩,⟨(R u108 Z2268 108),Z7517,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3275⟩,⟨⟨Z648,(R Z5098 u22 22),Z648,Z648⟩,⟨Z1541,Z6784,Z1541,Z1541⟩,(R u108 Z2468 108),Z3522⟩,⟨⟨Z784,Z5723,Z784,Z784⟩,⟨Z1773,Z7090,Z1773,Z1773⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z3746⟩⟩,⟨⟨⟨Z151,Z4548,Z151,Z151⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6261,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨Z2054,Z7344,Z2054,Z2054⟩,(R u57 Z3118 57)⟩,⟨⟨Z508,(R (R Z4838 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1389 91),Z6572,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R Z7566 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3339⟩,⟨⟨(R u46 Z690 46),Z5350,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1566 27),Z6837,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u54 Z2560 54),Z3577⟩,⟨⟨Z826,Z5870,Z826,Z826⟩,⟨Z1845,Z7143,Z1845,Z1845⟩,Z2856,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z5996,Z914,Z914⟩,⟨(R u37 Z1878 37),Z7200,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u70 (R Z298 u69 69) 70),(R (R Z4758 u8 8) u72 72),(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u24 Z1206 24),Z6320,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2137,Z7403,Z2137,Z2137⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z582,(R (R Z4885 u8 8) u72 72),Z582,Z582⟩,⟨(R u21 Z1449 21),Z6738,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2394,Z7746,Z2394,Z2394⟩,Z3432⟩,⟨⟨Z735,(R Z5428 u22 22),Z735,Z735⟩,⟨Z1635,Z7042,Z1635,Z1635⟩,(R u116 Z2630 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z6131,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7252,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z411 1),(R (R Z4786 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6381,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),Z7456,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u108 Z609 108),(R Z4955 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1507,Z6764,Z1507,Z1507⟩,(R u46 Z2437 46),Z3488⟩,⟨⟨Z764,Z5578,Z764,Z764⟩,⟨Z1712,Z7068,Z1712,Z1712⟩,(R u116 Z2694 116),Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4036 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z6201,Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z7298,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z480,(R (R Z4816 u8 8) u72 72),Z480,Z480⟩,⟨Z1358,Z6534,Z1358,Z1358⟩,⟨(R u108 Z2275 108),Z7526,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3282⟩,⟨⟨(R Z669 u69 69),Z5153,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1545,(R Z6792 u128 128),Z1545,Z1545⟩,(R u57 Z2490 57),Z3546⟩,⟨⟨(R Z801 u8 8),Z5747,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1789,Z7119,Z1789,Z1789⟩,Z2824,Z3752⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4671,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z6275,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2061 u72 72),Z7354,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4847 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z6596,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2332 46),Z7695,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3353⟩,⟨⟨(R u70 Z702 70),Z5369,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1585 91),Z6843,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2577,Z3596⟩,⟨⟨Z830,Z5962,Z830,Z830⟩,⟨(R u108 Z1849 108),(R Z7151 u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u54 Z2861 54),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z859 65),Z5972,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u116 Z1854 116),Z7178,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u24 Z2869 24)⟩,⟨⟨(R Z188 u72 72),(R (R Z4740 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1158 24),Z6296,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2076 57),Z7365,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4855 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z6612,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2345 46),Z7707,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3384⟩,⟨⟨(R u70 Z711 70),Z5399,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u91 Z1596 91),Z6854,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2592 u118 118),Z3604⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z6012,Z927,Z927⟩,⟨(R u101 Z1890 101),Z7210,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4768 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z6343,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u108 Z2159 108),Z7435,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3211⟩,⟨⟨(R u108 Z595 108),(R (R Z4893 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R Z6747 u128 128),Z1470,Z1470⟩,⟨Z2406,Z7771,Z2406,Z2406⟩,Z3445⟩,⟨⟨Z751,Z5509,Z751,Z751⟩,⟨(R (R Z1657 u88 88) u128 128),Z7051,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u116 Z2677 116),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z979 91),Z6140,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),Z7263,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,Z6498,Z1331,Z1331⟩,⟨(R u108 Z2258 108),(R Z7467 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3267⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨Z1528,Z6771,Z1528,Z1528⟩,Z2445,Z3496⟩,⟨⟨Z771,Z5605,Z771,Z771⟩,⟨Z1759,Z7077,Z1759,Z1759⟩,(R u101 Z2738 101),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1031 116),Z6215,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z2000 101),Z7310,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z489,(R (R Z4823 u8 8) u72 72),Z489,Z489⟩,⟨(R u91 Z1380 91),Z6550,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7537,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3319⟩,⟨⟨(R u46 Z675 46),Z5327,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1551,Z6801,Z1551,Z1551⟩,(R u121 Z2529 121),Z3564⟩,⟨⟨Z807,Z5752,Z807,Z807⟩,⟨Z1817,Z7128,Z1817,Z1817⟩,(R Z2832 u53 53),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z5989,Z892,Z892⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7187 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u24 Z2879 24)⟩,⟨⟨(R Z192 u72 72),(R (R Z4749 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,Z6311,Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z7375,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u91 Z557 91),(R (R Z4861 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z6688 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7726 u128 128),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3390⟩,⟨⟨Z725,Z5412,Z725,Z725⟩,⟨(R u24 Z1608 24),(R Z6862 u128 128),(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R Z2616 u52 52),Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z6110,Z933,Z933⟩,⟨(R u101 Z1895 101),Z7239,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z343,(R (R Z4773 u8 8) u72 72),Z343,Z343⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6362,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R Z7443 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3236⟩,⟨⟨Z602,(R (R Z4899 u8 8) u72 72),Z602,Z602⟩,⟨(R Z1495 u85 85),Z6753,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,(R Z7790 u128 128),Z2429,Z2429⟩,Z3463⟩,⟨⟨Z755,Z5521,Z755,Z755⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7057,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2684 116),Z3666⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u8 8) u72 72),Z88,Z88⟩,⟨Z992,(R Z6166 u128 128),Z992,Z992⟩,⟨(R u37 Z1972 37),(R Z7271 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2999⟩,⟨⟨Z462,(R (R (R Z4799 u8 8) u22 22) u72 72),Z462,Z462⟩,⟨Z1350,Z6503,Z1350,Z1350⟩,⟨(R u108 Z2262 108),Z7512,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3271⟩,⟨⟨(R Z643 u5 5),(R Z5092 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1538,Z6779,Z1538,Z1538⟩,Z2455,Z3517⟩,⟨⟨Z775,Z5662,Z775,Z775⟩,⟨Z1763,Z7085,Z1763,Z1763⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6238,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7318,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z501,(R (R Z4827 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1385 91),(R Z6566 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z7545 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3326⟩,⟨⟨Z683,Z5340,Z683,Z683⟩,⟨(R u27 Z1560 27),Z6830,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u54 Z2548 54),Z3572⟩,⟨⟨Z822,Z5848,Z822,Z822⟩,⟨Z1825,(R Z7136 u128 128),Z1825,Z1825⟩,Z2853,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u22 22),Z5993,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u108 Z1862 108),Z7193,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R Z4755 u8 8) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z6317,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u46 Z2122 46),(R Z7397 u128 128),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z570,(R (R Z4869 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1426 91),Z6733,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2383,Z7739,Z2383,Z2383⟩,Z3417⟩,⟨⟨Z731,Z5417,Z731,Z731⟩,⟨(R u24 Z1621 24),Z7037,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u116 Z2623 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z6126,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7247 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4781 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6370,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),Z7451,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3257⟩,⟨⟨(R u108 Z606 108),(R Z4906 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,Z6759,Z1501,Z1501⟩,⟨Z2433,(R Z7817 u128 128),Z2433,Z2433⟩,Z3471⟩,⟨⟨Z760,Z5540,Z760,Z760⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7063,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2690 116),Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4012 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z6190,Z1003,Z1003⟩,⟨(R u101 Z1986 101),Z7293,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z471,(R (R Z4813 u8 8) u72 72),Z471,Z471⟩,⟨Z1355,(R Z6530 u128 128),Z1355,Z1355⟩,⟨(R u108 Z2270 108),(R Z7521 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3277⟩,⟨⟨(R Z665 u69 69),(R Z5099 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1542,Z6785,Z1542,Z1542⟩,Z2470,Z3524⟩,⟨⟨Z787,Z5730,Z787,Z787⟩,⟨Z1786,Z7093,Z1786,Z1786⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54),Z3747⟩⟩,⟨⟨⟨Z161,Z4563,Z161,Z161⟩,⟨(R u70 Z1138 70),Z6262,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2058,Z7345,Z2058,Z2058⟩,(R u121 Z3132 121)⟩,⟨⟨Z509,(R (R Z4843 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1390 91),Z6582,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z7688,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩,⟨⟨Z698,Z5352,Z698,Z698⟩,⟨(R u27 Z1572 27),(R Z6838 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2565 u52 52),Z3579⟩,⟨⟨(R Z827 u72 72),Z5871,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u108 Z1846 108),(R Z7144 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2857,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5998,Z920,Z920⟩,⟨(R u37 Z1879 37),(R Z7201 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z300,(R (R Z4759 u8 8) u72 72),Z300,Z300⟩,⟨(R u24 Z1208 24),Z6329,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2145 108),Z7406,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z588 u44 44),(R (R Z4886 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u21 Z1455 21),Z6739,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2398,(R Z7747 u128 128),Z2398,Z2398⟩,Z3437⟩,⟨⟨Z738,(R Z5439 u22 22),Z738,Z738⟩,⟨Z1644,Z7043,Z1644,Z1644⟩,Z2639,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z6132,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1958,Z7255,Z1958,Z1958⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4787 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1307,Z6383,Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z7459,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u108 Z610 108),(R Z4962 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1513,Z6765,Z1513,Z1513⟩,(R u46 Z2438 46),Z3489⟩,⟨⟨Z765,Z5579,Z765,Z765⟩,⟨Z1726,Z7071,Z1726,Z1726⟩,(R u116 Z2696 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z6202,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1996 101),Z7299,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z481,(R (R Z4818 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1368 27),Z6536,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,Z7529,Z2276,Z2276⟩,Z3288⟩,⟨⟨(R Z670 u69 69),Z5188,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1546,Z6795,Z1546,Z1546⟩,(R u57 Z2503 57),Z3547⟩,⟨⟨(R Z802 u8 8),Z5748,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1812,Z7120,Z1812,Z1812⟩,(R Z2827 u53 53),Z3754⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4733 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z6288,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2062 u72 72),Z7357,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4848 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R Z6598 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2335 46),(R Z7696 u128 128),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3355⟩,⟨⟨Z703,Z5370,Z703,Z703⟩,⟨(R u91 Z1586 91),Z6846,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2581 116),Z3598⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5965,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u116 Z1850 116),Z7165,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u54 Z2862 54),Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34056 ok34056)
