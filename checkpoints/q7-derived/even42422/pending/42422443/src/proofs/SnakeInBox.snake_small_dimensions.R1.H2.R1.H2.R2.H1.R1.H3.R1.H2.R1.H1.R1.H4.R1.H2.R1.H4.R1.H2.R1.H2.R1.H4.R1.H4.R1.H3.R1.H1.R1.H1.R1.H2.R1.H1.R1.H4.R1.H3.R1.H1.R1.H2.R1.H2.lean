import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 105564659777600) (lf 15503515811) (lf 15503515811)) (node (lf 15906480325) (lf 9445399575458545303564) (lf 15906480325) (lf 15906480325)) (lf 16712114405)) (node (node (lf 9740205152083657170950) (lf 98967590363188) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538661720085) (lf 666607519627640840) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 9445426598155821203470) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634747966)) (node (node (lf 954862087049461892) (lf 1144030862913814612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001394393243) (lf 11006271524) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922192) (lf 107762072190996) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3244303)) (node (node (lf 12819095707) (lf 864793387331960860) (lf 12819095707) (lf 12819095707)) (node (lf 12953559225) (lf 8781316786604770230280) (lf 12953559225) (lf 12953559225)) (node (lf 130307497500845) (lf 130852890460196) (lf 130307497500845) (lf 130307497500845)) (lf 3260741))) (node (node (node (lf 1335429) (lf 810731505138958360) (lf 1335429) (lf 1335429)) (node (lf 101166412513444) (lf 136355549380728) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695887) (lf 8781388846397831544844) (lf 1695887) (lf 1695887)) (lf 2023655)) (node (node (lf 147336437276682) (lf 963865987097739310) (lf 147336437276682) (lf 147336437276682)) (node (lf 9002839869819446395028) (lf 12013600776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136353670561944) (lf 8191201123528620867598) (lf 136353670561944) (lf 136353670561944)) (lf 70927023841401)) (node (node (lf 10330428896601853558792) (lf 1144039659006836836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810909) (lf 13154803780) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497681061) (lf 7231862351899992031258) (lf 130307497681061) (lf 130307497681061)) (lf 3195163)) (node (node (lf 12886196376) (lf 125351037239324) (lf 12886196376) (lf 12886196376)) (node (lf 954875284611965060) (lf 846751500763217928) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 132507192058031) (lf 1071978764487606314) (lf 132507192058031) (lf 132507192058031)) (lf 3260753))) (node (node (node (lf 2483200005) (lf 105562444922908) (lf 2483200005) (lf 2483200005)) (node (lf 129754989961356) (lf 1135039059573309492) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839167571) (lf 8707745985290935238668) (lf 5839167571) (lf 5839167571)) (lf 16980599003)) (node (node (lf 1155209) (lf 1135006071473012788) (lf 1155209) (lf 1155209)) (node (lf 1368215) (lf 1112511163147206668) (lf 1368215) (lf 1368215)) (node (lf 6510256157) (lf 8781650056275731136526) (lf 6510256157) (lf 6510256157)) (lf 141304224686273)) (node (node (lf 1515673) (lf 963857187447488540) (lf 1515673) (lf 1515673)) (node (lf 1135011022429913260) (lf 16577822828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16040911015) (lf 8191291202118238208026) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 10773348921001831055364) (lf 810742502201393192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477224663142137864) (lf 8191291192222633558024) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 141303419347153) (lf 114362363281476) (lf 141303419347153) (lf 141303419347153)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 94569275416616) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 131956831207520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 5682263785514463297550) (lf 7852433429) (lf 7852433429)) (lf 141304224768189)) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9932529684) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 7674584206371291693076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3416479)) (node (node (lf 33537051025421) (lf 11543511068) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114341567) (lf 639585916695986184) (lf 17114341567) (lf 17114341567)) (node (lf 1941613) (lf 103365099356196) (lf 1941613) (lf 1941613)) (lf 3522871)) (node (node (lf 125905692565637) (lf 131952670408744) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 7231763265011608305676) (lf 876635) (lf 876635)) (node (lf 2023603) (lf 130855843250256) (lf 2023603) (lf 2023603)) (lf 3260781)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 1144019870012129344) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 8191048000041778364428) (lf 1695823) (lf 1695823)) (lf 16980549845)) (node (node (lf 13490266249) (lf 116559776407636) (lf 13490266249) (lf 13490266249)) (node (lf 93091568007182266614972436) (lf 98415417835528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150809) (lf 7674584203072756809742) (lf 14430150809) (lf 14430150809)) (lf 141304358887647)) (node (node (lf 5838675991) (lf 1117010364661170262) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 114354578415658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 114359142055956) (lf 7181492323) (lf 7181492323)) (lf 3358995)) (node (node (lf 12819095695) (lf 131953878056988) (lf 12819095695) (lf 12819095695)) (node (lf 1153027620231151800) (lf 8191047997842755108872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8855504637150434525356) (lf 936856480001851434) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457353))) (node (node (node (lf 1204363) (lf 963853892469833752) (lf 1204363) (lf 1204363)) (node (lf 101166412497032) (lf 1144050656337707128) (lf 101166412497032) (lf 101166412497032)) (node (lf 1712209) (lf 936825693676060684) (lf 1712209) (lf 1712209)) (lf 1693419988264583224)) (node (node (lf 1171471) (lf 1116988374428614702) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 1062947927477813256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1007707) (lf 8191237152325639897102) (lf 1007707) (lf 1007707)) (lf 70927023808577)) (node (node (lf 84122774184073) (lf 138554572365948) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187765) (lf 13960110160) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497435301) (lf 8781388854094412939290) (lf 130307497435301) (lf 130307497435301)) (lf 3359007)) (node (node (lf 6644129827) (lf 139646433230876) (lf 6644129827) (lf 6644129827)) (node (lf 15503909065) (lf 9127149576) (lf 15503909065) (lf 15503909065)) (node (lf 140203773452495) (lf 17180917802) (lf 140203773452495) (lf 140203773452495)) (lf 3342675))) (node (node (node (lf 10000343173) (lf 136348770959388) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 1116998268757999680) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 114358605185036) (lf 14698586323) (lf 14698586323)) (lf 17114816699)) (node (node (lf 1204243) (lf 954865384912748602) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 16577036300) (lf 4362543157) (lf 4362543157)) (node (lf 1567305452923551772) (lf 140747018862606) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 1157564759124410560)) (node (node (lf 85232590957988797898440714) (lf 900812289282998300) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592303) (lf 5239505895649074839560) (lf 4362592303) (lf 4362592303)) (node (lf 7315742819) (lf 9445669799132769419290) (lf 7315742819) (lf 7315742819)) (lf 3244337)) (node (node (lf 125905424130211) (lf 94569275064360) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712329) (lf 122054918258696) (lf 1712329) (lf 1712329)) (node (lf 140753663541456) (lf 122058944790596) (lf 140753663541456) (lf 140753663541456)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 837761898996252712) (lf 11208302727) (lf 11208302727)) (node (lf 20401618990) (lf 1135043453861691488) (lf 20401618990) (lf 20401618990)) (node (lf 14295802005) (lf 7231790287708884205582) (lf 14295802005) (lf 14295802005)) (lf 141304224653501)) (node (node (lf 46732801155093) (lf 109960491696200) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 1071938082557026324) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8781388850795878055956) (lf 140202699612375) (lf 140202699612375)) (lf 3178761)) (node (node (lf 1946329101) (lf 139649520484380) (lf 1946329101) (lf 1946329101)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (node (lf 200119438647402) (lf 107763145932836) (lf 200119438647402) (lf 200119438647402)) (lf 3277117)) (node (node (lf 8412490009117514285188) (lf 1144046258022760488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 8707502790911056789516) (lf 1925325) (lf 1925325)) (node (lf 1859795) (lf 130856782774366) (lf 1859795) (lf 1859795)) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 116559776055380) (lf 3825541157) (lf 3825541157)) (node (lf 7449862223) (lf 9445426597056309575692) (lf 7449862223) (lf 7449862223)) (lf 16443416757)) (node (node (lf 221195) (lf 16107536523) (lf 221195) (lf 221195)) (node (lf 134702591025301) (lf 882803942382665736) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711852233) (lf 846754799298101262) (lf 16711852233) (lf 16711852233)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 16107266144) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 417834) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772442787) (lf 122055723565076) (lf 15772442787) (lf 15772442787)) (lf 3277077)) (node (node (lf 122606218076303) (lf 1135012667535654940) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 738665108498317320) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 1071964470836232234) (lf 1957999) (lf 1957999)) (lf 3195211))) (node (node (node (lf 1089541) (lf 131951597019160) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 900815589428756526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184723389923400) (lf 1071933684510441484) (lf 184723389923400) (lf 184723389923400)) (lf 1153058410315284664)) (node (node (lf 9961593105864873598986) (lf 900818890849321012) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515671) (lf 806229005090111500) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 9445615749340171108366) (lf 14967070931) (lf 14967070931)) (lf 70926889394241)) (node (node (lf 10268876937) (lf 1144052853146370172) (lf 10268876937) (lf 10268876937)) (node (lf 106115557138605) (lf 1071971067906097203) (lf 106115557138605) (lf 106115557138605)) (node (lf 1062975421309026468) (lf 1153006175592464410) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178789)) (node (node (lf 15235080355) (lf 138554572242972) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258758) (lf 7231970428395444469768) (lf 126457663258758) (lf 126457663258758)) (node (lf 9372026984762366017710) (lf 8781532987974186729532) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 810734803673841694) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 1135039060378615872) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698569875) (lf 122055186694156) (lf 14698569875) (lf 14698569875)) (lf 8389615725)) (node (node (lf 82814444134824463330082835) (lf 1116994971498381370) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543145) (lf 9529876494) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 7231817312605183361044) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 837756402512576650) (lf 131952669949980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 8190984947447971807240) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 130852219371546) (lf 8255299691) (lf 8255299691)) (lf 3391797)) (node (node (lf 99517413531813) (lf 6641611585233067819048) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 129751499767816) (lf 114912455598217) (lf 114912455598217)) (node (lf 111830139851395718072385586) (lf 129755526299716) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3457381))) (node (node (node (lf 1171591) (lf 963862688562855976) (lf 1171591) (lf 1171591)) (node (lf 483379) (lf 1135043461646352504) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 8781316789903305113614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609606975676)) (node (node (lf 99516071190675) (lf 1144024265844047944) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 936833390257528858) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 936830091722571796) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3178765)) (node (node (lf 52228882915351) (lf 837768490630152220) (lf 52228882915351) (lf 52228882915351)) (node (lf 1581121) (lf 6051198663690790535176) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 8191291207615796346916) (lf 139104396091621) (lf 139104396091621)) (lf 3408193)) (node (node (lf 1368103) (lf 864790096044884020) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 6051198665889813790732) (lf 1695883) (lf 1695883)) (node (lf 8389599349) (lf 140753327095916) (lf 8389599349) (lf 8389599349)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309953) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 16107536480) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966989007) (lf 7674584201973245181964) (lf 14966989007) (lf 14966989007)) (lf 974951)) (node (node (lf 1269899) (lf 139649520590974) (lf 1269899) (lf 1269899)) (node (lf 134702322458773) (lf 936823497270362120) (lf 134702322458773) (lf 134702322458773)) (node (lf 117661972889752) (lf 9529802766) (lf 117661972889752) (lf 117661972889752)) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 139647305891936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 999902477677985843) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918533) (lf 130851816718356) (lf 64328745918533) (lf 64328745918533)) (lf 3473689)) (node (node (lf 1302681) (lf 116554675683356) (lf 1302681) (lf 1302681)) (node (lf 11953940565910645915652) (lf 90169080578056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538181550126) (lf 1071971067906097194) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 92363473354780) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 7379535397975390371892) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432137) (lf 8781496932788888633356) (lf 14027432137) (lf 14027432137)) (lf 8523833435)) (node (node (lf 7600842271574514024582) (lf 1026919680415924276) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466519) (lf 882782500765073420) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 8781587005880947834894) (lf 16846119067) (lf 16846119067)) (lf 141304359002305)) (node (node (lf 10268876937) (lf 131951596666904) (lf 10268876937) (lf 10268876937)) (node (lf 864795044787683500) (lf 1071978769118249054) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 13208400242012121219110) (lf 8781496940485470027802) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326245)) (node (node (lf 55528894275619) (lf 1144052852273938460) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 8191237149027105013768) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372022478413690945710) (lf 129754989428796) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342685))) (node (node (node (lf 13221798021) (lf 86870747512862) (lf 13221798021) (lf 13221798021)) (node (lf 130854635823270) (lf 9298185950421209350228) (lf 130854635823270) (lf 130854635823270)) (node (lf 5704933397) (lf 129751768203276) (lf 5704933397) (lf 5704933397)) (lf 8389566525)) (node (node (lf 10403111059) (lf 954868683447631936) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 693635709898276884) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 8781343814799604269076) (lf 69825498701855) (lf 69825498701855)) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 102266124582940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 9445363544462503018504) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 999889283538305060) (lf 15906726115) (lf 15906726115)) (lf 3408183)) (node (node (lf 125906229469349) (lf 900812290893873192) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 9445795890026731372552) (lf 876623) (lf 876623)) (node (lf 2007251) (lf 8707863116264642429008) (lf 2007251) (lf 2007251)) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 131952670761000) (lf 40134926082057) (lf 40134926082057)) (node (lf 1532083) (lf 806222407751811080) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 7231817309306648477710) (lf 1761491) (lf 1761491)) (lf 2089087)) (node (node (lf 810731505810817156) (lf 1035944471856726100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 1071941381091909658) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 1071938082556952596) (lf 6510338129) (lf 6510338129)) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 1026919677798285340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 7674512142180183867400) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091565) (lf 122056797306916) (lf 139104396091565) (lf 139104396091565)) (lf 3547567)) (node (node (lf 11342766243) (lf 864793394579767354) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173398220938) (lf 8191020978444014092300) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 7852564565) (lf 3473779))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 131954281644096) (lf 15503581351) (lf 15503581351)) (node (lf 13758931085) (lf 6936669403027247153164) (lf 13758931085) (lf 13758931085)) (lf 16712114389)) (node (node (lf 9740205152083657170948) (lf 102266125246522) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 93089501971846011145191444) (lf 693629112828510216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134423) (lf 738668407033200654) (lf 14430134423) (lf 14430134423)) (lf 115457138711704186634616894)) (node (node (lf 954862087250813060) (lf 117657073090646) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610971) (lf 12013830180) (lf 138001528610971) (lf 138001528610971)) (node (lf 1859683) (lf 8781532965983954173972) (lf 1859683) (lf 1859683)) (lf 3260687)) (node (node (lf 14966579355) (lf 900822184887795740) (lf 14966579355) (lf 14966579355)) (node (lf 141300197728441) (lf 9445399573259522048008) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127393965) (lf 140748495257636) (lf 139104127393965) (lf 139104127393965)) (lf 3293509))) (node (node (node (lf 1138823) (lf 837753102903230488) (lf 1138823) (lf 1138823)) (node (lf 92919873962120) (lf 138554572636284) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040845519) (lf 9445471633052583362572) (lf 16040845519) (lf 16040845519)) (lf 2023639)) (node (node (lf 1206980094170578948) (lf 95666840535086) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002857884217955877012) (lf 9127780360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 103363622961166) (lf 1794139) (lf 1794139)) (lf 70927023841377)) (node (node (lf 1261038683667218440) (lf 1117019160754192486) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11658630518499585720348) (lf 16577495108) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 125909316706469) (lf 7674584209669826576410) (lf 125909316706469) (lf 125909316706469)) (lf 3277083)) (node (node (lf 1335331) (lf 16106913820) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 882780298319052808) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140203907735727) (lf 1153043558988234794) (lf 140203907735727) (lf 140203907735727)) (lf 3293521))) (node (node (node (lf 4630683653) (lf 6442680331) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 9298059835337991585850) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107603027) (lf 8781532961585907662860) (lf 6107603027) (lf 6107603027)) (lf 16980598971)) (node (node (lf 1712269) (lf 1144013270727770164) (lf 1712269) (lf 1712269)) (node (lf 2023591) (lf 9395658764) (lf 2023591) (lf 2023591)) (node (lf 8389402653) (lf 9445732842930482954254) (lf 8389402653) (lf 8389402653)) (lf 141303956250817)) (node (node (lf 32437673631771) (lf 86867861291036) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135012671898681516) (lf 15972810803) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1108016365720846502) (lf 114359544709146) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326251)) (node (node (lf 10773348927599102173188) (lf 837764099965665320) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027399365) (lf 114358336749576) (lf 14027399365) (lf 14027399365)) (node (lf 140753663541484) (lf 8707800059272789360708) (lf 140753663541484) (lf 140753663541484)) (lf 3342687))) (node (node (node (lf 2617368583) (lf 94569274826792) (lf 2617368583) (lf 2617368583)) (node (lf 4362461225) (lf 136355548954720) (lf 4362461225) (lf 4362461225)) (node (lf 14295916741) (lf 6051198666989325418510) (lf 14295916741) (lf 14295916741)) (lf 139105067180221)) (node (node (lf 29138736029715) (lf 1135012668542779456) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711622837) (lf 12013699092) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 8191093040436098662420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 1946378253) (lf 16107536412) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 6936615357632695353352) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478821) (lf 8781496945983028166692) (lf 68726792478821) (lf 68726792478821)) (lf 3359035)) (node (node (lf 125906229436549) (lf 1134999473396383784) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519692063621130) (lf 7674485122781442850828) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056419) (lf 140751448047696) (lf 2056419) (lf 2056419)) (lf 3309933)))) (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 131954818515016) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 84671790792716) (lf 6376005711) (lf 6376005711)) (lf 16980549813)) (node (node (lf 7379454317793297612932) (lf 11543863392) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103916265447589) (lf 135798813179912) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868617) (lf 8191093037137563779086) (lf 16711868617) (lf 16711868617)) (lf 141304358887615)) (node (node (lf 5838725143) (lf 1135024763170685014) (lf 5838725143) (lf 5838725143)) (node (lf 1126003273486450842) (lf 114361222430762) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 8707800032884510294036) (lf 15504023779) (lf 15504023779)) (lf 3391763)) (node (node (lf 14966579343) (lf 1135009369000722460) (lf 14966579343) (lf 14966579343)) (node (lf 565315) (lf 84671522357256) (lf 565315) (lf 565315)) (node (lf 9298240007368015970476) (lf 999906875724562474) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490121))) (node (node (node (lf 1335435) (lf 83572212629528) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1144052855360962684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750412361) (lf 999876089398771724) (lf 53331750412361) (lf 53331750412361)) (lf 17249018101)) (node (node (lf 9961448981879698046982) (lf 1135002772938129454) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515699) (lf 1062924286836965384) (lf 1515699) (lf 1515699)) (node (lf 745499) (lf 107761669537806) (lf 745499) (lf 745499)) (lf 70927023611969)) (node (node (lf 10268893333) (lf 139654083993726) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187757) (lf 13959618640) (lf 106115557187757) (lf 106115557187757)) (node (lf 134705543946405) (lf 936833390257455130) (lf 134705543946405) (lf 134705543946405)) (lf 3440927)) (node (node (lf 87650737709102135901454371) (lf 131956696973340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503794311) (lf 1062924286098227208) (lf 15503794311) (lf 15503794311)) (node (lf 140203773452463) (lf 1071986461069115434) (lf 140203773452463) (lf 140203773452463)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 138547794247708) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 1135012667535917120) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 8707800028486463782924) (lf 14295916691) (lf 14295916691)) (lf 16846119099)) (node (node (lf 1812111379) (lf 963872584167505978) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 1071955127001006092) (lf 3825639465) (lf 3825639465)) (node (lf 1567320846489042972) (lf 9445804900524521013262) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 1157564759124345024)) (node (node (lf 85232590957989897410068490) (lf 954855485616750620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592287) (lf 630578717441228808) (lf 4362592287) (lf 4362592287)) (node (lf 8255283307) (lf 122056126218266) (lf 8255283307) (lf 8255283307)) (lf 3309873)) (node (node (lf 99517413499043) (lf 131952939434024) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 8707863076682223829000) (lf 14027399305) (lf 14027399305)) (node (lf 140753663525072) (lf 8707863109667572662340) (lf 140753663525072) (lf 140753663525072)) (lf 3490145))) (node (node (node (lf 1122439) (lf 864783496760524840) (lf 1122439) (lf 1122439)) (node (lf 20401618984) (lf 1144050653250650208) (lf 20401618984) (lf 20401618984)) (node (lf 16443416725) (lf 8191020979543525720078) (lf 16443416725) (lf 16443416725)) (lf 139104664527037)) (node (node (lf 46732801187861) (lf 1035937874786959432) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 738675004706947098) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 9445471637450629873684) (lf 140202699579551) (lf 140202699579551)) (lf 3211529)) (node (node (lf 4093878293) (lf 810743593928343580) (lf 4093878293) (lf 4093878293)) (node (lf 17114325167) (lf 8707502788712033533960) (lf 17114325167) (lf 17114325167)) (node (lf 200119438647396) (lf 8707745998485074772004) (lf 200119438647396) (lf 200119438647396)) (lf 3309885)) (node (node (lf 8412526037914533249156) (lf 95669055127598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 8781289767206029213708) (lf 1679499) (lf 1679499)) (node (lf 1859763) (lf 140752387571806) (lf 1859763) (lf 1859763)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 1117009267364134996) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 738667307521572876) (lf 6375989263) (lf 6375989263)) (lf 9298276040562678857908)) (node (node (lf 352267) (lf 136350985707640) (lf 352267) (lf 352267)) (node (lf 103915996881045) (lf 882780301741817864) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295834777) (lf 882783596853936142) (lf 14295834777) (lf 14295834777)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 16106913859) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 1466410) (lf 35738222026781) (lf 35738222026781)) (node (lf 1053968771944571042) (lf 8781650059574266019860) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375385)) (node (node (lf 122606218043535) (lf 131954817695772) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910847266882) (lf 7231862342004387381256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13503584176538450182222) (lf 999913472794427434) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244363))) (node (node (node (lf 872488965) (lf 1116976279800709144) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 131953073061934) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 1152998479011069964) (lf 184724396580942) (lf 184724396580942)) (lf 2056315)) (node (node (lf 81605370723245044522893318) (lf 954862086377865268) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2023609) (lf 98415686270988) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 8191291195521168441358) (lf 16846151899) (lf 16846151899)) (lf 70926620958785)) (node (node (lf 12416393365) (lf 94568200765464) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472885) (lf 1071971072536854608) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099004218327990436) (lf 7231970438291049119770) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195173)) (node (node (lf 1017911383462019235) (lf 139654083887132) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 126458200129670) (lf 103363220307976) (lf 126458200129670) (lf 126458200129670)) (node (lf 8855513644349823500462) (lf 114361826410556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195229))) (node (node (node (lf 13221601413) (lf 864777999202385950) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1144046259633373248) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739747986) (lf 8707863078881247084556) (lf 981902380739747986) (lf 981902380739747986)) (lf 8658067565)) (node (node (lf 10134659219) (lf 1135009370007896122) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 7674539170375017906196) (lf 69825498701911) (lf 69825498701911)) (lf 3195139)) (node (node (lf 981871590588432522) (lf 1134999473395925020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8523341883) (lf 76974940848136) (lf 8523341883) (lf 8523341883)) (node (lf 7449960491) (lf 140747824168986) (lf 7449960491) (lf 7449960491)) (lf 3506485)) (node (node (lf 95119098552453) (lf 6862972514117985091624) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490495625) (lf 130851011411976) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 130855037943876) (lf 2023669) (lf 2023669)) (lf 3408231))) (node (node (node (lf 1237127) (lf 92368305651752) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 1144050660901109880) (lf 417827) (lf 417827)) (node (lf 1540295949585891350) (lf 6051225688587089690638) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1153060609606910140)) (node (node (lf 117110136283283) (lf 963886877818667092) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 936847139119169562) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144036915530023070) (lf 999880487445282836) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195149)) (node (node (lf 52228882915343) (lf 864790088797028380) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575999) (lf 666607514460258312) (lf 8657575999) (lf 8657575999)) (node (lf 132507057823949) (lf 114360215797796) (lf 132507057823949) (lf 132507057823949)) (lf 3440961)) (node (node (lf 3154452519) (lf 98967590010932) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 6936642381429482881036) (lf 1925339) (lf 1925339)) (node (lf 8121131109) (lf 140753461313646) (lf 8121131109) (lf 8121131109)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 756688309610414104) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 136350985551968) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 8191093036038052151308) (lf 16040730831) (lf 16040730831)) (lf 974935)) (node (node (lf 1155085) (lf 810743599766863918) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 999873890375589896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136353804877976) (lf 1062927584633110542) (lf 136353804877976) (lf 136353804877976)) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 131956697292900) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 12617932860) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 140747421515796) (lf 59930162274341) (lf 59930162274341)) (lf 3490073)) (node (node (lf 12953313433) (lf 1026937269984591900) (lf 12953313433) (lf 12953313433)) (node (lf 125908377247941) (lf 8707601867903835865096) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361574202983892762670) (lf 1153035862406725674) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 11543863324) (lf 1409392645) (lf 1409392645)) (node (lf 103365704188044) (lf 9298059832039456702516) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948557) (lf 7674728317161321299980) (lf 16174948557) (lf 16174948557)) (lf 8523833403)) (node (node (lf 1171597) (lf 1035926879670681652) (lf 1171597) (lf 1171597)) (node (lf 1564839) (lf 936847138179645452) (lf 1564839) (lf 1564839)) (node (lf 1126021967331868826) (lf 9445669792535699652622) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358904001)) (node (node (lf 12416393365) (lf 1135039057694261272) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401697964) (lf 15838576691) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1612353544697692198) (lf 8191237158922709663770) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3375401)) (node (node (lf 55528894308389) (lf 131952939352094) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142137864) (lf 107761266884616) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 141303419363565) (lf 130854501072956) (lf 141303419363565) (lf 141303419363565)) (lf 3162463))) (node (node (node (lf 1105927) (lf 1035914785042776094) (lf 1105927) (lf 1105927)) (node (lf 130853629116558) (lf 131955757416534) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 130851279847436) (lf 46734814781461) (lf 46734814781461)) (lf 8389500989)) (node (node (lf 14161207443) (lf 963875882702389312) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 81367283351572) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 9445426601454356086804) (lf 69825364451359) (lf 69825364451359)) (lf 3293443)) (node (node (lf 15944730714125) (lf 105564659515420) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 5460875831733246869512) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 11006197796) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 125905424130181) (lf 954855486422417448) (lf 125905424130181) (lf 125905424130181)) (node (lf 647179) (lf 6051171644292049518604) (lf 647179) (lf 647179)) (node (lf 2007219) (lf 8781650092559614853200) (lf 2007219) (lf 2007219)) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 1116985075893731368) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 1112467182413004808) (lf 1466531) (lf 1466531)) (node (lf 1827031) (lf 84671925010446) (lf 1827031) (lf 1827031)) (lf 70927023824991)) (node (node (lf 954846693886673028) (lf 131955623551060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 1153006175592538138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 7231970434992514236436) (lf 8657838175) (lf 8657838175)) (lf 3326221)) (node (node (lf 10551960982613777367054) (lf 131953475354652) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575613) (lf 8191020976244990836744) (lf 12953575613) (lf 12953575613)) (node (lf 132507057627309) (lf 8781650068370359042084) (lf 132507057627309) (lf 132507057627309)) (lf 3178821)) (node (node (lf 11745435815) (lf 102266124894266) (lf 11745435815) (lf 11745435815)) (node (lf 14027432133) (lf 81373255860236) (lf 14027432133) (lf 14027432133)) (lf 7852564533) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 1116998272247857216) (lf 15503515783) (lf 15503515783)) (node (lf 15906480269) (lf 7231817308207136849932) (lf 15906480269) (lf 15906480269)) (lf 16712114357)) (node (node (lf 11342520455) (lf 105564660129856) (lf 11342520455) (lf 11342520455)) (node (lf 93091568025198314593337380) (lf 806229004821676040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 6936714440123032567822) (lf 14430150857) (lf 14430150857)) (lf 141304358985967)) (node (node (lf 1237015) (lf 1035945571368353878) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 11006828580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 9445615752638705991700) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 10671546511) (lf 102261024309276) (lf 10671546511) (lf 10671546511)) (node (lf 17248559293) (lf 693629112224530440) (lf 17248559293) (lf 17248559293)) (node (lf 9298240007368016167116) (lf 9445795905419894161444) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342661))) (node (node (node (lf 1204359) (lf 864774700667502616) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 139654084264062) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 846753699786473484) (lf 14966972559) (lf 14966972559)) (lf 2039929)) (node (node (lf 11610988677) (lf 131953073414190) (lf 11610988677) (lf 11610988677)) (node (lf 466967) (lf 16577003528) (lf 466967) (lf 466967)) (node (lf 778331) (lf 8781496933888400261134) (lf 778331) (lf 778331)) (lf 70927023841345)) (node (node (lf 1261038683667202056) (lf 1135033559263707238) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 11658900736126696767516) (lf 999913478498795600) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 134706081079493) (lf 8191093043734633545754) (lf 134706081079493) (lf 134706081079493)) (lf 3293467)) (node (node (lf 2885984291) (lf 136347495694364) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 936823494652805128) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407411994799) (lf 15838576682) (lf 131407411994799) (lf 131407411994799)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 9328918556) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 131953878368314) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 9445615748240659480588) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114816747)) (node (node (lf 1712265) (lf 864793392365174842) (lf 1712265) (lf 1712265)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389304349) (lf 129751902421006) (lf 8389304349) (lf 8389304349)) (lf 1157564759124410608)) (node (node (lf 85232590831888008332066826) (lf 1144001175226662940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 15973376110) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 8707800036183045177370) (lf 1925227) (lf 1925227)) (lf 3178801)) (node (node (lf 95119098552483) (lf 864785697729937448) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646789) (lf 8707800026287440527368) (lf 1646789) (lf 1646789)) (node (lf 132507124990160) (lf 8781587035567761784900) (lf 132507124990160) (lf 132507124990160)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 783718703467708456) (lf 9597689991) (lf 9597689991)) (node (lf 167130062766120) (lf 138554572243040) (lf 167130062766120) (lf 167130062766120)) (node (lf 14295916693) (lf 666610812995141646) (lf 14295916693) (lf 14295916693)) (lf 141304224719085)) (node (node (lf 46730922074131) (lf 1144019867797536832) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526441) (lf 9933086740) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 90169885884436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 4093878299) (lf 136350985551900) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 7231763262812585050120) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441399517284) (lf 7674728330355460833316) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440955)) (node (node (lf 6641602578041397330052) (lf 1117024660258488360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695949) (lf 8190993956846249820172) (lf 1695949) (lf 1695949)) (node (lf 2056403) (lf 9445804936808404729936) (lf 2056403) (lf 2056403)) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 1135017068803883080) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 8707556834106585333772) (lf 7449747535) (lf 7449747535)) (lf 16443547861)) (node (node (lf 106507) (lf 11543511107) (lf 106507) (lf 106507)) (node (lf 103916265447573) (lf 846751500763291656) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430052505) (lf 90169483231246) (lf 14430052505) (lf 14430052505)) (lf 141304358756543)) (node (node (lf 10671562903) (lf 1144031962425442390) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 122052099334186) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 8781587009179482718228) (lf 15772475619) (lf 15772475619)) (lf 3195157)) (node (node (lf 14966841503) (lf 105559559241756) (lf 14966841503) (lf 14966841503)) (node (lf 680003) (lf 8707556831907562078216) (lf 680003) (lf 680003)) (node (lf 9298226494919463764140) (lf 13153894442) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539273))) (node (node (node (lf 1335443) (lf 1026904287253135384) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 1080966176827719726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513262256791076936) (lf 9395585036) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114361)) (node (node (lf 9961593097067773902854) (lf 837768496066019380) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564857) (lf 1071955126732570632) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8707745986390446866446) (lf 8255168603) (lf 8255168603)) (lf 70926889590881)) (node (node (lf 10268893321) (lf 1135043454868357240) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472891) (lf 16577593424) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260036) (lf 10335109146) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522847)) (node (node (lf 11208532131) (lf 1135032458745249820) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178888) (lf 1071931485487185928) (lf 126458200178888) (lf 126458200178888)) (node (lf 140203773255855) (lf 1153051255569743914) (lf 140203773255855) (lf 140203773255855)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 139647305891868) (lf 13221568645) (lf 13221568645)) (node (lf 4228243471) (lf 1144019866924875840) (lf 4228243471) (lf 4228243471)) (node (lf 14698602707) (lf 8781587004781436207116) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 1812127763) (lf 102263910301754) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 806225706689396750) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846086340636) (lf 6051225691885624573972) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 1157564758855909568)) (node (node (lf 120409073901723) (lf 92365419511836) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 7231754255613330292744) (lf 8523358271) (lf 8523358271)) (node (lf 7315742763) (lf 9445732849527552720922) (lf 7315742763) (lf 7315742763)) (lf 3326257)) (node (node (lf 125905692565667) (lf 1135001675372658728) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646729) (lf 8781650052977196253192) (lf 1646729) (lf 1646729)) (node (lf 974947) (lf 8781650085962545086532) (lf 974947) (lf 974947)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 900812289283219496) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1144052852273938528) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 81373390077966) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606975724)) (node (node (lf 83418980732527781374738436) (lf 1117002668079775816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 84665818234906) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088654) (lf 846758097832984596) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3227913)) (node (node (lf 4093878285) (lf 954858784151683100) (lf 4093878285) (lf 4093878285)) (node (lf 17114325151) (lf 8781289765007005958152) (lf 17114325151) (lf 17114325151)) (node (lf 132507057873125) (lf 8781532974780047196196) (lf 132507057873125) (lf 132507057873125)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 131953073684526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 9445372553860781031436) (lf 1794255) (lf 1794255)) (node (lf 9224480056518695862450) (lf 8781713150650979549278) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 1135023665873649748) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 6936714439023520940044) (lf 7449731087) (lf 7449731087)) (lf 991351)) (node (node (lf 1155211) (lf 136350985551939) (lf 1155211) (lf 1155211)) (node (lf 134702859460773) (lf 936823494652878856) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711753881) (lf 936826793187688462) (lf 16711753881) (lf 16711753881)) (lf 9445881521099734106334)) (node (node (lf 14429708439) (lf 136348770959456) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 2023466) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 9445732846229017837588) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 122608365592719) (lf 1117002666804314140) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953868501719538221060) (lf 7674584199774221926408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503516619794991923246) (lf 13959299114) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 1134990678310223896) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884133) (lf 1135039059170656302) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580936) (lf 7231970430594467725324) (lf 184724396580936) (lf 184724396580936)) (lf 8523849851)) (node (node (lf 11745353871) (lf 963869285632622644) (lf 11745353871) (lf 11745353871)) (node (lf 1564851) (lf 135799081615372) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 114358739402766) (lf 14967070875) (lf 14967070875)) (lf 14167680482238421270592)) (node (node (lf 1253525) (lf 83569326391320) (lf 1253525) (lf 1253525)) (node (lf 139101174472877) (lf 14899634270) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820014244) (lf 8191201130125690634266) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227941)) (node (node (lf 1351717) (lf 1135043453861691420) (lf 1351717) (lf 1351717)) (node (lf 126458200178822) (lf 8781496930589865377800) (lf 126458200178822) (lf 126458200178822)) (node (lf 9372026984762365821102) (lf 122058407919676) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3277149))) (node (node (node (lf 11074183301) (lf 900806796221415454) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 1135039060915486792) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 8781650055176219508748) (lf 1744981) (lf 1744981)) (lf 70926889492541)) (node (node (lf 10403094675) (lf 1144016569262653498) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 16577052686) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 8191048004439824875540) (lf 53332690001951) (lf 53332690001951)) (lf 3227907)) (node (node (lf 981886983952621706) (lf 95669054717980) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228243487) (lf 8707493781512778776584) (lf 4228243487) (lf 4228243487)) (node (lf 8255266859) (lf 882795691481841700) (lf 8255266859) (lf 8255266859)) (lf 3522869)) (node (node (lf 125905692598437) (lf 1080959579355201576) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399305) (lf 140746616209416) (lf 14027399305) (lf 14027399305)) (node (lf 2056437) (lf 140750642741316) (lf 2056437) (lf 2056437)) (lf 3457383))) (node (node (node (lf 1368199) (lf 1026913083346157608) (lf 1368199) (lf 1368199)) (node (lf 417811) (lf 1144052859924365436) (lf 417811) (lf 417811)) (node (lf 1540295950055694358) (lf 693632410759413774) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 1139548161054703804)) (node (node (lf 99516071190661) (lf 116557561462868) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 10335182874) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915261587614) (lf 9932455956) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3244301)) (node (node (lf 52228882882575) (lf 900818886352863260) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575929) (lf 6936642379230459625480) (lf 4362575929) (lf 4362575929)) (node (lf 132507057823917) (lf 8707800041680603316260) (lf 132507057823917) (lf 132507057823917)) (lf 3506497)) (node (node (lf 6912548903) (lf 1116991675178090548) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 7231790286609372577804) (lf 1794187) (lf 1794187)) (lf 8121131061) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 94568201674776) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 138550008840288) (lf 101716168319113) (lf 101716168319113)) (node (lf 1827023) (lf 90169349013516) (lf 1827023) (lf 1827023)) (lf 2040055)) (node (node (lf 1206980094170578948) (lf 864786795295408174) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002857885867424759972) (lf 999897532694511624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117010369560772760) (lf 1071934784022069262) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 1117018061242564708) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738221977629) (lf 1071960073394044988) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418382426148) (lf 9445795896623801139220) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522841)) (node (node (lf 1581215) (lf 117654187327516) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 8781388844198808289288) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192090855) (lf 14898937898) (lf 132507192090855) (lf 132507192090855)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 95666840125468) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961380) (lf 1080981570393391156) (lf 129754989961380) (lf 129754989961380)) (node (lf 16174948553) (lf 8191237151226128269324) (lf 16174948553) (lf 16174948553)) (lf 17114833147)) (node (node (lf 1171593) (lf 131953476067380) (lf 1171593) (lf 1171593)) (node (lf 1564823) (lf 999897532962947084) (lf 1564823) (lf 1564823)) (node (lf 8389353501) (lf 122055320911886) (lf 8389353501) (lf 8389353501)) (lf 141304224751857)) (node (node (lf 12416393353) (lf 94568603435036) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898730676) (lf 15839158380) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1612353545167495206) (lf 107762474844186) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3162411)) (node (node (lf 10773132748219717271556) (lf 131951999320094) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 180324806459400) (lf 8707745983091911983112) (lf 180324806459400) (lf 180324806459400)) (node (lf 132507192107217) (lf 140750105870396) (lf 132507192107217) (lf 132507192107217)) (lf 3211615))) (node (node (node (lf 1006706695) (lf 1116979578335592478) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823246) (lf 131956696973408) (lf 130854635823246) (lf 130854635823246)) (node (lf 7852433477) (lf 140746884644876) (lf 7852433477) (lf 7852433477)) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 105562445185088) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 936830091722645524) (lf 12953526453) (lf 12953526453)) (node (lf 52232641437727) (lf 6936714443421567451156) (lf 52232641437727) (lf 52232641437727)) (lf 3318163)) (node (node (lf 33537051025429) (lf 109962706092060) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575599) (lf 5682236760618164142088) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 1071946878649974820) (lf 16040943843) (lf 16040943843)) (lf 3473719)) (node (node (lf 99517413499013) (lf 9298113868637915480104) (lf 99517413499013) (lf 99517413499013)) (node (lf 745539) (lf 639588115719241740) (lf 745539) (lf 745539)) (node (lf 2056439) (lf 9445732879214366670928) (lf 2056439) (lf 2056439)) (lf 3195245))) (node (node (node (lf 9740205143286557491204) (lf 1134999474403246120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466515) (lf 666607515064238088) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 8707556835206096961550) (lf 14967038103) (lf 14967038103)) (lf 70927023726687)) (node (node (lf 954862087250813074) (lf 1117009265149542484) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105016045559963) (lf 90163376373796) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329681) (lf 103364025614356) (lf 70925010329681) (lf 70925010329681)) (lf 3162383)) (node (node (lf 10671579287) (lf 1116991671687872540) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744829) (lf 81372987424776) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127590605) (lf 9445732855025110859812) (lf 139104127590605) (lf 139104127590605)) (lf 3195205)) (node (node (lf 11342766215) (lf 1135009372222488634) (lf 11342766215) (lf 11342766215)) (node (lf 15906513101) (lf 8707529812508821061644) (lf 15906513101) (lf 15906513101)) (lf 7852433461) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1135012670757371968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027648652) (lf 7674539165976971395084) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980549861)) (node (node (lf 11342651529) (lf 105564659540032) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593337364) (lf 74770213584904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868629) (lf 7231862345302922264590) (lf 16711868629) (lf 16711868629)) (lf 141304358985951)) (node (node (lf 2080579607) (lf 131955757768790) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065261234) (lf 16577232932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7181475939) (lf 8191291198819703324692) (lf 7181475939) (lf 7181475939)) (lf 3326223)) (node (node (lf 14966579351) (lf 1026922976333217820) (lf 14966579351) (lf 14966579351)) (node (lf 17248559289) (lf 7674539163777948139528) (lf 17248559289) (lf 17248559289)) (node (lf 9298240007368016167084) (lf 12616957994) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375433))) (node (node (node (lf 1335431) (lf 954846693215076376) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 1135043457082949752) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714383) (lf 882782497342308364) (lf 16040714383) (lf 16040714383)) (lf 13872528070710259515448)) (node (node (lf 918828891447050372) (lf 131953072824366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516119) (lf 1062924286098300936) (lf 516119) (lf 516119)) (node (lf 745555) (lf 7674728318260832927758) (lf 745555) (lf 745555)) (lf 70927023808609)) (node (node (lf 10268893333) (lf 136355549110392) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734477227950108) (lf 13959299123) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 134706081079461) (lf 90170288537626) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 2886000675) (lf 138546787385372) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 999873890375516168) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203773485231) (lf 15972810794) (lf 140203773485231) (lf 140203773485231)) (lf 3162451))) (node (node (node (lf 9463472261) (lf 16107266076) (lf 9463472261) (lf 9463472261)) (node (lf 3154468879) (lf 131954281021504) (lf 3154468879) (lf 3154468879)) (node (lf 14430150867) (lf 8191291194421656813580) (lf 14430150867) (lf 14430150867)) (lf 17114816731)) (node (node (lf 114358739894408) (lf 900822189384204346) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 9396215820) (lf 1515577) (lf 1515577)) (node (lf 1567320846489043028) (lf 130851414065166) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 9482770506747171700928)) (node (node (lf 85232590957989897477251082) (lf 94569274605596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 17181335680) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 8781587012478017601562) (lf 7449976939) (lf 7449976939)) (lf 3211569)) (node (node (lf 99517145063587) (lf 954857690277511208) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490495625) (lf 8781587002582412951560) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837136) (lf 9445669822222513602628) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 810740301231980584) (lf 10134560903) (lf 10134560903)) (node (lf 20401471528) (lf 139654083887200) (lf 20401471528) (lf 20401471528)) (node (lf 16443416773) (lf 6936642382528994508814) (lf 16443416773) (lf 16443416773)) (lf 141304224719037)) (node (node (lf 29139004497941) (lf 954873081494143048) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 16577101844) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8707601874500905631764) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3383707)) (node (node (lf 33537050976269) (lf 138550008840220) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 8190993954647226564616) (lf 17114325179) (lf 17114325179)) (node (lf 200118431989860) (lf 8191237164420267802660) (lf 200118431989860) (lf 200118431989860)) (lf 3178813)) (node (node (lf 8412526040113757855906) (lf 1135039058768003112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 78074720927756) (lf 1794253) (lf 1794253)) (node (lf 2056371) (lf 129757271130206) (lf 2056371) (lf 2056371)) (lf 3162479)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 963886880033259604) (lf 2751782921) (lf 2751782921)) (node (lf 5436465167) (lf 8781343810401557757964) (lf 5436465167) (lf 5436465167)) (lf 16443547829)) (node (node (lf 122891) (lf 125355869429860) (lf 122891) (lf 122891)) (node (lf 101716973625493) (lf 882780298319126536) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868569) (lf 8781388847497343172622) (lf 16711868569) (lf 16711868569)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 125353654517856) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 122053777408042) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 9445669795834234535956) (lf 15504007331) (lf 15504007331)) (lf 3227925)) (node (node (lf 105014032031887) (lf 131954280759324) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 9445426594857286320136) (lf 1613893) (lf 1613893)) (node (lf 9298240007367613317292) (lf 1062957271447273514) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443))) (node (node (node (lf 729663413244969092) (lf 1035911486507892760) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10994736881380318601226) (lf 1080969475362652206) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1513262256791076936) (lf 1062926485121482764) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17249018041)) (node (node (lf 9961593105863866925062) (lf 864790093830291508) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515687) (lf 806222408020246540) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 8781532962685419290638) (lf 6376087579) (lf 6376087579)) (lf 70926889590849)) (node (node (lf 1253527) (lf 1144050654123114616) (lf 1253527) (lf 1253527)) (node (lf 139100906021037) (lf 1062963873282097232) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820260004) (lf 1062934181702877210) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359011)) (node (node (lf 15235063971) (lf 136355548954652) (lf 15235063971) (lf 15235063971)) (node (lf 117661570236550) (lf 1152996279987814408) (lf 117661570236550) (lf 117661570236550)) (node (lf 9372026984762366017742) (lf 107764756545596) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473751))) (node (node (node (lf 10000375941) (lf 756691608145297438) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 1117024661869101120) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 9445669791436188024844) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 5570256915) (lf 131953878720570) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 936847138313863182) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846488993820) (lf 6936669407425293664276) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 1157563659344281792)) (node (node (lf 120409073868947) (lf 1026913080728420380) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 7674476113383164837896) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 129752707727386) (lf 7449960547) (lf 7449960547)) (lf 3375413)) (node (node (lf 125906229436579) (lf 1144008874627416104) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 9445732839631948070920) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 9445732872617296904260) (lf 679987) (lf 679987)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 954855489308098600) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 1135039062794535012) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 8707529813608332689422) (lf 1761367) (lf 1761367)) (lf 9445872513900345131196)) (node (node (lf 83418980840616371454885892) (lf 1135017066589290568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9150449853405299277976) (lf 846761396367941658) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1004422578034032798) (lf 882786895388819476) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326217)) (node (node (lf 1302559) (lf 131953072652316) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 5682263782215928414216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127639781) (lf 9445615761434799013924) (lf 139104127639781) (lf 139104127639781)) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 837768498280611892) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 5682263784414951669772) (lf 1925327) (lf 1925327)) (node (lf 2007157) (lf 130857722298476) (lf 2007157) (lf 2007157)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3211649) (lf 548899) (lf 548899)) (node (lf 3825541129) (lf 125355869110368) (lf 3825541129) (lf 3825541129)) (node (lf 1712335) (lf 7231862344203410636812) (lf 1712335) (lf 1712335)) (lf 1040503)) (node (node (lf 1171595) (lf 138550008963196) (lf 1171595) (lf 1171595)) (node (lf 134702859460757) (lf 936847137911209992) (lf 134702859460757) (lf 134702859460757)) (node (lf 136353804878024) (lf 999877188910399502) (lf 136353804878024) (lf 136353804878024)) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 138547794247776) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 130853897093162) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 129752305074196) (lf 59930162520133) (lf 59930162520133)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 1135017065582231580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 8191093033839028895752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584176538449985582) (lf 1062963868517138474) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 1143997877564981272) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1144046258425413678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 103363488743436) (lf 14027448521) (lf 14027448521)) (lf 8389615675)) (node (node (lf 13892837519) (lf 98965375418420) (lf 13892837519) (lf 13892837519)) (node (lf 1466535) (lf 882782497342382092) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 8707800029585975410702) (lf 14698569883) (lf 14698569883)) (lf 141304359002361)) (node (node (lf 101715094446217) (lf 131952939302936) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100905971885) (lf 14899142750) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 103364428267546) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 55528088969251) (lf 1144050653250650140) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 7674728314962298044424) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 8781650081564498575420) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293533))) (node (node (node (lf 13221666949) (lf 954849991749959710) (lf 13221666949) (lf 13221666949)) (node (lf 104465350049934) (lf 1026937269984690260) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933445) (lf 9445732841830971326476) (lf 5704933445) (lf 5704933445)) (lf 8658067517)) (node (node (lf 14161191059) (lf 900825487919087680) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 1071955127135223822) (lf 3825541145) (lf 3825541145)) (node (lf 53332689936415) (lf 84672327663636) (lf 53332689936415) (lf 53332689936415)) (lf 3252619)) (node (node (lf 981886983751221386) (lf 98967589650460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 8781280757807751200776) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 936838887815594020) (lf 16040960235) (lf 16040960235)) (lf 3359031)) (node (node (lf 99517145063557) (lf 1080969474959999016) (lf 99517145063557) (lf 99517145063557)) (node (lf 745551) (lf 8781713103371979554824) (lf 745551) (lf 745551)) (node (lf 2007267) (lf 122059750096976) (lf 2007267) (lf 2007267)) (lf 3506535))) (node (node (node (lf 1122313) (lf 1035920282600914984) (lf 1122313) (lf 1122313)) (node (lf 1482931) (lf 806221308240166920) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 6936669404126758780942) (lf 14967038163) (lf 14967038163)) (lf 1153060609204256956)) (node (node (lf 117110136316053) (lf 1026937272601968724) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 12013748250) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371950412022486253726) (lf 1062930883167993876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260685)) (node (node (lf 52231030431759) (lf 98962489376796) (lf 52231030431759) (lf 52231030431759)) (node (lf 8657575997) (lf 7231790284410349322248) (lf 8657575997) (lf 8657575997)) (node (lf 139104396091597) (lf 8781587017975575740452) (lf 139104396091597) (lf 139104396091597)) (lf 3522881)) (node (node (lf 6912598055) (lf 1135006073687605300) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 7674512144379207122956) (lf 1925259) (lf 1925259)) (lf 8389566517) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 783709907374686232) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 139649520484448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1958095) (lf 8707601870102859120652) (lf 1958095) (lf 1958095)) (lf 2089207)) (node (node (lf 147335430619140) (lf 954858787842981934) (lf 147335430619140) (lf 147335430619140)) (node (lf 9002857885867424759956) (lf 9127223304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136353804779672) (lf 7231970431693979353102) (lf 136353804779672) (lf 136353804779672)) (lf 2105473)) (node (node (lf 1261038683667218452) (lf 1135032459752079460) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311925) (lf 936856486645727300) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681093) (lf 6936714446720102334490) (lf 130307497681093) (lf 130307497681093)) (lf 3162395)) (node (node (lf 1581209) (lf 1144031961552699420) (lf 1581209) (lf 1581209)) (node (lf 1026937276964864197) (lf 9445471630853560107016) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 140203907735783) (lf 1062971565098647594) (lf 140203907735783) (lf 140203907735783)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 98965375057948) (lf 4630618117) (lf 4630618117)) (node (lf 129753983254668) (lf 131953475715124) (lf 129753983254668) (lf 129753983254668)) (node (lf 1080978823360118984) (lf 107761535320076) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599019)) (node (node (lf 1712271) (lf 1116991672963498036) (lf 1712271) (lf 1712271)) (node (lf 2023615) (lf 999876091076919308) (lf 2023615) (lf 2023615)) (node (lf 8389402709) (lf 8707863079980758712334) (lf 8389402709) (lf 8389402709)) (lf 141304224751809)) (node (node (lf 1253513) (lf 783713199668314140) (lf 1253513) (lf 1253513)) (node (lf 1135012671898730668) (lf 15838666860) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911075) (lf 8781532969282489057306) (lf 16040911075) (lf 16040911075)) (lf 3195179)) (node (node (lf 10773348927599102173218) (lf 783720904437121064) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 180325276262408) (lf 8781532959386884407304) (lf 180325276262408) (lf 180325276262408)) (node (lf 141303419363537) (lf 8191291225207982391364) (lf 141303419363537) (lf 141303419363537)) (lf 3277151))) (node (node (node (lf 1543577607) (lf 1134993976845107230) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 1135032458745249888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 8781713105571002810380) (lf 5704818709) (lf 5704818709)) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 131954281373760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 936847138716516372) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 7231862348601457147924) (lf 69825364418591) (lf 69825364418591)) (lf 3326211)) (node (node (lf 1946378261) (lf 116559775957020) (lf 1946378261) (lf 1946378261)) (node (lf 12953575583) (lf 6051171642093026263048) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 7231970443788607258660) (lf 16846282987) (lf 16846282987)) (lf 3506487)) (node (node (lf 125906229502117) (lf 1026913080728879144) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 6936615359831718608908) (lf 876611) (lf 876611)) (node (lf 2023635) (lf 129756331606096) (lf 2023635) (lf 2023635)) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 1144006673658003496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 806225706286743560) (lf 1482805) (lf 1482805)) (node (lf 1761431) (lf 8781343811501069385742) (lf 1761431) (lf 1761431)) (lf 70927023595583)) (node (node (lf 7822230218758660702340) (lf 1135023663659057236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001528627387) (lf 846766893926080548) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838161) (lf 7674728321559367811092) (lf 8657838161) (lf 8657838161)) (lf 3211535)) (node (node (lf 10671579279) (lf 1135006070465789980) (lf 10671579279) (lf 10671579279)) (node (lf 17248559295) (lf 8707529810309797806088) (lf 17248559295) (lf 17248559295)) (node (lf 139104127590573) (lf 129753378816036) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)) (node (node (lf 15503532199) (lf 954868685662224448) (lf 15503532199) (lf 15503532199)) (node (lf 14027432077) (lf 8781316788803793485836) (lf 14027432077) (lf 14027432077)) (lf 16980582645) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p30134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb407f82e7103e236441288d70ebf03a43af481f803a00a430e863105c60bb407f82b1055a026404b86ab103e041c42a88571ce6240240fc6ab05da0ab430e8831106e18f434b85a304c6207a42ac10701d221543af88f090ab18f434c84eb0ebe2152417c099012e39a40838827097e238c42f86ab032e13ac498482791fe1ac446c482391821ac4457425d8bfe180c302825d1166230425f88b684bb00ac302801d0c0207ac30185ff020a00a401188230916123c04580ff04ba20bc41388f711ce06ec03c8b98905f20bc0dd84bf123d20be417884f897e20d2417c0e916e212fc03c88ee905b00ac01186970d32168c2cf847d1cf1208e30185ff11e6242c25f89028a6b187408282ad05ce14d440dc4870e37236c48186b10d56241c485890d0c7a1a5c2d18263114114d6082871b05ce0ab430e853511b223d435886ab11f623fc480863d0d2e168c131889e8e370b8c17682e7058e0ab4155861d0132208445788b5091622c445b80790d621aac45e88c11186048c31e8713061a1a5c37388ad0b46167c3ab8271068e226c45d81f30c320aa229ac029003a0b8c17680ff0a6a186441780e915c914d617382af055a041404b882d0e36236c432853503e6228413085a1120d1c6e0828823105e03a4014801d05c60bb407f82e70046122c045881b003a008c176848b011604144168823105e03a42fe802905c603fc16382b1055e0ab430e83f10132025c38d85e30a8639040cb884f0d62216c31e859f1251213e474884f10b1216e35886ab0dc6190c498482d904600a400e82e305da03fc15882ad0132025c416819710b51c6e15682ab01320c340828823105e03a42fe82c7055e025c43386e3119a14d448881f31146168413046e384de1aac46a811f06221c6c14386e30ea5219e15682ab01320c3430e81050d2e167c2d588cf114a07cc29a482f85da0b9c156861d104a20bc414c82b1cd21aac41888370c7a167c34b48238052007417182ed01fe0b9c15682ab013207d441485351046219615682ab0132232c18686490c862434352890a90b7008c00e882f120a216c074848b011623ac427c0791cf920b6014801d05c60bb407f8023105a20bc48280e90916022c3af88ea905b00a400e82e305da03fc17382ad055602640fa88290a6a213c411c82d104639a4321830c905b03a4416484f855a0aac1fa83f10132232c186864909d920b617682ad05560264011801d0916022c3af88e9118e1aac186864911e120a617682e70046007446d8825091603a4045881b91ae1d7e03c8b7c8a6b17f413782ed0c5a0b9c16383eb003a0d1c18882a90eae1b9c3a78287050a03a40da81bb10522074416848b074239a42bf8534820b026443d861d10f221cc082886b1cd61aac2ff887f0c6218f415582ad058e0bb417186990d2e0c3440d886709a2168c2cf886904de219443b83470c3207dc3af8871090e13ac437884f01d2041c3d6c11f05523834389475f8c32042423ac2a90ebe1b8c3d88474820b21cc43c861d013200ac01182e70c6217542ed85ef0c0217fc301860510ea21f443788670d4609bc43f83610d321a5c18684d10b46167c4348877040e18dc30c8505058a041423e887108821eb42384e898e2e20143b94e878bfe18c2742c19b0d31179e2f382c49d0714e437287d89d0300a4011847d030e046273fc63d0bd9066e1fa83f1033613ba73ec099012e2d6c5bd817316dd39ee09f808a84bb0fac00e83a3105623d448788b711d20e440dd825c9cf3081c1624e778dc61c6a73ac92d1cae2342739c4eb032d39c648a83f507e2238471c86b10c3e24b431e86950d2e0db42774e6f84f2187c32485ec911f223c0dd88809cdb09dc14e42a184ee0a82735c87d10d61ac44394e69905620d435888249ccf04e40454e658c6e0be613882f89cc71ac44964e618a9a15a272fc8130f55397631e869684bb01e45c9425b84b60aec12e4e5b835a081a388c7eb0e2139660c0817d02ae09e418385dd05890a6e13b829a8cef19dc2ea86729caf09e4321830a9cab181c33a8e538bc614ba728c2790609393e30486749c9b1884100850f0a8514c629885d70a69392e5278a710d4a29ca724cbe502da3282723c60d0a59287e50086a9143d391617482269c871024208840d1966390623d83ae8fbf1f7c3bfc7ff0efd38fe17282271c7b0aec1c44df780a637da71dc8050eb538e649789150d562382111c223055e08a271bc2030a16150a71ac03d1c67027c718c2671c5f1bcc4058746845b024c1164e2d90121cf236bc09f0dea1b5c3bf83969c57132c714c6f71c4f1fac3da47418716146c02283968dbb1b743a04e258aae0fe2711c13101f138863c187378f821cda70fc4b10bd938762de85570b111cfe405873e9c37093c05747319c0a1cc270cc0af1bff37fc39f4e17896a0fe204fc08d013d38562a98249045902be04780ae8f5b17443d68e13901a1fd2708c54d0acd383e154874f1c1b204c3ab4e0b8e7a20243784e09812602bc1ec822c9c0f1bc4702c8090df904b609682c49c07202438f4e018e4237fe40586fe9bfb1f8c3e086f88e6b1ffc39a42a7854a0a9c1bc47cb8f9a1f2a238c44108e137ee31081ff05890c261b38649061137e621380b883b707240ed802e9bef100c1d14df583fe150a29cc5050a7107160e281d3005d) (ReplayFast.packedGroup 6 0x233c2bf860b108e07ac48d88bd062e06ec40f4503906e18f40828625005600a400e882d0936182428186710cda0cd42b880f9107620740f28881111e039c672482d906e0d8430f863d0d2e025c04a8023003a20b44278609090a19b404585bd018d20b61b0861f04ee0b74416484f805600a400e80ff109e19dc2bc8571111220ec0f28881111e03ac672484f866a2224260883a906f041435986a70c4a066c44288df11ca15e431e866d0c12126c29c81a09007239435989188ee71dcc40288029063042408389030a722162414c82712321a8448b48278d5a1a9c4984755812e1d52412c9110d5a24a2411c099012a33340b18bf0903f026404a8d1f02c6305240dc6070ce120060918e77100d0a8e13b82a28f571a9c35488dc8eab168c12d4751813211c613c84708dc3025449586e111311c5613b82dd053d1b862bc824085db0ccc19b88850d66222a165c8b70d5a2302141c629050a09763af88008337066c48b86af11b9066e35686b311c5041612e819b020a0fac00e82830596122424688fd11da0e841768755124e181c2b8852d0bc619b2176c8bf0056007448e81eb03761eaa165c283033604140cf88e11c7239c417689268507066c082825d109220cc45f82cb01ce206c14187510dc21c5408f8109020e242442e819d1c7214e61b6853885070c3c165826f012a0a0c14381b5037617dc449891d125a15fc11f481b909222fc04c881b06420c5c73a481b909222fc04c80950052007441980f901ce2fcc3eac163199d09760cd825d10911ebe30586708dcb1b943bb425d8336097447e84c112291d5642488fd098a24b238bc50b0a591b8e7448122892b201438b447186b60c1212ec19b020a24544938471121212544708e390d6224b431e86e306d60972371c62305da1a5a24ac105033611c448484891066188c49389150c2209dc16e8503125a1a8c4978361105a1924468853910ba041c23d869b0b3e168c49188a90c32125229cc099012e0454739450385ba184413b802b003a14e2238c19b124e066c48a861104ee0414015801d08e20b74281892f0d4624b429cc333053a19dc2b8857903d1125613882d705ba09dc0f9834f05521d5c3738713092a0a7c070811e8a070d8424a82dd07111256198889288e311bc4708e391ce20bb62d1825d84c622a20cdc3f100460974237819b09220eba0cdc2070336097430e8105116e0bb4300863105ce22bc41186ab117a230c2b8863d0cd90bb610388b7116611bc01483f508a618741fb802b11720bb424a8821021211c431882ab055a0b9c45788230d5622f4461863d0bda1a5c2cf851288e3186c30e85d50bfe208c46086a3117a230c1b086970d3216442cf84d1117611c40fa85390f5e11063f887d485db081c45b88b30c3a126417686310bfe12fc46042078c3a18141718630833700ac13f801d0c3a1104318860103d6180c2ff85ef0bb6175408282cb04de097430d80990a061b8c0cd88ff11ee1a8c0dd88fb12020d841868697119216442cf831911f20a140fa8e830ea9066e082825d0c3a110431885ef0c0217fc301802b04fe00740f586e30a060fac1d385db0baa11bc011881b123e1a8c48d892106c21a5c34c859f0b46066c1038e810589206e237861d03761eac40d849511de1a8c47883611d09206e0dd82cb109e09bc30d810901d20a243a784fb0dce2152371c3eb003a0e9c13f802911ea243c0dd87ab11d2125407f86e31055140e1f5801d074e09fc014850311ea243c0dd87ab11d2125407f8e690dc703a467245038dc60fac00e83a705961ac4413891f0376140c734849511de1eae1c88d688a0709bc08480e9051220bc08f4441820a0b2c13f825d0c361874014801d055a0b9c31682ed1036124407f844111b2237441280e90212140c47286e30c7a1a6426884710f561b9c389811e8dc7236446e84bf11c5140e23783f507e219e426984ed1a211106237802907ea114c00e827f01fe0ac415682ab0c3620a408486e311ea11042fe80e90a06178c40f88cd0c8639bc48b86a51231207e2fe82cb04de186c04c809706220a1c6368cd70e9e1b9c3d5847109a205cc0cb88588a070b2c1378099061a17b4466850306220a1c67a8cd70e9e0bdc3f9c6e70fe61742371c109055a0aac165861b08de02643558831106e0c3437188fb1202167c40f46e38212186c2fe80e9023e1b8c38986990dce134442ac7ab08e120de084861b10aa1104074811f08e6397c38948318d5600a41fa8453059620c42f188550bfa03a441b8e6f10b52156413863d120120de35882cb04de17f4074811f0dc61c4c31e86e7124a234c3ab81f510a920c601483f508a60fdc04c802b061a17b428986b104fe20c44698827062203a419e8cfc906319c4336857f067120a601483f508a60fdc0158e69105620a43558831106e18f42f6851310af15c43364855868e0aa2417c75f0e29207e15782ad0d2e178c2a1481b84ba11bc1f88023075d1d7e40687508e37192434c45358dce1d5c154425d8c3a097431882e7055a041429a848b0e3514d630e825d0c6214d417682e7055a0414011801d0116206c30e863105c60bb4014801d01fe207c45b88f510561d7c474481f8c3a18c4176849905c60b9c15882ad0132025c417881f115e20843558107118639cc428481f803a00a430e863105c6)) (q (ReplayFast.packedGroup 6 0x2832435c4a102820b141bf86cd0b4232f4434c84d1bf1219e342868b0bda0b143158141094121961f483eb07ca18bc162868b04aa37e42da83e907ce1af4317862b058a17b41b2864c90bf102c6e4485d841209aa42bc40b0802372442e847b10ad2176200840b10b7216420783e707ca13fc4298cb090b313fc6e7474b8f821d2a42bc401081a103c1f383e509de13b43448855831632ba429c47b10a3062c27746e7807e1b9a427c029003e1014053484d830a062416248498076028c6fe8566908b1f043f148418806029a27ac059074913c627a83ed09e11c6e30f83670e351a6630f8698907f01341e983a48f8f0bac113430584f20c1237ec6fd10121ba20cdc7c70336398c48a483785620ab40cb483585820aec0cb47998f320f8a419c7630f3920c604f882d885e20ae37d876d0f490c161b28304904f081c07c46ed8ffe1bb2412c6ff1043202c3ee41098d3e042240ec8450d46213217dc27102860bea408c76f101f204c40847c7833623823bec4af02e605123bbc66f013d1d8e405877c8eaf05143aace030de11b9e04e83950cdf1bec3b687848bdf1eec404879a8a7310a406345038eee1de44074349848e36a216cc8130ec50b2e1b482568453058c66841f780ee089a085c25d050d0426082810902161eac3aa410b82120414172810b0c0e200c493866f05ca0fdc1f880970046187c31e83610d32397424b85b303fe39040bcc3cd044d042e0858109020a0cd400e8333005607b41728179044107c630e8e8682f30fdc1f882bb058607ec0ff85b31cba19bc74389268213042c082802b003a07dc1728335066604242e185c90ae207b406282288213042c0fb8333066a041417283f707ea0fc4015801d0212198c335857103da088415b82bb058607ec0ff85b90a261a642f68477033a13ba084c10b03ee0ccc196810505ca042418783f707e2172c1bd80c50446089c0da81f1058607ec0ff85b90c7a1a64268817884db1d7c3e34179833e0674165827102f209b441f42cb915a0a0e137826c82f309c4141817904da21420bcc27106a2050c0bc4283904209b62fa828282f3185416d810702f107de08287ab0dc207dc15d836d04d90b2623d84ee84db06847228261827e06820fbc1050f561b8431e861f0212042c1fb83f507e2025c04a802b00521a5c34c859f04c213bc0c382c904ee0b7c30581f7058a114c33684650b7a09b410d80c685931eac3708503103a09c41878095067215e411f81b503aa0b642f985f51171098608287ab0dc218f430f86970b3e1a64281881d04e20424085830f07ee0254015847703ee0ce42bc823f0cda06d42f782d883ef18f430f82770c1607dc2f685710a2507de31e860b0cd9042608287ab0216042419b8892821304143d5882511c2025c370826111520d2431e810b061e025445f826f0592209c29c836d1ce22424165859f0c360ce44918579047e07dc0da81d5123a17ec142874f0dce1d5c1548109033220ca414c60710ad209e370861f122a04141fa83f110920684174813f044e0aec34c84ef0912130447e4825820a1eac08583351125125e0fd825685b30b64141c615059e0a0a14ec49f092e04e4236426186d6168c0fd82608217042c103810b0c160a7431e8670903b234446286b311990a76085810504ee0b7c305829d03a22072411c5e50ce1207644c88930d4e222a085c10502161eae30e82eb1d0d18961b585b282170414085875505ca249c312866e8eab244449386b311bd18c615d82ad044d042e082810b0c7a18c4015801d0ce219dc303857903da088c09f80890941042e08286e10132395c3aa810b0ced1b863d58e388cdf2444353892a8c63182404c8e57020a1b8440e863d0cde18c44938579112518c630f8630903b041440e8e39103f1874318c2eb0c61207608282e50eaa200e30e86308eab0b941fa83f10132245446888bf109224bc18b838906be217427984d9028634d23a8c13501f11b8630486710cee18f4085c10b0d4e1b82395c2e50c4b0d841c442d9916e1acc457410b922215e44454105820a1d443d5810b10e6237448882630eaa228a136c60b0541042e08286b30ea209b431287ab0216122446c84c11081042e43582d90c7a187c30a83f507e2236c0cc884110a613bc26a810b0d320d141b3836b118a2274138814303e605e60bc82a91c761caa3d5c7ab10051d460cf826c8ce705b467e462584da04140cf819a8a070d9c165428784de0a1a1a7c61f0c7a1a52176c27706660b74305829e8597026413c8649061909b608280950056007413688731056222c16c850310620bb40cd882506c21d5445181f30596090411d83890aea0b740f542cb922e17c40cd8615061e0cc419582cb108a233413780e7069e383c14342ed9116140c4158873005600a400e863d122215e4339866d05da181c45b884501f207ac48780e70376208a281c82912321eac281891084db041435686a7106e1894136882711320cd4370462590fa218443c8503866a15e433b426d906e0d8408286ad0c2a026416c8503112e209441a8755115607cc312875104da048c38986e70eae0aa41a788d304f20cac182426d813209b413782710596234c19883048ea3025c04a807700f223bc21e80c68c4b0424083890b0a72217a281c8370056007431e850311220cd43a886770ce2) (ReplayFast.packedGroup 6 0x243e0658148921b03540a948d58066028a45dc4af0ead22de02e80ac8267049c09982c49163107c1d741b983721b4243dc05d015d21a621080710171215e06a80fa9093027c00080ae90331534409c247045d20363248367060d202e0b9877d001a02b2404c02d01f120162a3824f0b2d02ce00780b28fff02bc007822c8ffb026472c47fb812e21a2373c08d0dcd1fe604688488fef105472146d7807e1b5a3abc03b0ead01a61c580688feb109c46a47f1884622da3f3c42310ad1f46213887a8f9b108c45d477d81221df23c9c41d1c8108ae049822a8463024c118453b8c3214ea29ec6190a790e561c58394845f024c1174627812638521ccc38b07310e4e1c58392872f0e2c1cb46158c2a189a314c6150c5111ce30d84728d07185c34146818c2e1a020a5c091029505260488148828f02440a3414581220512058c08f01610a161378284851309bc14440ab811e02aa059c08f016502b604780ac8143023405040a3811a028a3bcc27911611cb63bc872c8e3b1de438e476d900a1e4a385c8050e151b7e3b686de8e871db43a147398eda1ce2393c76d0e4d1c1e3b687068eb7202c3ad46d390161b4a399c80b0e651ec63e687b08f171f343c547c18fe21f423c4c7f10f111eee40687f48db3203436c41ab902606aa068c81301a11ca640987288f531f0440c476b8f821daa36ac7ff0da91e3e404878e8e5f202439746d190121b423d3c8090fcd1e5e40487ba8ba31ff42e847958ff617423c9c7f70ba11e463fc85d0888b1ea4222478f8f4e11121f1c79507c51d763c983e28eb71e441f147598f2e0f8a397c78f07c50aa63ae82a88e171d6c15447098eb20aa20d5c72f0355034638480d08db31c2c06840198db20062369c6d300311b7e36f80188db71b6c00c46d58daa0062368c6d10031242e02683a29083025442049098c3e3972395c6bb0e55241e3108e3682ab02640aa4151813205420abc09902ad056604c8158920b025c6fc40b9812e02e234ac61f0d290c3613c830c861709e4185469d8c3e1a7234bc61f0d2d054e04c8152814f0254053469b8c3e1a6a06fc27d01bd0a7e13b829e90a718846fa45438c42150a0d9c27b036517862f088528fd71af43d541058d3e04123dfc7eb0f7d1d5e046815b01961d5c0514903858a04cc14780f89203107c1fc48ff883a0b223f6c7c10fd923f633e859680d300fc28d86d680cf019c03482c491f7151c2cb48f98a2a15aa3efc7df0acd1bbe3b686ee91ef00ec01e8cdc91eb36d427e8db291e70f5c478c65b099507be15485d11c261d620f3c1ef0042079a477c6dd0e491d8615487790ec11c86405872091db00b407f48eb87f60e82474c6eb0de7202c37948e783aa088a472c0590745238e0b2816b18c1226e04c889a861309e418447b58f6a1fac3c048e182da059460448df8c8e1a6246ec65b0ad1236e717826a813b00cc04e48d99a2e117c6e848d78cee090451148d58d1609542da489f87b20f5c32d889e8e9b1db43a648d3888e17b244fc89f0ad11fd63fa85d091a3013c06a8100919f35241798d9a919b009c0f448cb804e0792464c4c9114b1ecc3ce47dd8fba202c3ce470d8d9622942da408390161c32040c08300020202463c0ef0e1f1ffc387471f8e3e20243bd430784f20c1a462c3f91187157c2ae85ec9183121c36448bf809a0f4c1d148bd823603ea45dc69309e522e62eb85e30ce922de2df88b58d1216d2459c24112c522c63218306915f13ec26548ad84fe070a455c2e5071122a671687da914b09141b8826891471f8419287698fd61da237dc76d0df522863a382688e7b1cf440487448f67202c3d9489f8fc2389c265489d8066223a44dc0d5096a054a44cc033013d225e21a826b11231d2c3d1488f87b20f6a444c3e707ca216e311861f09d9214e15b85eb0a85027604e86f10de62024405871f0dd60514006807e88570f94447439d873a102c215840d081e13fc42d88531111223e1e28e4090a737ac1f383e510a5222620183e707ca2fb46658cc308f60f1427784ed075a060c2cf8c8102c6264a42ac03300fd1c8e24481a08ccf1fac391439d8cce0e7423d839d081a103c1f383e509de13b4344885508062fac1e28071075d2156206840f10a921ee0c588578d1213ca333c39d10ae21ea330c6610cce17b243fc06b078e0ec243ec2570b7121ee04d840d081e10a41f383e5080e11ec1e284ed075a0ebc30f86890d1a0814038807315ae0b140a088798c5e127a42fc20304b10f6e437809e873b215c205842b081a103c1ed83d907ae10a442f839d00e232f243bc13510d711a407d47e38cb61f8a432c13508d2035402b80fa8fc705b42b48dfd01410e7620183e5078a0ebc1d8862308f211fc4328455073a121c234846710d614fc2a088730bda1a1443a86c90c9e19843f18e49197e13342b487b7908a1eda3f1c0bd0fc521d61bf8387058921ce1f5887184fa09ec01747e38c9e1f8a437cdfd0ad11f8e6f38c510ad21f843f187eb0f821ed437c84cd013e05a40198b7a90d731546f68d13007605a404e86fb0eda1ee4266864f0cb636dc1c285c50d9d219e10981bc90cb37a41f283c5075e11fc23c86230762100c29f8541166a0fac433886b0c5e18ac43282c50bda0dfc43786cb0cc20904505486f997e0fa41f386bd0c9a0bfc65082410cb6))) (q (q (ReplayFast.packedGroup 6 0x3e1e1238d5a9f0b19f4272486f90de028a7c1c4b5030613ba7c0c91101de0c642664f7f8cb61332706c4ab1c193df61dc8e789ef71ed42664f7987ce058c7478d269eef20ac2194f75851a03e27b9c3e7121a03540ab836500922c1c581813101f23dcc033828d02da35827b9c3e7121a05fc64681831af2104c02480d502ae0bc40b78099005e068c6ad824701621bfc7b8c73f04553dbe2a682309edb00fc792456387ce158c6b483fb080635cc60e842f0f3a1bcc48f8ce5121a24a4693456387ce0e2c2b18d27121a33947458e79183a1dfc1ff879f085e35ca2b1c38b012212ac7b6879d085e35cc1ff83fd183a35fc0b1803f1ec61bc437a86f70e5e1dfc71383970ac6132a7b6c4ab01220e2c379875b1ec630742028f6b9afe3da62a68d5a9ecf0e2c1f384f909fe35e46c184310f3a1e6c37987210ec6381473c8ce51ed224343f38d271b0202442558f630e5e30742a38f669ed305bc0c58183191a349c05684ab000200341ca84c102893d9e2028d7e9ecb20cc1ca4f6382c63d8601f80a29a3f0e2c01f845f02d2028c37886f50dee1cbc3bf8e271a3e0e627afc3cd0116123c1d74121851220bc090458f840e07922c3c58707d2163a7aec2030a853d6e25a81549eb3041c091463f8c7e19041fc4f578a6614bc767c057078a3b3a340c3570d013d5600d802703d93d4e124822e9ea31a947a7c34d06f10d2e1a583789e9b0fec485477381d2047a30ac6af05aa18543b9837887270e4c1c585630e5d3d2e1ec879f08613d2620784311e5a02ba7a3c5570b153d1631e86989e870ff421f48af894a22ba7a0c42307f13cfe01e809e9e7b13e4216469d86da1a72779cef312193cee1f985889e73013c0534f379e5610ba097c141025e0b12707c4231c1d3cd66fc86e89e67389c2634f3183062432751c4b51d453cbe6fc879a9e5b1c1c3d247398e721f92795c6ef0f491b6636986d90e113ca634484f0838306940e04f278066159c6fecdfd013d3c96415809e9e4712ac3ad4e5f8316397a790ce050e893c7e1238e051c5a386c78ec00f1ded3c6e012808a9e33077c07e4f1780ba206412386dd0e0a02aa78ac5570b69226e0c8889a816f0fb405b890c9e27034c1624f11872e1e0c3c287370dde0704787c00f00fd3c3628a8f0b8c9e1632784c5151bed3c162a38f051dcd388671081c09e0f12cc2588eec9e0b21143ac4f03808a146c1cc4f018ac61d6a77fc54d0e5d3bf623f83ae917b00e41ca807d08aa22f277dc54d0eb5143e234850e918b107c4624ef9849e02c277bc54d04593bd603583cd0f25386e20a8e1a8f970b3c30a47958f961e52779c36502ad39e60218e789de301d42a183ac9ddf12e425b8eed8a3e14942f64eeb8b2a3ba63f687048a1f0f141d042018402143c0d94ee78a363b962a385669dc710443974ee185c20a7a76fc25304aa0b1276ec0d502ad3b6e0e7802e9db311fc1624ed78aa608b276ac06d00de0b12769c05907ce12e425b891b074d3b4602b8ecf880211a41d04ecd819203b2667c02703d5230e4618cce9d9737fc0584ec980aa39b2733c0491ccd3b1e09482c49d8b01d41624ec3819603b2760c365060d3afe23b84529d7b02b470380a29d77155c667c099199d3ae602e807c9c133aac05146d589f6131a17bc247034a38220f7c2f505ee07ba071c1a5037a038c36a4eb7880a08dc02880a69d6b155c4804eb38cde24620dcc1b901dd3ac6209817301613abe04c80d501f2071c0174ead81f2184407d4eab8cde0e5a754c55b0ab217b2753c0f901f618447364ea58b160fe432784a309993a8e0c181529d43032c0ad877c924f154c0d28926915b11541c888ad01f93a7e046855311321bec3cc4103820606f274ec40107f13a6e209887a90d7015c4354e9788023a5a74cc02d03d13a5e29488e4820709fc07ec103003e03f274ac213113223a442a4e9382fe02e2748c4b70bd93a3e0bf890c9d1b01540f4802d01f537d60ad8df49d1705a422f86e69d131bcc44c487780ae21da743c3a307420fe428f8525089212cc2f64e8588be03b2741c6650bd91ffe37c86f10dba38143ff4e8188020f1c294890a9cfb382c3134e7988be0e5273ac6f1014539ce02c8529074d39c672c839e9cdf18f434e436786ce192434e4e6b8a16150a734c51d0f821e42220c6b70ce10aa622082a89cc711a41d3492b882a24aa72fc42509e539762ad85591cb3118c23385ec9c9312ac0a4412d827a04b2721c7851c831bec0514e3b88fe046271cc04d08d2332a71bc6090ce138661db83b099bb33747064e17800e08b270ac5151c270f146fb4e0f8d1213b236dc8450db53836065815f0289044e0878113005d37e670280ac9beb032c0a24db78c1a11b269ac6530ad5347e2b184cc99bb1c7c48c4cd1834a08b2667c4231c2d3336306852e99970f4c1d04ca18082070c077851508aa0e9a640c06b005d2fc6329856897db11ec1d64ae5848e283437f80ae941b1cfc047854d048e1d6c00b822c93270b847364931848e386440c492f823603b2496c22d0e861e62495c05d1c3524a60b180a08fa71eec3e9492784a208b2492c4a50f31248e0d6802e828f12ac0a349218ca6133248fc1690076028a48ec057074d246e291852b0bd9246622f8398922f180448ac50b0a5d1b9637285d09207015448149118956) (ReplayFast.packedGroup 6 0x3cde02e840f1e6e01f27e3c139094103fe016802101fd23b602a88ed03d93f161db8e089f871e84217482d905a028a7e0c07108420eba7dfc3b9085d333e00d8cce9f7b10342184ec182ae3b040a94fbb805a07aa7dcc04d074d3ede207842e9f27003c0de4f8b82e622da79acc8d1956146c66249ef923601641d3431793de0c5c4ab831112b50c5e4f78313062e27c24fec05d1e6a01fa4fcc0cb00763e4c0a449ef92b227bc18e89f893ef3e2c50389f7062227f27c5cf8b13f20c644f84f8b862a0c7c4f740f781ee3e2a7dac3b9007201f27d9c75715bd3ec620780ae9f5f2a841dc8b209f5b1e6c2184fab8f3610ca405ce031c0a104c4054fa98de61e742184fa78b763d1a7d2c21316f9382601f8e089f4704440174f9f87920b227cec53f07693e4e33386f701453e2e30882a09487307428d8c58930f017405547c5901e1f12190c321062e290a4bcc9ad12f20c644c34f79906610c24c2c977130a0c644d34f7387e60f9c2dd85848f9717d43e54f6b807e1ddc1ca4f6987e60fb4789c6210c3e16ba766c0371bf3017403f48f380e60ec23b6cb1b15ee2b4c59a876d15c51f9e02a80f88f93034c07c46d787161b5a3b6c0cb02ba19467588e010ef9158e02a80fd01f609dc789442b80ce022a1c9c3a909410b2620d85bf087d033e0678d6907f635cc16484f91af20e4c646807108550e4e0678d69080630741c98ce5123e0fec6b982c9073a158c6c084f91af21be43f686f1080235fc1f383e51f3a13cc33c88048ac7033c6b483fb1ae60b2427c8d7909fe360c1ce8403183a0e4c672891f0de20f9c3f387d11f3a3232164c0cf1ad2100c60e839319ca247c379879d0dee389c16484011afe0fec6b983e70ac6132c3298d831f1610ca2b1c0cf1ad2100c60e839319ca247c379879d07f635cc1eb843287270b240678d69080235fc2b18d2709560e4c3b68d610ca21bdc71388f30996194c3e44df58a8e103439748f38eda35841c980cf1ad20fec6b984ff0f93360c09a84d68edb0e4c0678d690ac6349c25582c90806307404684011afe0fec6b983e70cb6028437b8e27099613fc27c8d831af21f9c6c085470fc50e4e0678d6907f635cc3b685631a4e0e4c328476d881e102c646818b1af1194616480cf1ad2100c0508c1c872705bc0678d6909560b241fd8d730de21bcc7028e030f3a051400680ad191a062c1c98d788ac70b240678d69080630741fd8d7307ce243405081831ed61bcc6bc879d072713e421942c9819e35a42018c1d07ce05a40b18ce51a4e3dcc4868b9902de3dac0bf8033191a027c02e8df90de109b60b7846f09cd033e7b486f71c4e1bd43bf86f11c060e4c6b983ff183a00fc1fe8d7f160a2c042b183d71d9a349c0b182c9028a033c13683990992133428b85190ca619443b687c91ae614042098fa0887303145cc426d872635cc1ff8c1d07fa35fc7b486f11c061bd4387877f0dee389c2b18ecd1a4e09b4672813508aa03f41c98d7307fe30741fe8d7f1ed21bc470186f50e1e1dfc37b8e270ac63b34693826d19ca04d422a816307ae0b240a2800d1c0a0fa421c80bf0942323470d8207082602ac6c08d79048a1fc2164c3931ae60ffc60e83fd1afe3da43788e030dea1c3c3bf86f71c4e158c7668d2704da33940b183d702de04d416484cb11e6194c6b08d8309af0e140d042c982de0f9c1f284d7059235e2136c16307ae00fc22f8919019637d47b384cd0a3203bc07684d70ca6196c166828504da1402766c56307ae3da437b8e270dea1c3c1c98d7307fe307401f83fd1afe0f9c7bc8f6b121a339422f84cd0ca6196c6c18d61070a06840a9811b1d993dae0bf8f6a9ef30ffc60e83e702d233944868f791ed7060c64684131af13da61c98d7307fe3da22b1c3931ae60ffc60e803f0ac61bc404f4563872635cc1ff8c1d011a158c6bc84a507161cbc1fe8f6a8ac70e4c6b983ff183a0e2c2b18e8b19ca3e4c3788f9f1f4302fc6464f9f87fe30741f383e51f3a0b227c9c3931ae60ffc7c98c1c9f3b380c702816f030602b4693800d1137058c25581448ac70edc1c98d7307fe30741f383e508f61e4c277805b00e205bc0c18c8d015a349c37f86f31ec50e4e44d85630726339422f889b094a13e47b38c1d08661e743b18e7907723e260608b989ecf05a448f8e290991226e1c98ce50716103c64680bd173202ec1dc8e8b1839210e3b18e7887270e4c1dc8b991dea35e420584a509f2226c0608c1d1086058c7b98d2691370e4c1dc8b991dea35e427c84a5076e01ac1f283af08de102c3de84e302de0f9c05e890d191a05cc69343938726226c3ce8f6691370e4c2058d79081e323444d8d270de63d8c05d8c1c9ecf0f9c21a840d1b02102c6bc840f191a13fc3e88d8287270e4c2b1c5631af10e4e7c48f67094a1e743cd86f307263da660e8f01807e027a1c9c8430ec61ecc1c58405009e35fc1c984c708aa04d407d80d51a4e02447b4875a872713141ca80030725210e3d986f3071e0e2c7b084cb183a10146bf85311342210c7804f9b88fe37ea2b1c5631f330ee47ca4f97894a102c3ad4efb81263bea2b1cf890f3638147b3856302de062c64680ad00ba3e5677a8b989f270f9c7b18f311a4d3e4627e8f8f9e4a10ca7c5c40b081a35e47c58d809f1b121c1d74f8b88f6383a7c4cf67085d)) (q (ReplayFast.packedGroup 6 0x9d41388273007e0e2c0468ad90eaa2bc40bf8b09013e382c37c86f10aa61b74368909516612b6657590970eaa1e9456c509782fe2ba43d28ada95d309d41388273007e0e2c046809f1c161be437885530dba1b4457490958456016c122890495d742545418055052607b401681350fcd2a0e3aa8aeb1e7e1be439b8867017a2a0a84ac27504e209cc01f838b011a05fc7478f3107da3c0437c86f10de61b74368879d00b63fc405c8b0d048a08aa705c27104e600fc705809ea1270f9c848c3f30b19423e1db8792a11b1e747f8432784e209bc01f816d064d422e71388aea1133ddc051508788f217b2842c28b03cd420e1f283ef0b1939b63078e6ca10317542f1853295d31e9457441158c460454162507f8cd23d1247ec41111f941f61cb8ad190663cf2463c8c715a1402614981e69c4301147104121859a048266ec04319b9006604680189093103c4244ecb84a23b2a7ffc1631ffd0b5635782d49ebf01ac7af49f982b627e23f1c08d0fc5219e01b886684bb0b3c12e4e8b895640221efc01707bd17ce2f986288f1f0e2c74540d184ea03420d5c27303550e361c6878e888b0e34222491980862462800c04b20011a0e1a686829f3b107c7ce4ebf89623afa287c0570a1d24460af89108fbf1f7c1cb507b884a06541b580b89f9b014c7e64fc988063f2207bc2e101ed41e6300881e96230fbc2c548c7918e2c4283bd077086141d62a990749c17382c118507790660e5a805c6f90aa6402a83ac27104e608c2463c03f118e382c04f425f86ba097a839c4a509c5399e03583cd1cce012404c80d5005e07e47244f8589f63e12834c05520d13abe0c0865d06b60682724c04901aa04c404580f905be3abc110475582c63d8c3aa827504e23922312c6250b5d006613a827304de00ec0b4801901dd41c62858852a0df09d4137803b02d203ba7bac1331ee941b61e68e668f4b00fc13a826f123e117c3d2500580aa4012759c03f1d66247a835c4ff086541a614985ad20cf04cc3f348c784e209cc123822a8f4b05a446386f48dcf0e2c37346df881e0e2c047827504e601741dc803908621b7c3d250658b82162a00cc7110031210602988409e9b0f447a6486784e609bc433506385fa06040a85061894a3d9a82fc7b90df6247a82ec24f1c69416e0358e7aa0b3105c1d75057883a0fe282ac79b1c0a1e7439f82471e3b3c747fd48e991d20202829c0f1005d3cf62058f3c917b035445e505187ae10ba827c2490382099c39a8748a09b01c47e74e6380ae398a798c4b51e61412e25284cc9f8713242058e271f8539ce2008e72999701346654e219c420e5a824c21300ba00dc374807ea08f39e408f492388f61262375c41301591ba63748e050dd61cfc17b45b7894a3b8a2d8c5b707de16c212ed04704ba1f2a371c405014d197606a81508b5b01d4491439b873611b22d3c5a70b5a0fe2112c077044917c60b48cda8697041c16986e30695140e16c874e85ab0b542f883150c6e0de4281865ca08f17d414250458c1639b236dc54d034a1b6c2b3504386d61a6a341c6a50c6b18d4341504186c616d281fc8451cc140f67168e03045e08ac1f0801302913b2e20a8ecb124d406620a9018a0773cb4758466f807e027c3378f028c2b17c430a50398cc21b2281bc36b1e893ffe2558fff0eaa0282385c06100c61c2a81ac2e3053d1da617186051cd90c9e05183270ed21bda39dc80f0e7540ce1238ffb0162003c0a1822aa06300440574e2f84d638bc050502f89560bcc80488ef1ea51ad61bb86570d690b4613382d104d140b60b680a0a05706943135029842609aa0a2c4ff1fed033606681070289409e038802ea04b11fc2a082c4a04724ac127901e9f5b3fec7028fac9f17104c7c55021848e3fec80fcf2104cd406e028901aa03b091c133501b8466029a192c37706493d4e2a98f5281c7024c0714ff580e21e8c7fa87ed07c2164a5f6c41d17d9406680c80ae914b229426548cd8036233280cc7050fda165a80bc0271c9a0ec280ac6ab0b2d404e2ca87ef8e861fba808c4170796403e03583b0a01b103c02e84311e5601fa718c24f0e4b38c405043258cae0c921efc3dd002a0f7c80482f30e4a402e36e8230a0130bcc0b28148a00f03640be815285370b7c14d500585260792801c3850685400610d81ad03c93ffe0b181449ffb38a40504ffb848e02ba7fcc5270a4217b27fbcf77123d3fd621087a30f361fb43cb84e509c205bc23780b9076a091429b85989fe7062c23d80b9076a13c412285370cf216627f8c4f9081610ca1cec431073a10d27f7c3850b913fb6206840b1b993cee1f38f3a9fd701341d24fe983ea3f927f3c1ad12053f96282853a9fc70cd433b4fe1884e01c429f83b091cb1034219481587f623923acc5470aa239a2333c8150d050f8e048854d05e60f8c3ac86670dba05240098f6e9fbf153421987dd0acd3f7601c83b907293f6e01f83949fb30e543da84c69faf175c2364fd5920e0e7a7e9c3fb07860e827e8c4cb1c8339043dc4fcf878a1e4a3b9c0710f250a963348586824b0b343b9411d824a0a9408e4ec580e63b12764c0fd01aa18141718ec901f53f3620183a085830b041134fcb90161bc20c8c19102b13ed61dc805d081e1bc437a8e050dda02bc056807f1f6a041c1aa81f305ae1eb27e4c053074d) (ReplayFast.packedGroup 6 0x2f0c37c86dd0e6e2ba403880971652378468481350646091412a82531b2a1534705822f045a35cc0d18055005e034c06a82c51a860bcc6d9838103de0682191c03f013e1bd43bf84211bc242bc6eb813516521bc470186f90e6e01c404b886902de05fc6a184af064635cc02a81ef0a8216b41d883b5019212140a58d9501fa0bcc45143239c423c0c10988ac83df06140c4816f15d2240c0648ffe82e318dc01f90e1013e1be43a5817121561fb42a388450ad2193c0f7824504d20dc42c885c50646375c20888fd0b2e378c33c86ca86470c8c3c741ef81c243b20b8d0ab1bc2438431b803f013e42ac05e8bc301c21be439b8ae9084243b4122825504a636547058d73215e439c0b841a988be12947bf41719bae00fc04f86f90dba153411782f1045a06a40d38013164e2cac59480e10e96211437d86f10716159c2b4826905a21464327831506e236cc2a88d4311760c9c25784dd02e207bc22d84448aa3054419e80d90aa143b6038886921ae439a792cf251b2943ae1ad832d0ef121be0b4865310dd43a625789f8a1cf05bc0bf88ba81cb098c4ad407d81ca01f245dcd091bae22ec6a150e58df21fb457e50e3835e00ba2a8c28b058912b62a884ad0e5d43866ef90ab8c6e42ac1dc803f017a027c379879d076e01c43c990df9fe22f2286ec40d21a9436e4268868a15718dc855803f013e4306379879d086a3dac21884bf111d42ae31b90c1007e42aa860c42100e211f420590c11bcd42ae04f86f30f3a42aa6f6c40b1bd918de05d863699bb12ac66e50d988220c9a86bc425031602e231bc637189143562a38594a1a71edc2b550d19cf21ed486650cf88de05bc83950cd8956117c0af84c8a1970a3c07e50c98fba10b231bc0bb0c6d431e311861f09e1431632d856aa16f09242a981a5125918de31b83b9216d42fe3ad87e8a15f01c48604eff81263bfa3fdc2550ff518de0388c590c6e103462d840b215e1e7421a84ff18a2317485dc18b217542be20583d910421d8c73c88dd15d22b146288bfb186e062c09a90bf215d430e09a8ed68c6f42dc31b8c58957f196c0b284ca8c6f18dc218879d0716129477d8c2c8c6f00e4218879d0ec60e5c28b8fdd0bf21e8c3f6874b0e7e20843cd838b2186316c7f98abf0c6d3fce2108ff2a187314421390c188f6062c27883b50b5602e285fc381034142f643a81a08c6f18dc61547598a9e1d6285dc689217311ec27850b7817a2d4a85ac35d07112b0630e849e957b2b0455e884c8f9f151c2db472d8e5a1f3a58cc29316323c3e01687e69c4300e43a0851b04261e1471086ef1e1d42ce149805101fa040408d802d0102082458c50b186c21a6a75fc4651d7d03fe07f81e4a15f01c4213819508f604ac16290ad8a820ed231bd0750c6d3afe06b8ebe84eb024c13a50ab9f7a37ba84ec091213919561bb8654a15301c423d83b4a14f196c852c5470ad104860838120a1470404372c02d03d9039607286d08c6f151c04982491ea61cbc2b4826905a2165c31b831508861b947a850a19d221e0a84fc51b1d213c1633c85b8826f04dc782509d895637d284dce2d1ded426606c802ea12f09dc13d81eaa12b1a24366500b84ee09ec2ed85eb0a5a07aa7a5c21d04360b12792ce110c4e14540d181e903d60a4c1204f05851e1f9a773c54d19a11f7e3a080450a361dfc7a587de87c712ac0b283e29dc70d8c12c4afd8aa62bf2586c04b043a2c3276dc02d03c93b5e14980fc832b065474cc25510d12ba62108ae89d2321147084e0b8072084c28d81c09a7335cc7738de0979f07046ca48a3852636ca32ac655114615a25c4c38b1e092cc66fa879a963308cc8024b11864e1e6a586c28f03c92c26410874695ff03543f3432781220c9a57ec2490b29019604b8065009621c257dc1e31db52be600f8e9895eb09dc13d81ec95e300fc0b18e410956058c2654aef87ce0fcc2c54ae98c42188c03883b495c305fc0aa4add82da058c69c4adb807e0584179900b01452b6625584a517112a0e73c871f1c19231e27c84ff179d219e22f8ce488fb00fc0c9cf25086104ae036819308fa034c09581188f4b18841da476b834a3b5a3aac793179110be1f28b10864f12bc3974323876e1dca13ac4a50aa63b8a139c4ab094a3502138c4cb099e0f5c1c8842e84df09dc13c8340821f09f413c8156821b043c08687e6816f231c05f827104de00fc04f86f90ed60c9c05b8db30eaa1e940b68af115ba0c8c09a817f06e2068205bc03f04e6027c37c876b0dba09c43aa80b715ea2bfc5778ae1064a189c57d8af90b761fd47288988816f1e9401f838b011a09cc13a809f0de21b4402d86f30f3a1be436e827102fe02f405b8adb150e3cc41dc8ad8864f0c9c11a8a83007e0e2c046827304ea027c37886d100b61be436e873704e205fc05e8867016f08ac5748245016e02e2433cafd10ce2a1a193c8c7017e0c9a57fc75502da2bba57ac5451c162b82193c327164d2bb625c8e90864f0c9c1dc80bd153d0c9e19385150dad2b863aa8aec95b33cf458647778eee0e62546c6fb013d0c9e56c8a8d1b660c9c3aa87a50c9e2bc456e90931d1d2a3656c875515ea1e94570803f1d1e3cc406a83e707e602f42c6864f064e2c6454684f91fe20ee43ce8aeb0de6115409a8f3f01f6015457f4aeb872a20ce419843495b3)))) (q (q (q (ReplayFast.packedGroup 6 0x22727d6c6c3191a103c0618d729f1b1b0c646840f079235ca711c0bf1ae51b0e05f8d730812102c2068d79215e3602144c6c3100503a616680e90511334621785b4967326cc4d786a713452c5e02a829303d915662ac851295af12447c64acd89fe10d217cc63b05f1019e02581e905be3d2c03390989597058c0514111889e044406f46eb80ba1baa55ec03d21552ad61f483e706c20d6c3264ab188aa13d2557c07108420ec254ec04904ee11f613e8e22843f0adc155822708f9056e10f815b16411d4613b827d0ea11f0e7de879d03261cfc3b6c0070c4d056625a827904fa056213dc2b70556089c23e8ac482b71db410f85eb0bb6056c13d8533056e0ad415582b900aa3ebc5529027206509ee15b82ab0f86089c13d47c3960601143e18faf158a064c855809f07b2102c37c86dd153a0914569884316692a766688af71511210e0c588688f8709dc13e804f0ea109ee13d827700aa07aa23ec27b04ee014411b81e482b71db410f847d02b602ec7d787c314fe2ab47de88430f391f0e3e18ad71f5a2c5a3e1cfbd0f3a1e6c3b18e05125639e4566415b82b61f0c5658a77155e20f61dc8fbd1e5a24aa3e1c7c3077240ca3e1caad15123c9453c415b907a0e2c15b82b500e2096443490d702fe1f0c1dc8a7f14ee2ab45448a9d02b62a123e1c7c3013e1bcc3ce84311f7a102c59c47c382fe0e2c15b82b505560ae4565911d156a2af455887c31f7911f63b6847d22660ee456280bb20672c4c5698fad881e01747d6483d8072010c53f447d807e44cc1dc847d21562b4c20f883c95ef084c71a483da15e2cd23b6c76d009220f45718ef508be418459a483d81822b123b6c76d017a2b4a3b6c27704fa388c59e80c10eda2b1441e82b70556088488983b720b520f6060827b04ee08d40f68515158a3acc571476d81522c4c64082471dea02643b6421f967a450c8a6883d015210a40638b13056e02a41558af7036a087c15a825722660174207827904ee091c1098ffb137e274c4e8870504721d2c58d831104c92bde58182b70556089c8a5483da28620f45818e970112452a41ec0c1158a0adc8a6840f0152450c15a8f3f0df21bc436e8e051902026412b8b1315ee091c819883ca29b2b4c8a1902784f609f404b9026a29709ec13b852903d544f615b82ab04f644f28a4c247162505660c18158a287450c0269132a28f09e48a2c27d02fe05428a1d14300ae2b8a8a1cb3d2286014c562473d8e7a099a8a1c3c500b200c404f86f90e6e10048a1839f1606145410981c11625450e00d845520c21e4c59a506189f24182424c79d0f361bcc7028848a2833d2400090aa9e433c84132513f80ba3fea3efc3b90fbd44f613b822703c944ee1f084cc808f02540234871812a014c438513988d23f32023c047190144de3cd88e4a26b01341d05133856e0ad415582b9154920b601d882c990309ec13e8c809303264418c8980a26308e43714adb807e028c56d86f10026380c745512f81f60b84080512d801600446fa512b8a2a11541d2512981aa0c040ab450d8a1a150a809c36d10d1401684e879a9cc714a42008e62901320248024b11809a21c23e1c55316211c9e39387c28ed7154c809876aa24f26ac4a881bb12f5139e2f784e6a24b448c5fa8041182d448e01e803b19bd44863ee8ee48e8319e42764445888a1d0288fc55318592ad655a8ab305894476206840b18a9208e2ec88228fab05b43ea415b8aa6056a88dc98d134e1a944d445e78bba179a88cc31f12cd2b7e7598adea2030a4c19c50a3852601541cb83950a2a11548515059895613321e5c06b079641623c2c0dd02ad1bbe01681528c6f01743bd87851c0a1bbc31b499382c6202a3fec06b079a022c40f84a08f5b105c880414985e6052216bc101132603ea0f9c2d700ba21ec05681f30f5908c63fe815282930f5c1ec8149002608c2720c03f02da390488b427189fe195c13851178cae22ba88ac40d1981444e01f90aa9e4b154c7925111913200fc7da47ad820e0d543d6510f8cae133a886c0d501f1442e099845a906720cc1cb46379d72103c056811b0c6d41b6035906ca2130d842da4f25807e3c92883c30d0675441613b827b03c9440e0ab80dd0bd944061e4843ea1ff12ec1fc50fd944a1aa451050fb87920ec287cd0dd0fda1e8c7de447d881611f287bc18311fd37f66fe856aa117422c37b50f588261cba764cec909413b863078ee0a1e7389c26650f180d60eca552caa515420b122d8c61f0b6143be25284c696632cc47de4021805a008408050ed87c2131a873c0d51205438622a8856a1b3187430f86cca157103c0c94dfd807e37f2812c41f0d9e1b2c317868b1d8a0ebc81283b0a07b3b143c94f7f85e205427b2c4910d9d3c9620a8f1d84a21ffe3ff809e9ceb2bb40ac4e21813e1be437886dd1c0a3c723e9c6390fa534e622a8aff9eca10c2474c779101a1b2a451c135101118de0b781a08b270bcc0b0903d1ce902ae122816f0155154630b86190b25137622f8b8088b70a4c57f4445881a3de2193c40d0325056e0ad90d91ce90c8e10988e91e7d07be179903c82e318dc01f90e1013e1be442281ef0a8e16440b886dd0e961bc4855809b071634e468480550646091413382091e490c8e038886921ae05fc6eb90d91a8507be8708637007e027c85580bd02e2) (ReplayFast.packedGroup 6 0x1a527d0c5c10f593a1e20e8fcf078a3a1c03a850d17d93e662348fc687ab146c1ea4f89871609d27a1c5bd1e853e1e1fe90649c4b025c2138e24838700dc03d41bf8386001c0df4e538baa394a288c5e90bc612ea0d9c1b30bd2178c28890fe8e7336f46a982f31b5106ee0dd8014828f05cc12381468383070439c8e109e73155c2118e9c9e5f10046654ea181aa418c8344df59bea44da700cea11c023e2a416c16910593c8625a90f68e4f383439390729df344844724ef3883210fa68fc08d094a104c68f425584aa2412477c40504723ce20a3c14711de08aa723c60d08da17a47234e6f85be4112732c27705be0b12725c36b1cdd1f2e1a88e648f731adc1a7410b8bea042c3e5478b8f72392c3c58a529d9b01341e3806b01153ae65d98e4384260052402c51b00291ee633c87b88d871aa43614347883a42ba16ac34705a917f620a8804835f14840d7428985ce0a221a9c0d51de503a62fe80e885f30d4c17c4e2b880a3eb2711c03f22452cbe0ad8b2e8db7024c36d41b9808206e2456c04511590276048809c925b024c4964e2188223fd26c1c64507f136063798f3e8ca3032c0af86509aff04d46bcc04f10ad35ce207805d1e5e3efa6b4c547082216523dac037042601fa2acc3970f6a132a0d7c1af0a7e15626b0c2131d99349e2188f2b1d7133961e28e96991b17a42974c1d8c4a095a5ccc5af0c4a237a582c3ef0b09033e02b80ce96030edc3c74a8d882a3be2525c5a1120d21ee22f8f66900f05a4715891e8f73392c3dc878b8d521e2a3dcc6a114a11e2e3578a748d871a843538a4a88731e2c40343d5807e390c1cc41f3a03e02ba053c2471e423fea00ac0a71ae600548a540cf879e2a3200acce51ad200fc04f80a71ae6105c0538d7308721bc40f98e050df221141ea8ce51ad200fc60e8c8d014e35cc00a8d790d86033c43d843f049e36046b085bd059235fc6c184fb0ad642643dc41f3814e35cc5808ce51ad21bd436186f1160a00fc3c786ed1c0a307464680c503e50f566728d69007e307464680a71ae61b0c5808b05076e1e3c69386f10dea381437683d503e72e6402e807f03e63ae2693cce51e0235a2672c0a71ae60f3c6938ce5014e35cc02b8a8d88d223aa3dcc0151af212946b084c7151a1ee2693cc1d191a349c5cc80a71ae600546bc80cf123e05a437886f71c0a389c4958d81059235844578d829ac3029c6b980cf08360b2421f8d830b7a194c6bf4d27814e03146b94c1d814e388a583c5a504061432433c4b92251029e5838d27014e2e6473380a71732219c0608c1c90cf339400a8d7909f21b0c067906102d220b422a8867076e44d46b44b07814e2e6400a8d79019e358460e8b07009a0f4c71c83a119ca11548304b07802a35e46b08c1d02c6029c5cc8d691ec61bc44058b069ac33e24053cd611afe029c3ce86f31c423e1c6464f958a2a3f220d4c16b03513e1e3618fae9c4302ec7104d61814e1e743798d611c43226460e4d61814e1e6c702879d0ec635846b483b900720e5422a8867009e00546bc80bb026a215c6468f8b1a4d3586053879d0f6600546bc84f91f0e38847a98d609f0f0f147e64f538472210203ec03500f9388600a8d79094a115423484c902d6339248ac4fd0865029e00a8ff11af100560538c1d002a35fc36180c3017635cc64689152065356e21185b90b661a242e54915818635cc00a83b71f3235a47e68df708ce24545f6490b8a163962053c0a71732242c583c0bd1919242e8a180151afe2c1c6b98e211ad2029c5cc80cf1f0e45041db890b0a2a1be44228e111ab53886361803f1f32064a583c0a7087118de1238e20814f005404d80770c6e35a40538b0382e2031a31bc0a700ee026c82680c6814f22643788e050d8602fc646805d2155005600a8fa121ae005658183f30a8a3d4c6938091014e1bc470186fb0d8612ac3cc8009002a18dc60e889b02de23fa581cf951ad20f1420e80cf160e2c0c7e78e878036008c7434f959ae63e5407080cf083a42ec1fc8097012a323460e803f014e2c045828ef51f6a2e6285dc38b1ea6349c04880a70de61e7437a877f0df61b0c5808b0509461e6477a8b9900723efc7ee83b909fe117422b83971f6a360c3ac8c8d217636027cacd73014e1bd43bf88671fba3e527a9cf53191a356c7988ce50d86033c8a78c1d0076091c3ff85451ee1435e6ad80a70de2381436180c5227e2e627a9cd5b096a029c37c86dd019e2b841788ebb1ea636027b8c4b50132415a053c0a722863072053d0d71ee200c406780a6a1af450c60e82391ac2356c7b8800500021b0c05d914f191a45446934f71a29a18dc60e90d7014518de6b980cf017603046468b99229e349c7b882391082029c6b4804f10ce0ee46728fdd21a218dc27f83851b053dc68a78d2701822e6405d8c8d00ba1b0c6b08d5b048e3fec17991510dfe004c7b851519ff63804745514f81822e6405d8c8d00ba1b0c06781831eb60bc475d8d5b1b023fec6ff8f52a29b027c8a5c0c31839450e86b80a0a23b1d2c13451138de2381449550d782c605a46938f3119c942ae7fd8d5aa133145422a80cf076e0e441cf8d68a0b704d4491503388623ebe82a8d5a9f5b08e47c6c6691f4d1b0e7d68c1d019e1b0c646840f1ae610546c08f8d0592360c204843f018a16f45cc8d7f0ca6)) (q (ReplayFast.packedGroup 6 0x2fc23afc23310810d361a690a48ea7190c33a431d961a00b409b42a79c2e027a08fc0e7063a0a1c3a9875f1cee1dc4153811e8d7f1afc7d651678c221282737c3371cdd45960e8829a851318041444fa99f520282269c19d09a5458e76283b48c37180c7d644758c3611d2014c029003a03e2314c2db0c513b5676a80b882470b34091480180ee088a314c8010c5145860228afea2bf188410182c4a2bb0f2423d879300ea457481e812f05ce127a8aec18d06c213c28adc5af040616d28acc4010a5216228abc4010741453e6058c3708b62fea775c65309fe453a31bc92b049e1054775422d848e18dc003c54d000e00041168dff1ff545561238d8ca2a70c644ab4a2b809a23aa502ca0514552b063118ac08fbb13fc3ee8d34a07740ec7f850038cd20a4c11a900280430a4c01082cea2a3103c7c7514f911e3e3a1edc54d07b51abe5318a650d5e291a8a6c3cd0a7e403a7bbcf771e7d3e462cf86c89e73102c7c84a6d8fd223f2397ce050a8e1cbc0088e1a94d7188c31083ac949b027c7038e1a944f29ac53686af14990ba617482eb093d281e2b7857d07f128165138a070d422812513c6a90d4a289a515ca2b14121abc5144f079e0e3ce28a5c4b71ff10b3e11a8b1682170b3c08546d5894a194c36a5149881e41542184f11877200e478851438c160a7a7c0c0cb0956117c73c877b0f02380c3888e271f0115662c585890c9e14542ac51418cfa23f42cc83e10a6e138423790f0a0a30fec1cf4fc38f021dfc713879f20a2131a772c4a520151f9627c84a51f851bee77287db0fca381437d8e1b0002027a89bc4f91fed44d610990229ef3103c1dc8f788e3f244438f8918a267106425883f8936f11347fc49a9879e3a5a4d2c9a9136e1aac4d249a98d521acc4d451298f6622ba890c4f913c143d6209824f0cfa166270ec3fd1c39439603a854107611dae124876a9e67439404f473d8e7a40aa37ec05d1bf21bf470d47e1894a34d432984fb1e661f823a6c24f0fb61f94422834d0f4e1d343d185fd04d21aac47250d78a9a23723b6c76d013d42be32d8fd0a06b198c2f648b5884616ec45a500b811e43d27d6c2e710053e8e1b088de905f181402a876881d303a441781249f2b12cc27646058c0a40d25a2c60505c60a8208bc1171f452c6e7d6834f0b152a96206906a954311547ca47998a8e10543cc48db84a200f43ff4047808e2aea2f7c4a509f23f422e1ce070dd506460c884a5164910f615b82ab044e402a15cc3c5155d09ee86b80bf2242435c46d82b7056a0aac15c912904f617045a28ad3154a2cf41278415125601740f986ff0e0a42bc37988210e9609a444c8ac50bde014428a8b13220a15ac4988233062a2c6a13dd0d7087a2b4c8948aa12252017446d8b450b861c2c8578b131d2e09ec7928b20a253031486b5121a1ae236c15b82ab0bc24044113470b849e10540f94667877240321a6c40d0a8e1f6c3d385510fca1d34702824f0bfa386c058826905a20d3489684db0e1618e433350ff86ee09a286bc8db1652056c2b085c491b7435c59e90ff11b60adc155822722422a8459480bb15a601742079129215e45240f951298bde2c4c28a91239c2220947fd51218186236a87fc0c111b52d1e2b089c091b7236c5698b47158a2c4c594824702b6103c2a68637000e000411690f79bfe3ec25a3c0c50b7e16f45a38b3ca177091c5444b09848e38445848266968f44cc56288990df2211485d8bf1168d236e46d90d78ac216f44e0c15b1651236e59e80bf017a0aac15b822702e209e413b8aa1158a2c4c59080330a9a0f6c327902700b2015c857823f002a2b8c46d89c105020dc419d8b1aa177153458950af9c8644ca2f7c051212d138e20584fd086617bc271419184f209f425184ab03222bca7d7cacf048e2c2a3eec7dd08650d561aa81070a69276e1dc89da9a4f2ce42698dce99a313a446f4bef8d42299a3bbc03f0eed295e4d18faf135d28561b086989423155c66849e38c8e387a4eecc0502be2fd24d5c04b17dd131626289aa93b7103c693499b94ae266a17cc2f913b6285450e49db898a130c508494b93ba276c26184bf129527764ee89e30982254a4edc9db129928562608a14a15b0fd40174bef84362fba855c16302be30021fbc3eb07ee1632848d08320ca424427949ad82aa044246dc8db013d266e4d6899b097e268217dc35105f518d626c83590c6942668328ef288731ab435189b6877b10e41de4a5f880a161252cc24913d9295e52b84c10986296252bca57098a297a834cdb302d6059466949db93b613144f1506587ca0f9c27948e191c236d247ac8f51b7926e635389b8934f26944d386a11351414e03a841f21593ebe35689b09e3b302c0b28c3697df06b40f4499f882a151c78e416782ce267667e8169186d257e0b48cfa928b2d4c1dc8c489283187430f86c48fab16b42a1416782ce05ac0b28bee82cf059c3ea463b86b60c1a269c4d30c76267426f89a88c77136426a899e89a7250c4a084d312890be64b08967097e257a07ac0f520a507f60fe8fae85b318ec16c880f05f209243405033894a13e443d501f8b4609627fac55f07f13f1e1d683af0a1608142f68e6b0972157c4804eab80723aac44c4fbf881e41542194fb58e7e3bec12480171ded39be0e88e6e9f5f07e40174fad8c8a) (ReplayFast.packedGroup 6 0x26448c87811c4e05ac22f894518a2278c326868718ba202462483fd08320fe24f1c64f140e197c267841918ba26de27f8c48928b30b428a8529187e10245fd8c370ade302c2d384b90ab624643c08e270ef605ac7c491170b82316c62e857f0d0a19322d3c5150a5230fc2048bfb186e15bc6058ac9158a3fe425b8ac90a2a14a461f840917f630dc2b785a7181515be2b7871e901313fc88745c192321e04713816b08be129488b84c90d3a317427c864f1f0e31222d3c3091d8115be1798c2c8adb01541498235101110262948c3f0ade2d4c01c85150b4e102462e85c10b7631244a28c5b081a41da204c56f16a604d402a85a70ada15c42b98575081214a461f80390a2a1a7c4f18455141e26dc1cb4a0f8aea14a461f83b7128a16f42508417202e163e83c858e936f015409a85150a5230fc2b785a70ae62d4c2b685710aea10244f1845510ae302c2558f1d186e195c3bd87811c0a389c26584ff136e31224f1cb5300720e643bd87811c0a389c4f18945136f02fc2de8be70ebb24ac62d44098a5230fc01c805501c20e2c5648ac50a2a0c3c1498341229e03e401480fd012212ac06b84551ff20e64325877f185a0fe4204875d0aa6107c62d45a78a5230fc2b789b70b4d278e61b8657152231447988c0b1e3a41624dbc9951289169e2948c3f0b4e31742b78b53007214544ca8c4909fe20ca4cac3fd0f59119606b846501f5169e2d38c510ade2d4c2948c3f0a2a1e84624890987fa3e823d0c039077241f22d3d00315922b142938ebf1e623aa47fc84b30cbe1a1c32686cb06fe39422b7cef5017a03145f38c51189241b403583cd1cce086c60581730ade0ecc1d7841f1cd515be27c841308de41cc3df87a1086510de7c48c2c861309f406e8ff8843f24242d38669136e01542948515043e34043398fc4843f24242d38669136e01540258051006214a4327851502d20c244f18b01177636bc6e489951b8210dc590801d0ade15f41fc85a70cbe19a410f81e30afe3fe425b844d1cae134c18b49e382d23f145914309921226dc1db805500a214a428a83091e0e3acc59189e29213169c32f866900aa014400e85290ade15f43278515158a2b245fd8c3f186e3fe422f816b0d3a129462891330611169e4db83b700aa014401885290c9e24245628ac917f630fc62e845f1522169c6284909952e24240288055136e0edc2948f070062007400f856f0afa193c28a816902c62b9c66b8ea314422654507843707f124264db83b70a52014402a8a971e0e00742b7857d0c9e14547048b231a02375448f89090dee108471383f90c7e22bc7fc84b11b912a5e4db83b700aa012c018801d0a5215bc2be857f0ae2193c28a8bbb16fa2f541cb816908be1e045488e2717923a9420c8308921314a459080310c9e32ac05186f72226389c6e988af12123722548c4a509f63f624f1c01d0ade15f44f14a218c82452a2d4cd0f09f6341a184c5150a52014402589b7076e0c2400d841d08f616a41da422982d208a24f1d133083218fc7fc49b780aa0144294857d0ae214544db89e2941f34246e08dd702d2117c252869c93c7278c5078c4893c7278c507c417087d278e6848eb31b8126de02a804b00a200c400d85290a2a1e4c32789b7132b26545fd8c3f18a2117c48c83b909f23f0a4cac9e31b92265468049e387723acc1cb8ad11a2126de5a98bbb1d662df2484c21f0ade15c42d48908932b05a42f74909884616ba3dcd05f09991a767bd89188b5318842d3c01d0ade15f420e83f90c7e15662588ff889d312cc7fc43098ac2056c54b425d944228943538a18843f14a428a825d06120edc02584e9043e2a42274c0550096014410f8a771d6629fa184c25d076e18f430f81e300aa012c0288031003a1484294856f0afa15fc30385710a2a3fe42d384e91202128c4db84b708920c247d1871b067219c2184c64f0cd21ae40b38309062e36d42ac8cfb1a6630d45d88e010bde327c05f8db28ab3059c7048c0317e6156466e845f09aa283a274c051069e0d9c33486b9062e36bc2748c368b4f187c4f1905689d319a431e861f00aa014400f869d06ce39d40b38e0884bb078c02a80510a5215fc28a84e904ba19a435c85a906ce0c5c2d345a984ba15f42b082c9138215f431e861f22d23fe212ec4e90c7a187c0f185210ade15f42bf86070ae21a6415a8ff921a60972274c01d003615bc2be85a908460fe427483ae8b5315bc2be801d0c7a187c0258051003616a448482b520f63fe489980c68b531a3435c866900aa014429485710a2a169c47481e30afe0c5a2d3cdaf186e3acc67e425d8c7a187c02a8051003e06d42d387b9069e1a741b3869f0cd21ae473a825c8b4f01540258051003a06d47a18f410d3e19a434586b90d6e169c2d4877907f212dc12e45a7836a45ac2d384b7061209760b38995062e09744ba516b8b66109c0634f418c7a006c7a0836d04aa031a7a1c41b1e85434e00d83b721a62c6c8b4c01d0036107c1d7844d1d69434e1db82bb0d26150c24083b29e833d1400e861f0d2e278c7a0421f80ee087c5628eab16412a5e54b8abb1d562c7a783cae3158a1e3c59049b78c4619044db4e4d9e0e10041d14e339c9a39ac0f54e17882612945724b0d9f9a37dc22a851521a61332385c70b049e0004719477190421ecc27f865321da))) (q (q (ReplayFast.packedGroup 6 0xf401d8ce0980f059460350599c6e41628c7c095018d463601b807aa31708d4580802d162d46260bf865c8f9b03547534701831a1f3203dc2131ff61ba438080e300f5461e27d8c4ea30b203478a5049a0923652869d0d31ff5460e05e8cb4a1031ac42664533a10214ca0d9c4bb036611440175181848e26fa8bfc16f0cb914ce28884bb0bb214ca082c109020a239c7a3517d81ae035425d4c1d983a16ca7a6c63f1e9a19c28bdc0991dde0fe28bcc1b322ef00bc8bac45101bd45ce7218bc28ab3390c5a9431f9c4a0c7c2ac42a598960a9462751719dae36e2714ce2922313b5e09a8ed6a2df05b45d04f1b82c62e2a4d2c13508b521ae1e9846910d6269441f81d91e3545b617f864c8edb1bcc39f876c9e1f118c1d049a588d204e407e467382d219ca167c2cf052604c4787498d934a26328b5c13108b545a611a82a49f2b39643478f94a1df13e48774ed788d23b5a8aec663068541163f28c50957f12ac55f4301860205527ddc01f1f7532862ad90448aab12a42aa4bf999422fe28aaceed073d453e8158c2aa29b100445f42a58b760a928a5c36d04a90576065815d01dd44ee27c8de8a26710a480f508d9f2e42327fac08d0b6e3fd288ec6f30e7e1db46aa51198cb644ec3f1510f89fa4542884c16f121943ee0b69116916b155c45a50f7807a13fc8a84ce79fee339a736c03d22a11f761c2823a8ee313fc219879d0fba1dc428a8e6ca1db13e441850e58152031a86ccfbf1b15434e38282472239433625284f9114a3fc2865c16b0cb6129458650c9a0563242650c04102d60a042b78281194142fe1c28db4a16f363400a90491955417e77d8d8c8ac7432c2b150598f5e03f282bc65b21da23720eec42303b9411625983f8a04b321c63c845b193d402611a9008a03f05c46624f09876e3c2280acc992056331a795cf2b0f6915562aa875a9e37007c78d4e1f884618fc70f4f2b9e5610d270fc4231e26387c1fc42e19af2234417090448b6315142d85011a0562dca791c0911e45401680a82689feb1e6c7f84ff381b63fe2009c24700253f668028fbc9f8b093c7a444af89fa43fc0a5c8910865004e17984af02e63ac437f87210e7e004c0a54fc39c9e12827dbc16b1f47117c26446278f3a1e6c39f8e050c4e003c70d4fa18cae13fc4528fb68027004c1154621954a195c27f88a48997192c18543e3894a13e426543df87be0f8a2d8c64f14bd01fe31085b080fb00dc3ce879b0f3e1d8c3768397072a01fc0db807c9f330d8435c8f44905b13e44164f9186ee09aa7c3cf2b1e7923c60b688f09ef7196c2b4889f21913dc612890f7124d3d362ec84ba9d07197c7414f4189420f4424f473d8492084c39e4e4b8b56392a783c553049242fc47e4ec18c220b7c1504ea582e6104c0b18ebc9ceb184438a48d3813212e446247d5889a113c75a87d487a3183446943cb879640447a683d120e21224766439980720e62736c4551fd518de2a386369c7b0b7c0ec8e6c84bf1ca412f4d8391be360c34c4d338c02119c7f54cfb88aa414266ec3fb079e0b22601cf910d9d2ec61e48fc09647030c61f4b1f8202124c07c49db8a8e1d342b345038072276a17dc1fb0b650a1e143850305f52c0614987e695cf093c81d4adb8c1617b2220c63d0bfe1102568c24f04923252160c2b105812b261b5901e952f0f4c7cc46358d4618d2548c41f229928ae20b90fa8d7f17fc35f43d187a228aa510c41f21c9019e13b806694234364812473580e23fca071c73501c5283e04990b690df00ec437416182c22b6a256c41109590e6e306839a93c70d6c16e8329071127761ae9108845308a44ee49818c1211b22f9c2db0be520260ad8b1e8e9f067405c41f3a2aa07ca394c2af1c791c7e1a0872a8e23374c6c6825119551b4615585db10051a1e0b18d328b83184415145a78c420afc161861f10f915be00981bc8a6b444c04f452d82ba010c7c044098c0e14b218fc425012e07762598ff48397072c0ee802e86131a1436642f5980e057c5fb428593020c4418f898a834f255c88c895a819b03346288529187e0e2c28a840917f624643bd856f185a09d462d855708be1e0471382850efe1e7c3cb84a50b4e08d456481a707ca0f9c1fe85731892102c27c90cd18160c240a9816f02fe139433c8a1122b60b2a142c4a50c9e19a426384fb18b9069e7a385bd1fe23122066c0cd181615bc56485150a5210242d383091d45033606682f108122fec2948c3f0a2a1c7a066c4d10ade0c3c2948c3f08122fec021838b158e2b0c0da8515185a024c4a28c0b0196117c48c871f19ba12ac0af877b0f020bd434e8e030e2203b407780cd059a17dc142874f0e5214d40bd8063034e1b422d3c235187e2fec2ad8663185a169c48c877b0f021c4471385c118a212cc326868718ba2024605894583063d6a404c45f00862b2456280cb219a057c07784ff04fe31248ae833a8b831e5c2ad8f8918b6170432683e709723e9c6058c5d09f643322e0c4a50cf2191c3428c5d09f643346058ae102aa2f9c0b7841309c9169e5fd8c3f05e20c0438f8c0a8adf10245fd8ac90a5230fc56285270a2a30dc48c877b0ade302c04c85a70bca156c25c8809101a30b44a28c511f12170462d8581118925160c190651ee1202628a8529187e10245fd8c370ade302c2d384b90ab6) (ReplayFast.packedGroup 6 0x1ef42c48aef0a2a181c327881b04462bb428586250b6616bc22086b910ce20c41f1486780e23f841298f9d090a123423f82e1058a0a8c17747bd883e155c789805f012a101475a84b50ac2056c13887b50f7a145447388670a7e2bb4307860d11a220c44ecce431b92102c41c803719563634680805d00f5219e20f8c1d14420edc85b88319c863c423dec7b500be107c2ab8f13012a101475a856102b609c452f81b115da182c11191268363107c29f8513036230723dac0bb00bd0f8e2ab8f130ac2056c8bd8aed0a1616cc1228cab081e017405786ff0f660f8c6e446d986da3d1202fc05f00290c8e5768eb485ef32ec4058ddc820732d44058dd680bf017c6248271018e09c402f8103178508560388e928207040c2008ae900be2ca444c86f90dee1cdc7138323042a017c6a18163007a09c411191730aae0bdc36c87b50b76378c27d894c8f6b161428a8bce8db3193c33488af1bc50bde02f8d4304e2088c8b985571b6643ec6f185bb0fea0bdc6ca432380be01c41389173083e3a4c1228e348207017c0818dc085ef0bcc11d8e5113850a461e28401083e155c789809922f63a742c283a3073e006c30483b10a7e2bb210ace4d1bad040e02f8c4900be09c45e1805f020632d479f805d0df21bc436e8e0505ee3652081c27100be45cc5748071083e2ca444c86f90dee1cdc7138103076e3f847e0877308f211fc6eb84a5042a36cc7418de309f621ec6848135115a1ddc26484c70a2a058c3278d4310ce3a4c2f68edf08d60a443168612842b1dcc7e08fe11652141c2f7410391321bd43bf86ed0df21cdc0228fdb06461ed43c784550236003c0818d08824b103c01983b921d9017e00a821500be049436c8271007a13e4205856102b63cfc37988310f3a0edc8358fe11f82141c5ea46d980be04942aa824515ed155627c840b10d205bc36c83b71f8211bc8398d810f7904961388125068e2f22092c05f024a0d1c2aa84ff04e221a40bf82231c8637ac6a585bb0e4f058c4a84125868e0492275c4eb0769049602f81250aab09147218e348a0f11e423f8e82824b09c4434817f0446390c6a58163129902760b184ab0139017e20f856102b609c42ab8215012e2ba46fc919b081613e402f83b707723f847e08aaf187e11bc74e8ed117f60204605872702de21a472182230b422782040c40122f612e4738405fa33637e41388f3d0f3e1bb43ce84f9081600dc72182230f6a0204007800b0022017c7cb8125187e0f144ec4125958e2b0c3b18733072a0e5c22e84570a0e30b42aa81bd0ba21c74092519b842a0d1c628519988de13828cbc4ff1e553e1e0b591169c9b3f3c1e2801b004639326fcc27116a535ce0b2880a8db313e4205803d1061085613880c6841b3e1c6b041b782e613e46b9407d87720e2c01b805d011e13e479e8d730f3a1e7c03e817502ee1d8c3768fdd072e37e422b8215041a06dc36c4271817a09c275ec46f1c830f344584e23879a403a658cef5195122464488ff0900f003475e469d891222c2138c0c104e10aae2078c62836706cc25d844d20a509c603583cd116211e423f8a2115223bd4138869d05562ca474188071892378c6eb8d09094a13ec43d42ab84e20aac6e0469d80d60f34458847908fe2a4413882ab1b6637045948e8318923bd42f7cde31c82375a271c45f0d3909c62b0815b00d60aac27182710bde3bd41e68a911162288423f84791d0632c44038cbd206631b2403cef5100d32c66438ca91962327e79f840b105641aa2f7c4e30ac2056c03585ef079a2a44458847f08f23a0c64f8ef5002a388c79f519582c63f2e7e58f62993f15840ad83cd152201ac458847f08f23a0c77a8e67002a327c22f906121ee37aa8c9d053058917be271856102b601ac15585ee900f41b47338221070220dc130427189c60aac1388807232615840ad806b1dea0f3454888b108fe11e47418ca3197a390466451938556138c1388cab100f15840ad806b100e0f3454888b108fe11e47418ef5002a3c04711c6f121ee354c0b18d53101637aa403c56102b601ac2f7c3cd152222c423f84791d06005487b8dd484e3138c2b0815b00d6201c1388ef5079a2a4473388b108fe11e4741803f194632f43398cc90cae17ba138c56102b601ac77a83cd1522399c458847f08f23a0c01f80150ce6028c37b86f31c4e1e7464f8eb308be41846da82711bd5327e87b8d1a90b305b4844480789c615840ad806b05563bd41e68a911cce22c423f84791d06216464f8ca918d232c427c84a50cae201a42cce23013e1bcc3ce91511fe22162271c56102b601ac1558ef5079a2a44458846f08fe11e4741919317ce302c62e8c51095605cc27151939dea399c61f8be7081e31746288bfb09fe129422f906b0f3a1e8c3cd87b30e961e5c61684c709c2091c35282689d07107c5358a210b7621d47418a109f57103c27e880b1f5523260b784d685570f1c03587930802332c1e3806b116222fc20f8a6b1442155c2448ecd04420ac415582ad05ca45ec0cb81a08f9313e425288c91fe11d9e02683d308c6455a0f7c24705e607ba093c0550526049c3e443258f3a1ecc87741ef82ca0c940f787669f7305b40b18c768c23100415186110a4a3ee23bec1650ef9421611a90848adf117c140856f01dd3ece223846c832306447d98af2a323)) (q (ReplayFast.packedGroup 6 0x2eca04ecd4d013a315a170ca6714c61aa452342d782ca3042148cdb51b7a13f44c641ef80aa1b940f7427180aa16b41628ec508fe04cc08c41ef80aa1f9c7aa810109122c7c1d7419582da05ac600414d88f613da095c12b1c12373c682840b105904ae62b8c4516b200e483e4115822a3b1445840a5877236ba02fc271014a2f0c00a80a50f6a0b5c02f812b2262014c00d814d047202542028eb5083e0edc458844d0f2614cc25d863f2125053602f812b047223bc052827122e6088c04a84051d6a44c425a801f00a61ed46eb906305ae0edc1488a21194e362412b91808257005402f80a516521ed40a68db3032a04ac65a8d951a8607bc6f142d7a09232d20cac14d0f6a02946d98dd7196a36540098d42829b0294138917304461ed40a6805f012a101475a84b5014a36cc0ca827704f20ad415b8faf10e22b3c5858b2504ae016c20980a713a60c444e841958aae107c02f85a7012a10140ca8eb4829b029459480a50f6a017c04a84051d6a12d46eb8db304e245cc111814d006e0a446538d8919fe0174209816b107201ea148c037071632d46ca8d0900ba104c03d414d80be02542028eb5097212d42ab804f22fa05342dd8291083e169c25a819903023ab43e688df15da0abc29f887c8523197418382ad026a1f320f9c485076906ce335858c8363192c18341959dde384a052c01504e2017c0528195036606c471588ef2262006c018908f16fa2f545dd845f09fe2baa0d8c0a5036206ce7a9805e8363017c0ca80a51c5623bc13881b12262006c84781b31956375402e9196836706cc73c877f0f3e3de45668cc8836700dc6368fa50ccd06c6138805f014a065411184050aae025421183f90962077411c88ef0ac2056c57490a90a7e17b433590931b6e390c4a5419584e2017c05281951ea638ac04a84051d6a128c463823911de155c5e48ff10f3a1ecc3b18bbb16fa246422f85151e16131a0cac05f014a3d4c02f80a51c56101411c88ef0aae02ec0ca8e431956103c02e81f2832b00dc1dc82130cce065428a82e0832b16343278cbd18da117c09dc3251e7901f60db807c825716ec1d540a5836211ec8298271014a04ac02f84051d762ecc04a8eb509620774251841f0ac2056c2ab85a703661234097813b076e2fb4491849f0a7e180c2f6413b96d22e2c5ea81651f4104ae0d8904d04e202940d88bb30ac2056c02f8095080a3ad425881dd15d209c420f90a90a7e17b42a081951d761dcc23d83b702562eec5c5852d16f904ae235812b058a18b409d849a836309c405281b10f6a2ecc5b48bc91716004c5d441b18ac2056c02f81b10c1e0a420d8c271014a1ed45d9856102b6017c0d88bbb16d22f2420784f905ae2f54257824717510b5e04a84051d6a155c2dd814d1f4a05ac140845f12ee17044cc41b184e202943da8bb300be06c44638bd506ee09ac3a587a308663fc42078b66841b203482083068363107c2ab85bb1e26088c04a84051d6a12dc2b0815b029a083416b857f0cca06c457642d79ee636dc4a5420d883e155c2dd8f1309723e9c3328aed054614fc31285af060e1ae418b414d883e3c4c02780d5026a3ab47538aed055e14fc60e40a58f6a029420f856102b6155c2d38e4d029a1ed416b820d0b76390c01b83e3077240346518c6d18f6238c7c0420d8aae017c20280951d6a1ed405281dd0ac2056c1d5841f0b4e12c423d8e4320a6083460e85150a7e297c2f68e370bfe126c097848d831a1a4c27842d78f6a029420f856102b6155c2d38e4d00be0b5c30085790919180602786e2891b05343da827105ae16ec7218223006e0f8c1dc900d1946332463d865702ca254a1d5c41f0aae3c4c04a84051d6a12c40ee88b50d1216bc8ad853f04ae17b41ae86650d8e180452f42d780be02542028eb5083e155c78987b5014a12c40ee856102b611ec8298c1d0a7e17b423581b31c86083428a8a5f0bfe04d424d420d9e220f8a0d9c8b505963ca2052c05f014a183c02f8405029a1ed405280531d9e155c2b0815b012a3ad4288841f1c2614940d9807300ea30741d58fcd089212ec32385b5048a095c156835d0c7e3a0c401878b0403332468d8deb0ca2354a0d9c41f0366191c1e285af22b622c4100811722f102963da80a50b761232052c2d7083e155c3da814d00be02542028eb504e2088c2998a5f1e7618fc25d844d20a6307405281b30756390c10689d90772252216bc14d00be02542028eb5083e155c02782d70a66297a16bc63f1e9a12ec8be866508920b5a0d9c41f036505360a6805f0c0e183e42085751c25181e0a685bb0f6a12361f183b9006e084c8068cc9194613fc1bb889687c732ac6ea8daf1b1a103c02e837721a50b86419907709f213fc2078cc2829b017c2b0815b05220f8c1708515029a183c30688d11062181a0a6c7b500be02542028eb5083e155c789856102b60b8425a803704e22bb428586250b5e360c3de857f0d721b8c00d804f1f3a0ec4151848d076e06840b7814d062e36d475c840b13fa328a3dec41f0aae088c60e8e4320a62884242894a85c3017c2b0815b05220f8c20f85571e2602542028eb5096a297c3da81b115da1824170820d841a181e6d7816b1a0108361dc820d02d639e47bc8ca2841b31b41068d1087c7107c2ab8f1300be02542028eb5097212d42b0815b04e2) (ReplayFast.packedGroup 6 0x15840d0817f030a059c1828299012e15ec0e582d5a2ea389214cc96712b2259416a895a83e7031c09085bb04f6017c574809d035e107c232819d1c7e1ca443481e71592168485a857b155e42a40f982e71c4a0edc3098aed02ce0a6437289a688cb025c0d0818b031205fc0b38305021236f447a911b1b0615ec4b0412180be031c0388097013a155c2c2858707ce100409081cb098e18142328a5702ce05fc57089e30341131e30286cf0d8a39d40ce880d135a126a232cdd517aa378c1dc8298862b23d453242999a3637543c78c5c825304a40e9cdd507722f52090c1210aae161420083e700be031c04e81d3033a38fc4348fbb048a42d40a982e702ce295c2f741d3818e06840c5817f02ce0c140e9828591ea268a0e9c28512f504862ab80c70fea161c02f8071012e107c09081c50582074c13e88390c4a1f1c367412180be02740638ae900e21584090819d070e21a47dd89c1106509c64cb8983063225d2090c557018e2ba420f85610d9e06840b780b502fe16cc2a08121032318bc426412182b6064455d4109850a25c44bf831512e5027609a809c81e3031c0cc8e98813b03c4090809d0aee107c2dd87af0c7e017c14c85e50bba09ec4698579021236f416b883a813b03c4090809d04e2017c147827b083e01ac3d289ab2126155c2c682990b7601540d784c703420e2455a8464898f017c147827b083e01ac3d28435053201540d7855706da0c14326846588ca17b221ac0d504610db620f859f1c4509c604e805f04e204821afc83110f909c60e8906c813b031c5748071012e017c090828f01e209ec02a809d01e616b43fd8270813b03c4090835f21263a3c2ab805f15d216ec103828f053209ec02a81af01f6126c74680d301ae11bc10486311c7e399476f85ed1ca2068451088430c9a05bc1db867906da23d404e84c712ca10d435986ad132110d64678958813b231c04e88e109fa18b204ec965013a1ab44b3409d89f202721b6c9610d72238421a840b09cd0d7e5748071012e16ec103805f051e0a6413d81af083e155c2bd81cb1c4a034c06b80f31dbe17b424d8647072616e21a4ca1d13e60c644fd41479bba352465d81471b3504de1a487c91985048602f805506da04c48868557005203c43f3802d03da15ec48084cb0af203f422a8949041204dc05e806b0b76038420f81b50ac2022480788b10b42167c243829106e20d7c09044398872269a090c0771dea20c417b8439128625dc49a89a10bf6048221cc439137226d217bc26b0e8e1d1437982f70ee702843e48c5685231dcc1b7818d05212526836836c826f017c1b68557112e04da372c4ff0dc9238e20f859f19a20ed2275c41f0b3e13aa1b6c05f00aa238c318836c91c7238c2ab805f00aa225c07885bb04f61b8c0f58e3f018e04ce13d886904a604cc0d048e391c6062406348e380be04342ab8055112e03c42dd827b1146394445a81ed03d615ec2bc8e3f0c06207c09a86c388d603f2301c05f04f6043445185bb083e15843b980c7012e062c6c182918d860a4435c84fd11c10a463018290916b00b47f348a380aa026406a85ad21cd063e0c782548d87289c3618a690d4a29223d2c6230f490a461488db2912f107c57485a685ef0bdc6a4487d9b6636d46de8ca31f5634da433c303041920e615781ad057a07aa419ce3b1dbd17be2f78dbc83e701c40f98aae8dcb04a46d945ef9aa636a45ea8dd518ba00e42c9435da2b6095c2da42b58726126a094cc490bde3702078c41f0aae3c4c02f81af056a09dc14c812906d21b9406b80f10bda1a442da835d034120c678e87bd82da058c69b46e580be0ad42ab86e500d601543de906c905b206c62486e71b81206e82286e70fca37223dec1c703a200bc1f585888dcb04a42ab847d883e0da474c80c68253017c15a841f0aae3c4c23e812920d91ae62638db282530a3c13b8ec500aa071c7a581d1025216241f580d3022638ea23ec05f056a0a3c13b80c705f7107c2ab8f1300be09c406982c51dbe15042d94271812e01542d6884d04e10af616082fb044d0ad602f8055035e11f415a82bc88fb017c20f85571e2604dc23e82c10d7236cc02a81af0ac21d4409a910d00521f9c07e84c7004a00b406b8ad71ca207b431286030b06182431f85ec88fb017c02a836c826f015409b821b043a180423e82c48c0301ac300413780aa425c0f5802d035a03e409b8ec68d73017c02a81af0ac2056c35c82bd8dca04c43f3802d01ae07ac04482bc8f6b0dfc85a83611e290af609882bd01f91dfe3c587739b7a0b5c30142bd8aae107c1b482ad057a3c4c741846b0bda098434890b50b691b9615682bb00aa089c1b6c8a303d50da61b683690b691b8e01681ad20cd1ae602f856102b6107c2ab8f1300aa04d488687e701fa3944012802d01a6035c0f58f4b0c4a183e30781a08c5b0b5c6de460f883e2b5c30746259e2622ac1c3887505f737ec17d460f8ac2056c20f85571e26017c0d780c7033a02d40c58f150c1e1b3c30388e10c5a189416bc16d05ad18b63678dbd0c4b13f4357460f8c1239fa303c6cf14ae36f4301c28512fa25cc4bf82d512e11806069847f0252043408c4533989e343c7598dc689ef05b40b58bf6898f05b460343e3a30e311a1d5caed02a50c9676283b714423b64458430792ce454c4ac40a5814a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c60638ae900e2025c02a8afb215a1f9c07886e2825704ac299418589060462094c53303a604aa084c01f1db5033631882e505790296066805f00ca149c063809700e204a45a38195014a181414f8ee115f60ac408880df0896126a052c12900be019406680c7168e06540b38557083e0a6404b8f130a4e06bc052819f021215f45038e1f0d7e18fc0c28f4c8213107c2ab8f1300be149c5778307021236f47d68a5682130674434825300e2107c3e888751b6a11fc1da85ab09a50296094805f00ca03340638b47032a059c2ab841f053216cc04b8f130a5206bc2b08317014a25741a381090afa281c31f8f4d1ff211e4829812f030a06440d04109818e0d1c14280c70212181c0d0862f0916414c4264195812e107c2ab8f130a4e06bc576817f15c2281c8038153101a071400f802d034e181438a878b0d8e06544b141a783ca0bac172878b0d8e06540d38dbc8253155c06385b300be01c4066841f1e2601543a882fb026a0ac4147910d01f203f445a829901ae079417283170c1e36ca066c557083e017c0d780650a4e3c4c2c0856113820b5414c857f03c2077c0e680c7012e01c42d98e25063e00bc22884bb0c8e04a408880df11620ac41db80cd10060e243bf40cd82ce1b2c2698529019a34443c78dc88253031c2ab841f00ca1604712805f039a025c0f08071005e11440d785271e26158429489c105aa0c7c25d86470b6a02d42d7915b0b660a642bf81df03aa0bec09a856308aa2b5c177838705da04a413883a9062a18b42698d270dce315a094c129062b20c452b42ed9b7a23d418a8bef14c50b5604c8322841b13dc6d94195832a36f20e2c20d0c920c0c8ad85e68297456c16585b4822b288408a406580ca052c09f812184f6031c078819915d204820a5c065027e155c20f8f1300ca031c0788b47033204864348253025d042620f80c7033201c443486cb0d9e16ac24783b4813b27ec4f9831114010196084809d083e017c09080650b7615e42bb87eb0296012c10e8089228607b401583e282af07144ce414b8aee16ec20f80c71c7e025c71281a1031605fc7a640658242042420f805f05da0b5410e808900ca052c3da83888297017c025809d043a086c20f85571e26055c0b380991902052a0e2c67302d62fea0abc05f0096027410e914300d6155c0e285891e762bd41f581571cae0c5c77a887c838b017c458809d07ea044442381c487eb1eac2c1841f01320f8e31f8e370941019603580891162107c807805f043a155c03285b31f350b56084812105da1eac04e841f00be155c2b080c70c620b0471f80710ef20f8c0b382d513820af416f83171b7a263c4d786a9068e3d144d943e39c7e05fc0d0431b931e2624188897a814b02946d942ed8242042404e805f035e0c6c025808905da059c02f804b00d622c40d788471902141a176c41f01323204176431b8212197c332841f0aae3c4c090809d00be06bc2b080c70c620b0403887790636059c16a91591e7627043e885ed057a0b7c17283171b6602941f182eb07ed0f8e40d8db285ab025c2c182d503890c6e8a282ec8243042420f805f024216ec2bc857703ce1ebc31f801d005607a2090c05f0bde0482176c5571e26199432f8aed041a440a090c41f0aae3c4c084809d00be06bc2b080c700e216cc3bc812102ce0c6c20085831382079c302860b05da0fd43d7863d07c50fd620f85571e26017c0d7865f212a17b41fa83b7105a0fde23c845509350fd602f81af0a0e22c218dc0c70212107c2ab831b08821afc1f1c5b5064302d40d0431b812e107c31f85571202017c0d78f130b661de40908185068e3d320c2c5610cca27042f6814f889a112424d412182fe2b840a884b70c8209f456d8fba8213048402f809d0212053c0c2806b009645940e3808907ee22c40f9c111005d053e04e81090c0a07cc2dd841f0aae053c73a82dd071242d41b082b5856a16e20a7c10903e609ec20f812100d61e9402f861305be022410d814b86de0682084c1f30b760484035805f1d02027420f80bd0296059c0848371033a184c044872b08e222c4088814f06360714848830710f90c6e40e884a829f08246de84e7060e13cc1fa81c4821302740a581670242017c0f985bb04f6107c03587a5030a0874044821b201e167c0d08305022a04240c68dbd11ea446a0a5c121017a017c0f985bb04f6107c03587a51d0202740c28209043a022410d900f0b42167c1b7814f06e222ac1ad8f5b09ce052c47a84ff07c613dc717427184e20c8451c831b1475052e0a5898509ee09ac3a587a30866102c2078cbc829736cc6da826b0816052a273cdbd04d606544bc82710e8e1bcc273877301420e4462244e79b8e3c04627436f830204520a7c04b029e424c37781ec829f026413d841f00d61e942bd81c51d6a053c06c836f1e950616035805f009606120f9c05f0b0e0484035804b03e6048405e805f0b0e012c03585570b0a21cc1f383eb013a055c273861380be04842f7c04b00d606120abc41f00d61e940258557200e055c7dd8f4b06d2219c0aa4157883e054c0ab85ad059646122d9c41f06d23a62273c1c50112044445844c7931e2544131896e853320348208e5083e707440c2c3cd0115048602f8ce5018e04842dd81f3030a072e16e819d216a21a20c2c09d0c0a031c090805f00e2) (ReplayFast.packedGroup 6 0x3894224812f0935041602f8047168e036c00e82351e8e031c574841f06f60e040ce88690b423b7c23f916281e70b9408b40a59772235461e401d81b6029402f8047046a3e3420f8557003a16242c6827b0cd6198c09581050976177c2269053029e391484288cd076a3adc2d090db018d007602f8047046a036c7c680a5003a145429481850322198c10f84bb08a244c4084829301e5064602f8eb700be011c11a80db014a00740c28f8d0a521454063810905260cec32581910619061606d81058aae2404712918e814b017c0238235035e155c04c8eb5112e12dc25c8b4715da3fe40d9401d80be011c11a80db1f1a107c2ab80a50b12163433586630256007475a84bb089a414c0a78e45119a0ed475b85a1018e0664434401d803a00ac37081e90c623d12052c05f008e08d406d841f0aae0294331821f0ae244f478981051ff23ad4228818500e216cc57d830d0671061602f821f2262031a090d07f06b9029606d805f008e08d47c68f4702423ad42938185014a2814103880306760ab4325830c830b017c094ceb7018d048600e802b0b1e066a084c1090251036e02f8047046a107c2ab80db0cc615f42bb866902420ccc50a81e722b60b941134121808e036c3348577080a155c090847d1e8904ae103881f03cd048602380db0cd6107c2ab85771e26198c02f81af080a2d1c2f685b50afa0f9c11a812b022e2be44668479075e114c24981208257036c2be805f008e107c2ab857722b6421472284050b6a048619080c68213074c6f140f181e20bd40b485a881e313fc0d340db81e20f9c1f5805f008e08d40d7841f0aae036c13d857302420a5414581090652225c09585a30b3e0d840e591631d8a071c0eb8195005d04ae2ab80db00be011c09081090652225c14582950ae609ec20283e7046a06bc20f81170c9a2be446685ed04f6067c063819d10d2061476f410981b616ec023805f046a04ac08441cb8c3e107c4668e5b076a11fc23c82c50d2217b2084c05f008e08d406d85bb0242081c2ab841f04f60a2c08b8a050ae623343d28af901e2100420283e70ac20cfc17880c703220c940e281a7021225820d3d0ab034d07160bf8152834f17c4608419186ca3a62090c0db0ae616ec13d805f008e08d420f855703ce048417281170e361c7a08bc6310582089c6fd81fb0b71042608482a51a92343c8748ddc8213231c08b879d0de6042446a80391889045e1ce8431081634543c78c5682131bcc39080a31822244460040db81e20f9c1f5805f008e08d420f85571e26161c293810904ee0a2c0e781e3022e0ca44ee819f1d8a00bc0c880db142a3eb42f2839b09360656088819d02a906462ab8f1322b619347f982c4822f017c02382350b0e04240f181cf051609dc28a841f0aae3c4c0788401080a0f9c1f581170322036e342868b1ff23b1401780db089e464a0c8c557008e017c11a83e7080a100407885870a2a0424145811702571c6c19f4117883e3c4c8ad85b50d9609dc103878b022e42ac19f853306c60b148038229171e1e846a64129825608a48558c111d66336a084c05f008e08d420f8557168e04240668342822f1b1c08b410980be011c11a8109168e155c090837b07020e14094871b068104a620f8f1322b616bc1628ec502520ea4097819d023104a620f81008243011c02f82350685045e3c58128821b299c53286a5148d04067628efd058903c602f804707d60f9c0788293046a04341a0834306b604042b99009162e0c3416082e5035a179a080c101021b011c02f8293046a107c2be81ee8203107c2ab804700be0a4c11a826f0686033408040f18526015420f80d5121a0d4c2d68b1f021e04345358902814b168c80988de808f011c75b805e80cb01ac1e684a11162111c6db4047814a04fc07880a500d6017c02580650a4e14a428a81af079a22c423c8db7008e141c3fe40478ac2056c0238adf101103d6096841f00d61e94025808b1162072408b8f4a81e3029402f8065024203c4052805f0096019429381af032216ec2ba85730ae203d405e84711dea0d7c18383490d7213fc16b419181e2107c052806b0f4a017c2ab89dd033e04ce30087e720da09f47a540f181e2029402f80650243076483640f1814a017c032852701e216ec2ba85730ae20c74401805f0c02107c03587a504f60c7480082c5035e0b542dd8561026200a41b68eb5079a132c80785a1052103c603280a500be15840789001063a048413c815b062e36ca090c05f0c02107c03587a50aae0b141b48131034103d620f806b0f4a026464082d481e3017c0ea906c814b017c0328527035e155c052827b0ae603c444b82d502ce03d438a85bb0512017c0d785270ae609ec16a85710aea031c0ce80711c4a0c7c12a88e31ca20c1c6de88f5134d03d60788065014a15cc02f852701ea0a7c0e781e30562031c04b807122ee389207ac0f100ca02942b885bb083e031c090846481e302942dd80f100ca15d402f8e3f01e9040608480f281eb031c0cf81cb02121f9a079c05502022c7c3f38a211c8a0794013869c81e3019405285730b7609ec02f841f0aae031c04b807115d2389418f80f1005a034c8be864702660a3c10380f501e63b7c15a413380be0194052827b0ae6031c71280f1035e149c57482d5099615c42ba85bb021218c483c86030265)) (q (ReplayFast.packedGroup 6 0x49620584fd003a04940eb8f7717d5075e00e8c5b008a443a0e7c4fd077201747954125881613f46108c8f024a00fc7fb8b9d211233a40b18e671a51073634f856102b6019400e84ff1fda10cc3ce86f3039a30f479f8d66839b13fc00e869f0ac2056c03281cd1fda10cc3ce86f30f461fb40e7801d0e2223f42a98f3f184d073e88e8c16839b310c65790f71ad9071e2e18898836700746f0419b9b12154c1288927026f1fbc2cb40f189fe2162044c415034a154c128892c810f065c7d640659d6e0192042c4f91985019604280c700ca06cc0788089036604c400e825b1cc6021c73383cd094218b472b8455026e1ce4516408982620222078c065018e03c441181b31d0204fc4c083cd094103c603280c7036619ac740813f079a03c20bcca67137a137c52d4155869e03d617080f50d661aac53940f585c2294c3538a4e810b031c032801d010a43ac0ce819f01ea197435f817920b243ac1a7864102aa13fc41889a282f3067c044c66b0cc60a4c8c5856d160203f429485210112035c0cd829c81e312847d980f0810b019400e834f018e03d4098804b02f2071c836821b011202147248e5705c2097447a84ff1cde1ae418d41c78f5641b20bcc2350cc605e48c540f5818e01940e38e81027e073441180f50112260425041cd803a01941a781c7046a09720e3c065018e06ce02587ab01b505560ce81550d722ce20bcc29322021f9c07e910d061a112c15f8ff8825313ec6ed411782c63362043cde51976366c6278f251b8d019675b8065010e031c0d981c70e520074740806b025242c41b8819f05da03d410482e502f2403c1d788530a1a17a42eb858507260f9c22a846d086a045c16b82f683670734063801d00ca021c21785870e5239ac7114129840e3eb42eb85270b0e071c0e787291c7e150c6678128810f019400e81b304b6031c0eb80f5043608740e881c7003a073c0258e810ac20224043900f10a617a42eb85e30d2a04843fe846d1cce0c2c14841d7836607360e680c683a706c4728809907f1073e0e681c701ea207c1e685d710a6403a0e6c04b03aa036a0e5c69b0d2a0ab42ea8802808f011c74b41c787ca2c120d9c01d085e161c29080c701ea214c7114129876a122c1d840659d6e019411a842f0f4a01ac094406583660dec1c08ec5046a10bc06383cd02420ec40ff8064836708d42c381b303b20d0a0d9c0f5018d06be1f68b98834f390c5e941a3884a214209cc13910d5066e31183d082f30b940bc419787a634ca0cac0991f8d06462089140830f023c39741859c9a3a1a071c04101c5047e166811e830300746ad417d8a9a0a9a0a3c08f0f3101fe16182bf04ae01fa089c113032d01960cf8064827b175c2f18670825b0acc1618226822f20c421c410986fe0e1c09f842a81e304fc24f40679f761f9a032c04b0856022c16e88ca80bf187c32385ed089a112424e4047892239ca011c9dd06b9007600e8ef500be011c00e8065009608d457a89ab083e042410e802306f60482011c05f035e011c00e841f00d61e94032810900ce045c167804b017a08d40608af522d23a0409680f1079a04fc250900f11621154223802308da167c14a866b03da0cec0d182f1140a051c09b820080cf012c11a8af5013204f414a81c715da019c0a7c2fd0302055209ec04b046a2bd40f68343067200b433582fd075605f47a5412d80be00740258065008e08d40848af5083e01ac3d281af011222c4096801d0212017c0258065008e08d408b821d15ea26ac187841f02420d1450d8a010c2a2872096c66b0cc6421a08bc01d00be042410e8047046a01948b4820703e20d0a084c05f003a03d602580db80d60f3473d4065803a3bd402f804701b6107c00e80f500ca017c20f80bd06f6042413d81170436048603587a5079a040208bc37b00be012c11a9105079a0412084c2350aae04842c54105883e01ac3d28a21025a022a032c05f008e08d406d8f8d003a149c20f80f5100601ac3d2804b1d0208d40d783cd027e1ff403288b105262a748ae83d081eb012c10e8f5f043a0a2c1c0813d05dd036e02f801d008e036c025806b10e615f41f3841f0f4a155c1e68a21020222c423c8ff90d2245b206dc01d00be0ab4157804b00d621cc1f5841f0f4a0f3407a40238aae3c4c2c3866b2069007600e805f008e08d40d7855701b604142c4858d04f619ac3318023112e17b2011c41f090212c4277890109da008c275410580be3adc06d801d0aae2d1c08b8109112e017c07987010209042602f841f0aae3c4c084411780be0acc084c31f018d03ce25884e881b7101400e83e701b603cc0634105883e3b1423d84ef09d613b2079ce5f0b46210a06dc05f008e036c2028b47003a22241f38235035e107c2c3866b0cc617b424084ef0316031a06dc05f008e2d1c00e888907ce107c06d86930d1e3fe4240905309de061c1628381008e017c00e8b4701b61a4c444868f1ff21204829841f07ce13bc0c382c505163e0c2be8235220d036e2b983e7083e155c8ad90650b6a397c16540cd883e2884015ca6b0201007602f8eb7003a017c023823501b63e3420f8557168e00ac2c686630666285407981e68057017c0238b47003a08d406d8f8d035e107c2ab85271f5a0414331821f0ae20ccc50a8f1313ba03340f2915b0b5e17b41ae802b0faa) (ReplayFast.packedGroup 6 0xdf406641e1997a103c1168d9c83b3146c4ed41cd849e437202fc63f0d8a191402f83f88367359c1dc8b968337151c12784150df61c2c70d85fd151a0b442ca81f51fd201841ac82a882f3096c51941478e0e051a073c6751c9e14ac1d340a78d4e275c35f89e4814b0074052867d09f6029a052c1b300cb007434f84fd0ac2056c053867d014a007405d80c100ca088c0bc40a5803a011427e80a50d3e0d3c053867b0cfa039c33f86170ac2056c09e81d9017a0194327840b039a066a0ecc69f03b2298c07a819d033e1ca471f89bd1272150c4f0810705b629840fa853d16860aa2073c56102b61a7c33180e70c3a07643b38eed2299039e1878a6301ea0ccc196819d033e268c51f8a45137a24e407382cd0bea0a1a0ecc0470f5605e60d389e0814b13f4022801d08021a7c53280a7014a1a8433c819d14c605e430d8fad091614941cf40a78d3e029a052c69f01490736219879d0de6027c48f803d1d9e33a2052c0a50219066e61c90cd02d63b3c5ff41178336045c5ff419b82d2057c607419184921db4450416180720ee483b41298f461e6c3f687970321049621080710cfa102c27e879b025238843cb82450a6e21a413683b4814f299c858834f014b072c357407b998e202c6a8404580f6375c022807b014a02ec62840a5803a011403d80a7014a36d401f84ff0cae05b407883d71fa102960528045003a01ec05384ff024a36842068f771fee35644d28cf2814f373405d8c3d1b16066c3b6879c814b01ec02280a51b7e350405380bb188d029e0538db5003a376c0b08d92814f02ec623803f1b2600746ed80bb188e058c34f824901461be43a586dd205635c411a89ed208628940538a18814b01ec022801d014a07340ec80bb1b6a238460484ab0c41076605d8c54839b1a7c04d88e101421bcc3ce819b007e37a419388e5077202f4463419b9fda41aa052c07b008a02ec6288045017601ec00e80a5007e04940cd840d039a13fc7bb908902c634920e6c01d024a08d427f840d007e2394844879d02d21bcc3b181cd21460ee405e8ba6839b3d8c66a419b803a3682092c03f013e1be4379874b0fda1e746f4840d0aa6092480288e4814f1aac13440a59b9a34ec55281630f3a1bcc05e80a480f70494053807b008a02ec61d84a5071630a40bac09302e9049603d80a7008a049433e869f003a01c4210819b1d26410c27d8a6683370e2c046827302ea13ec6958163134505d62088f06824b029c03d81251b1104de3b687e8814f011434f801d014e1a6c821818910d104a6210807109fa104433e87a30f3638843f687970a6e23f41da83e1233104962a982490eda29b2053c07b09fa19f4533407b8366011400e840b09fa01ec27e840b014e02ec62d40a79eda10ca03dc0bb188610cc3ce86f3113202f45df4045824a011434f8b2500ca35c400e8ddb00f6311c0608bc10e7a364a03dc125008a00746ed8cb31b7e3c946c94045824a04a4022867d15a21a7c00e807b1b660ddc053904304be294a053ca37216228ba03dc69f003a13ec0f040458252049434f801d166637140328d77003a32e420980451b660ddc0608bc71b32017410980a6808b011400e8cb908260e2c47780c11a1a2f1c02e807b1b3104a609281290cfa10440cd81cd02ea2b4409b8c9482eb0494094819b039a104433e824f02ea30a409bc553026e40aa0e7c4a5141e32520bac24f082219f405b8f3f20ba1be4378821104161d2c3f68e0504d243d42cb8a8d06e61864284853b02ea0aa20e6c69f039a2b3c0328c88839b073460c8f251aad07360328abb1e4a2c2a0cdc129082219f4092869f0ac22024653806503363592094c1250d3e00745998cb9189a01946bb801d1b8a3cfc3788e050df21b7409484a510f634346cc8413034a091c1158eb101620bc48bf8d46824b073c092869f0ac2056c032801d03b2078c645840d20d61e7439f81cc83c7007434f856102b6019409281cf03b20304206906b0f3a1e6c39f8e0512562e5c8158ba683b337346bd8cc109fe103c219879f01821bb45e683b91ac1073e0e7867d09fa049434f856102b6019400e81d903c219f420584fd08661e743d1873f0f521ad48648c8483c3101411c8b1b14cd073e092869f0ac2056c032801d198e13f45a1840b03c2078c21987a30e96073c0f38377095e091c135821301822eb20f3cb1d00fa03045da41cf881613f4219879d0ec61ecc1c5808f11de03040e78b8109ba246484690ef0a2a16c20f1c40b1fe21e6c70280c1177e01747fd8d9083c3023c6b6838b1fe242343ce879b0a8a1ecc3b181e11ac6195c6b9911721de34a40b584551afe33a20f0c405047223bc2c48ce90a2a24620e6d02b192d049634f856102b6019400e81cd024a075c20681e103c62f940f2c4ff1eed078e87b8aa50f3a1cfc8a741e19836322c7928d5883af35ec62a90f71981049627e840b0d3e15840ad8065039a04940eb81e11eee0e2c2528a0f17b907860e6869f0ac2056c032812503b319f420584fd049e10cc3d1879b0e961fb4702879721ea23f45468e1b0c3214241f0817702ea018c270853b0fae1f643d884730b9e0b443b041d78d3e15840ad8065039a04941c581d717b63fd42a98c8283af1a7c2b0815b00ca0734092840b09fa093c21987a30f361fb470288fd1c36154c000910f1825))) (q (q (ReplayFast.packedGroup 6 0x23920bcc24f02f101f60008e1a80a3079c0d48171025a017c0ea8b0300fa331402884f917a200e41dc81b71ef23cdc1ca8d4f1cf2345c08d90e080fb05c403e8b6b1e6a1e8203ec01517a22cec59f807c83ab03040f381a902e204b466284f9094a31640ea887b1cce345a0eacc59232a353a0d4cddf025b095409681e700be3fc43ce84a509f2244c205905e825b095410581d5054e014402f843d03ce3fc43cd8797094a0e2c205879d1df61d8c0d4812d17523df467a412d84660c3c25284f900a2102c070813516320a4c09686310dc607b428a87a1052a2eba0d4c38b1fe21294205879d1df620843d984f91b0e0aa40d48cf485532afc09a905708aa35e469642a784aa079c02f8531100a00547f8879d10421d8c2b584c51e05095602f82551b810a96496800f1c2d051e1c58147125509560f3820b02e20952105c0c103ab0a940ea81710416079c27c826e854b075410581e7081600fc0a041d583aa082c0f3805f054a3fc43cd82a717c2097c61342a79fe21e6c3cb879d09f2102c613873f094a3bec00b8ef7048a0f3408042a583aa082c0f3805f053a01dc20584f9094a3fc47fb8f770f3a1e6c66f8d6f0de61e5c098902d052a357a14ec08d081613e42528ff11fee3e3c3ce800900061bcc77d8df50a8a40b40508163017a0a746818db122d634fa14ec79b0f2e01ac205841f1926212412285b50cf23af427041d59606082c0f3805f053a3fc43ce84a509f2102c0ea8c26853b079c105805f081613e42528ff11f1e1e7400480331df62e8a14cc41f144222c41d8822105d60e4a145c28b030d082e02f81e71b8205c413b8c48815b30ec209822d1b11017e02f80c10159076e4208f191f9102b602f80ad0416079c14c822303b6448214cc3c51f9a115489c875f1b721f240b58d1680bf017c10580ad03ce316425284f9081610cc7bb8ff70f3a1e6c3798797205a36e403b813f052a361476b8d1c852b0e1452389390696047416984e51cee1dd47a7429180ba1bc47028ffb1b49076e7218bd0823f30bc7fb8cf680ff332c45f83c700fe076a056c11f018202b2001c00300124232145c5fd09b62a3208fc0ad023e082c0f38223078a37dc28a828b1c2221143d18ff0851744847218ba8823f02b4105811f03cd0a168628aa120ad047e3af840b078a37dc28a84f908663f7c3ce8821218a361a056c1e70416017c05684f9047e2862056c0ad023d09be5f38fbf1859047e27c804d081610cc3d1874b01b60824133826b027e02f41e384a5023e1e740eac9131df5047e1b88c3315662f74127811f186243343278a10815b013420580db041213e47bb84331f1e1e743d1879b000200ec379874b1c0a0284135837103aa02f4130821f02de02b463141d5827e047e50c893903aa074452e8a3f0bf6047a10fc469043d017e10581e700be0a1413783c516b2308c109840b09f23fc43d1879b0e961e5c13382450202031a137c28500be082c0f3840b04de2e7c4638f76850b017c62e820b00be079c205826f118e10cc7fb879d17061bcc76b902d1b7909be2058033028313e47c741019f82433c434405f83ce082c02f83c50202015c09a846909420e9448b8aaf018d04060a082230201050611185592241040620584f91fee3ddc4f08e4316e1037e0b587c880bf031c02c83c515d210840389027155e017c1f380df020204d423484f520e2241c3a780fd03be09ba06fcaaf1f82037c0a0405f812e0f1402c83a3074214ac02f414188fe409c2108ae9028208541018875050a18bc3e386051dbe38ca142c6cf1c961b320a0c1671165037e7e0847f08f22abc8138421070a0a1406f817f042a135c0a7814122bd0a167e08479155e409c0388ae9012e16b487182850a850a261238d968417082c6ef4101883e0f142878469026a28841f484a10fea18bc0804287a03a365a12ac2551785097e252854d1c2e0044805420b8416097c14381e684ab32d412a8d94850f1d7c6d98403078a143c8658d0880bf2ba4813805e850b1984508425f83ce0a141058de31786312444c86f71c4e1bc470286f90fda21145968b29078a08046d98385050e091474d8cb5155e14dc6b48de104be2842100c16d04010a1e76b80c718921084434821502de22ea12fcfc11fc211e4330420b850a079c1e2820b1bee3f34666850b155e2f0c65a805d0176097a105c28522e6088c1054285850a079a13cc16d04f10a160608c49017a09de65a841304ed09e67fe88f084ef08b46ca42718bb23232137c9cb13da098c501426d943226ec26c8a24843f0f4c10f8a96845708ac5f1405f884201c47e08aaf15ae1224285805f1e81097e65a8e171b29095602e8e168457385c6144229882608b210fc04d19960e941f2891710fd03de07b8ec1011507c611f8a0a83df11843f941e79bce07c40f781e71bad07c60f88de6841708fc4e541f183de375c0f88bc9017632f4207805d1b3a452478491228403431488c8515156107c60f88dd703de37ac6288bc911321be442281e1078a01c42108d9d21ae38447308db50a2a193c1c284f515ae1b3a0f8c1ef044631445e480151c8638d412280c710d205fc3938d4a83df03046eb8de718a202f40f041e79b922f240b883b903ce32f20f4d0d91951079e8a48d9c83b7246c035860d1162234c03584890222076c76641e38706) (ReplayFast.packedGroup 6 0x3ea2090c8750d9102160608084816f172c00e85c8815b1be40cd86f0810b021405680bd1876007413240ad817a3124042801d1dea02dc056804b01b6082478081210de232e40bc8cb282433c0437c874b04ce40745688d98815b3bd41e6806b003a0e2c0568cb9196632243fb81ce815b007401e85c9027e3c043788e051bc223245464085807a171404281711b81021677a80851b86329c0568dbe810b021402580db0412048462441458cc2300c31585ed05fe0cf40e8833e82433c0437c874b02420a1c65b412184ee375a042c03d0b9609ec0458c49010a3702045c06b079a22c4311847f144221d423c841f07622a443308c030c5618bc2f6812104420bfc8368b45067902166d98f010df221146ef8065900a431201ec08b029e00f420088bf0a3e149400e80851d0202f4060804d1dea036c7ab80650552075c1048c51028a093c0f28c8a828b38d40a28ce2811700f40428ef50115053e01e80851dea0112094d0150029047e8c88f3f014605a4670408b814a375a043cabd076e022a03fc0cb059900f6042808703c200f459780c1036a0f1c05e8ef509fe047c5f481e918a610cc3ce879b0f661e5c09480c11dea314c05e8be9009a036c10e83c700d622c4066846f08f241cc0b98c0d0132399c5fe8f871b72053c1f3807e823f3bd427f80bd023e32fc2058ff7027231ba08fc04d01b6082427f840f08661e8c3a5901d023e3e446dc411f81823b5c08f41b59dea13fc02680db041202f410f81b503d22fa421987a30e96407408f41298252317a0daccc5081e39b467340f587ae0f843ff40879bbe00f606080850ca6078409f803d010a1a7c115808701ea1eac76640f587a604fc07a4087817a1a7c04383d314aa04fc49d830f071e01dc53881f114de288c0da81df05062902115c0850d3e235a0f8c3bd0be5065e115801105a903d634f84a108ce19b431e80f504b9021e0438a51032e207c40189e7055e0ab41318257146900f6060803c823b3dec44f83e1114a10b201ec03d03c20f4c05e811d010a3bd43b881e9881e102c5f2403d83c20f4c05e811d010a00f410f81e905561dc201ec03d1dd507a616d891f08aa1be47f588450a2a34d208ec1e107a607c40f0813f010a0e3c03b83bb023a03841c7807703d104763c6871d00ee047411f893683d334246248b2716560f0416d886f0f12118422c85490a961e420f0c0c103c20b5c042826f009607a477a80db1b9602f4104840b09fa32b421987a30e9640746c7426f83c20b5c04281e9188235ac77a8c9f1b9507a60f08c5905ae0784042901f1dea00fc8a884fd1bcd07860f481e1187d04a6127812883d304fc16b81e105ba0c3c04281e904de06d477a80bd1952102c27e8f39086600ec3ce8c690de624a4812426f9dea02f46438c9f195107a60f082d7010a09bc77a80a909fe0a740f4426f881e08b427f8f771aa907860f0817105ae021477a8c5109fa09ba0f0c2d702e2021401f8f391dea078216ec0850d3e19dc16b84ff0ca6299216dc1690ca6247c43786f707c243ca16bc0c12306377c77a808505ae3bd46ca82291bad0b5e61d8c4707161294209865318520b5677f82d38fb6398207acfe301e90b3e63f8c710a5a3292045c24f1e7e38d437882091c0a022c02d8e1a859b12ac488845f099a03bc18c84ab0196383448884cd01da03bc3e582cd0eca12547ac42c187020dec16242bd82c63ffc002880683e70ebc80b81f284cb329c6e2807d1b1108461ba821104c9021677a8084852f0a5c361408581820212159c0cb205d0aa6207911480fb093c20a85530eda1ffc37f807c82f33e2464a408580a204fc0bc804d08020f4c05e8e811c72455c22a82a918ba00746f18ecd041237cc0428d7d20c233aa154c01d07a604fc560804d22ae4534292851f0ece3a042008ecd00d641c41d9900f090e0fbc1f88b110bda197c2c587dd0d9d02162068f7720ba02120bcc17918ba014405e801d1baa37cc6648f251b5105e602882a90566007405e8c5b18a22f9c27c8178856b316c6288be715ce302a154c051003a0aa402882b3017a014400e82b505820b2c15e8dc8859705b44af42c1a0da399c1048dd3057e0af47188ca8857f05b434342bd89f2268a15ac3cd00d604fc00e803f057a0afc20682b51e02055c65e8d110de21bd41278e311d66117c702870f015e0824006808b01de012c0dd42b5807e10340ab82b4857f37a48198d18857b41b4733820900f701ec15e88e11c6232f215ec03f081a20c415ac4f9211101ee01f8add01461bc403d8de8856731246e0801d016e0aa61c286690d9e1b2c315862f06ce0a84081c385027e41b480180bd1cce088441a81a0816f36cc081820d017a00746f080b700ee00fc05186f71c4e1bc4702838b011a375c5958d09196a12b425285b70f1e3e8c22f8e1b151a153c1df84cd001a13543c38659071a1fca081c03f017a399c35c809f0de2040c6a142a1867a0cfc11a82a0854f01ac720413b9e7a1e74410813b08aa23e47e442958a222312001c54d0006027a12ac3c50a1e015c09a8ed708d221dc1f283a50942009448b83b084170edc29b8aae83371d2c3f68e050335079e7df8c26820b3d2c08241d58072199a0dbc17116d104b60ce88e880bf146c8508f02801f448c3ed800f2135014602f812d00a237420d4c92b1e5a)) (q (ReplayFast.packedGroup 6 0x3f3c23d8bed14d6006c03a8e6b0a860e8c2f183e711fe13b40c68697207a04bc43c411f88020f1408f41339d5245ea098ce551f91047e20e8a6b0309044621180db078a29aa085c4f91226423207bcc6d1e6231ea06dc3c51442107c23d8bed091a14fc0978f95124502f620f8403012a0f146fb8fcd14d609c43068ccd009a0a52045c3c51f9e37dc035cbed00ea39aa026c3c51f9a37dc201809517da0774485404998fe007463e4041a11e372201ecef500920f1c035810b008200f405b8385009a036c045801d0cd23a04797914d01ee15d483880bd0675022e01e80b70082022c2e2410b808201241e98ed104a9022e0a2808a817b0d9c46090f0808302f402041098cb60b52025c16d01421be437b88451c4e012a04ec825214d01963f183e104f1012e0b690c522564462020c04907a6013401e827b016e030406d8ef504120194025801d08023a048a68ecf22ae184428a85750ae241c422a90f1090e02740848c39182a2fcc020904f1849042610483d3009a042c08487470e96020c39987a31fe22fe460d409d813a36d48308cfc813b042c08487470de640b2025c06500923bd406083d3027e00f405b8ac104f6171451082a708fe21d408881e9013a012c5ef8db51b723fc482a8c24813b107c43f83d314423bd402680db018204fc10f82430536088431784a11806119c3a98c3702660272088c27b07a604fc5608a21054e11fc43a80c11dea047c0258db51b7204e4120840b094a13e47f88ff7111a1e6c77f8cec8097013406d821d04f60a9c23f83d30096107c43f813f1582288443a8479018201ac09c8241026220fc66584a11c7a072448d83eb0d7a00bc4fb8303022104c62338487053e300c3a98316823f107c43f83d31442030402680db1dea04fc10f82430536088431784a11806119c3a9831711ee36d4205814080cb01240268ef501b603041e9813f007a02dc03b8db300ca0074740914d1d9e455c30885750ae241c410690f1090e042c0ce8967127a255c4998965020e17dc314410b8d920d9c4fb40659b663bd40608065188e312c32d84a517c6104c0cb8c2880cb01241e98db3009a036c104810b02da028437c86f7108a1d2c71382671b660804032410b809200f42e2841f10fe167c13d83d3027e02dc5608a21054e11fc43a804d1dea036c10f822102da047c31786f70d921284713864f08aa412c6eb4109827e2b041b8885d021104160b78f28810b102c154407b99320924663404b80d6107c3d2804b020901961448cb68093030405e803d010a01940248be100f6310c05b824f011e2adc55c813f1dea30f47f884a520761e8c3cd8c050e9638147338e1b151a2fd4008806300c205bc0bb900b095a135c2a78c3502d61f2423084590f760b443844087881e3fc425281870f3501ee042806500922f8400e8c411dea30f427c81e680930214032807b009232bc206814f18d23fdc27c8cb0809301ec03280850092103c77a8dd300fa33bc89b8d8a8093042c03d8065010a00f405b813100923bd4733906d0412021c8018dd3057e38c2043cdd3049e021c690903b1acd042e085807b810a019403d814f18d2247c3798ef50f3a3fc4654414f9dea399c6548c791fe220ac494407b807a019400e8085016e01ec0a78dd1081e08b477a814505960284379879d1fe2362a0a7c40f224a3e3c27c8ef51b9101ee01e808500ca007420380b700f60514120817880f73744098806b0092103c1168ef5079a036c733808b05320afc22a87c91b150196042806500f600745f3838b011e3bd462d8c51223e423203dc03d0b8a019403d8085007a053c05b8bfb08be051477a81570f9231420a7c03d148602dc2988ef50116090c50b813389f2314206bc0ad013d0196042807b00ca035c00e813300963bd406d8209007e3c048a886f909f21d2c80e8d9c81af019401e80b7010a01ec2e2819b01ae05161c2806b083e1e94025827b079a2a44153814501b5035e77a80d7081636d40a78cbe833700f42e28065016e021403d804b04f6066c1c2806b083e0f3454882a701b61e940a2d00f08f211fc0a28f4a8337103c77a80d7807e19cc84484f91b6a053c6f34065810a01ec032801d01ae04ce6638c6d1dea10347fb810389f232f206bcef5007e005479f8e6d0de21bd427c8e050e1e37a46888e1b20ba05a4759845f001a06ec0774065807a171405b8065011709ec04540659e023bd437c86f3108a1e747f88db500ca379a03dc0d700f6007401e80b71fde09847338ef5106e040a06bc0d70217171401e40d780f604c4024803d04f6042c5808293016e009406b838501b60f3420f8a910f4a04cc0a2900e821701ec0988049007a02dc1c281a11cce036c77a83cd106e2884110407b8216007402480851cce036c77a820900f60ad20a7c16d0cb640b40a78e288217042c120803d0b8a02dc203808502f301ac20f87a50262012413d80db079a3bd454882a70436403c23c847f10ea107c3d2827b033611ac56b81790bda300c6da863f09f2222a0cdc4a10d7a0be20bcc41f0f4a11ac56b85ed1806190c31f888511060c4c41d410b848200f42e280b7080e01ac20f87a50d3e04c402480e104f6036c1e682a71442403c14c847f090e21d4110859d18060ab416f81d31c9e18fc4498881110a220c188810a829f00fc6fe888f0722) (ReplayFast.packedGroup 6 0x3ec07e80d305c60b12031cf791fba2cec59f8c5908be4442024c021077200e403f842902e20124636845f02062baa024c021085205c4024807f01f2018c04a8039077204d4027811d05262c044d28b1901fa00b4318845502262bac26b8090823b00e41dc8cbd023a102c69c8856823b32f463d8ca309f2196c0b2811c81f31f7c64588050f41024627c84ff198501fe031802f004210a40b8804900fe0ee4790847b20a6123456a8c7b15a604bc0488c6d21a22a0c27f816f1e523322048c7df002a2b5424680390772158c22a8fdd15d62bfc3c184ff07b2211466488dd1c1e077c651407f885205c4663406380920084214817117ce00e41dc90c1113101260109132805f0584031824f01f20244010842902e200bc03f8591071e021c54d81d9009206cc6da823304b62e9c7df84ff069a130c4aa40638122093c017914921f21864543806281f33c840b0809101f2065e1db81778f262fb402d85371c363ba40e64161804210a40b8802f16d103e60488fbd0f3600bc1c5909d171502460108bd1005f01fc01083b90072103457f8fbd0f3a10a40b8883d012203e41dc8039081a2bfc22a8fbd0f3e1bb43ce87630f3620f422f802f1e420802017c3b9012a013c0f880d51e62234402d912d005e44bc0f98293094606b411840f9877200e42068aff107a03e41c58fd908be318207cc7df077200e42068aff08aa3ef43cf86ed0f3a208441e838b1fb2429c63990b318ed02460b884550716117c63781351af231f479185531935018e127808f081a0e2c7de8fc5166243e43d1800100c61fb483b8aff0bfa146428b8fe508861f4a03fc02108522c0a024c65b0e9a4292010c021085200740b040218092024403f80f9085223bc11c8405004200741c5825b02ee12947f8879d0f361ecc3b18f8916c22dcc805845f1232151478690ee82ef08e40108ba7049206144f5409181f201fc024802108520074048817704b63adc0cb84f9094a3fc43ce879b0f663e245b98fb71741065e1c78db516f606cc5d3845f02d60a04124896d0b8225aa0bbc40d00420e2c218879d0f461e6c3b1874b1c0a39e45ba8a7d16f62d6c54084a5011e093c7e2900b151a12b4000806300c2153c0bb8aff1d6e117422b8b710ba208443b0409180420e3c1c58eb7026a065c0488ba90126154c84681b316ce068c76584a3221102461c5809115b2068c846855316c22b9c5c241a3871e0e2c0d98ba701122d9a0cbc40d08621e740d1873f205645845b08ba708aa093c81d8d79170903e605d804880ff01fc02491310062006c75b88ef081a00843c983b708622bfc3ce845f0e7e40445b8407f8092008405d847b1e42065c1db8bed0f2614dc012801b00b603e420681d31c361bfc38287b301061c843f68afd17422dcc5c2821f008601fa0e9cb6316b62d741598b6081f304d475b80f90ed2127a0cbc40d08621e7439f804901760084214801d1d6e068c0cb901483472d7c3138b9082c300845e9404988520074010804917a5055e7928ba8809300845a98429018e00fc206802100920edc55785371e662ea2024c03f064d00860ab804902c200841dc8429003a074c4778eb7198e3de40ea8e79042633a2024c15702c210a400e8049081e331a024c1a300720ee4214801d08622bfc3ce879b0f3e115422f87211c0a1bb402481e9227e33e2024c429003a013c75b813510ae03ec0648049227e35846ae4049803a15846528c9d1d1601220f4cca518e20b3c22f816b1e421f9466041a38042074a0b0c3b90072103457f838b0ac205847de879d0f461fb40d1883d1932055e0ab80210176074e214821a83471cfc81585f90126154c0d184430eb5068e39f8093049241d40e9415782ae008405d83b903d23ef20abc3b91f7a1e8c3f6840d0e69008604d8429018e08740d1815707721e3c01c8429003a3aac44c8f6b0a2a1be437984550e6e1e7479e8d13026a008407e8d7b04fe084c7c98e94843b0ee401c83268347055c0388429003a062c23d81a309e20874259907b0cd21a5a0e9c1d30eb21d6c2cb85950c72141473441d38c2e18642cc415780720ee4115815703a6102c87641d3885200746f4415781360ee47de879d0de6235412a81d302ad09561dc8fbd0f3a1bcc3de88d4845701c42108429003a210c0c5847b09e20ed483d885e812302440498b848443103c2058b66843f05940b58b6e83a7108409a8e8f23123abc1f383f303a50876212801d08f6210c47f90a909e20f9c1018ac91cd62c1c2c2421b803a316a100cc6b1f1231920f9c3b907163f642228547191631cc2db800b03e3013c45e41e98f3610dc6284141826607ca09cc0530806107c1e281411bee29ac09c41e7881a37b20f2c3c508020e7c2c6908314d639720f0c05913de246c24283a283bf0f9c80d41d7816e167c317903883a310042ad8e5d22a9073e210807110d21d3c0cc8305062e18148b382a28393100421080711d2605fc15c890704063b8c0a8801f03770f141d1419b881e13e47f8819b0f3506d62e28050833738143cb80af09c209147824139923614ac46940039fe21e7437980028223044409c4197802a249c5d4418589f22f220bcc55311b5053e7028251206209d2099ca6b026505162008fd482671004292813280d70f140358fce82830f14787413f84a230b209cc3c5083a)))) (q (q (q (ReplayFast.packedGroup 6 0x6244268947138a0b1c418830f06f21dbc40782d90d02270c319830c8017007c010800b006e01742078d8d12622b9470b82f1095637244a28d3c806f02ec00580211955002e05d8053003e00dc005806b00fe2c54589865b0276036c6ce407f8176002c029803700d6007c8a48ad515a6196c09d80db1979002e05d801f00fe016c005801100ba21c464c81110a9a423465e407f81760edc6fb8515010a00dc0408b131932103c088807f09f23672042c01f1c2221143d1807b15a604447f88cbc80f701ec00f4081803e328c6c3807b881e448a01bc0bb003e1d7c721801500f600dc8068c991c2a070203dc3b71f9a37dc306851500a6107c53584030176025400f85611c8600541388ccd006e17ac285855d038223141d883ad0946016c2378c99033604446ce406b803e328c8a48d8680a702ec02980e90042007c655805d049e021c7a481971b91014e05d8429003e15842e2805308060f141d1806b00a2021403d875f010213fc06f807f1b69020627f807f1b7501ee214801f0ac2171402882231c86020427e89e0808301c4010801f0ac210a4847804100f60142074c0211ba5037e6fb8515003e13e477c4081810a37dc28a801f0102037c109873d2046325a06fc01f191601748918d588103330402e91231b4101fe00f84330f3a1ecc410828480f710340928914803f020403f8eb700fe01ec00f815b01d203c4214801d01be2db40d38bcd175a224480e40df80a644c41e28ecf1f9a11545b480df0c4e437a06fcba71742037c5b940f180f610a400e815b003e03a4042802116ca2efc5dc8ff10f36053c5d140e9823e1074214801d00422d945df8b931746103c3b58f710c4e14dc02d8e191f7901fe03d801f00fe33940108429003a2d945a680e5977e034e03e8ba280ff056c00f807b00fe0614214801d01a62db45ab8e6d1739034e214801d01221e7439f80d280ff047c03f40d381a6189c8158b5e81a72d845a58e6d1721024621988e5081e2db203dc07b0103007c5e8407b80f6056c214801d01f2007c03fc021177501ee00f815b17a201ec03f8429003a03a203fc07b080210a400e807108422ba404b807f209a0f147678aaf1f8211e40e881c91d3a144425d8f5d0a86175431f864b0e9e0abc150407f8852007403d842115d2025c11d904d078a3b3c5578fc108f2074474e8091042a02040bf8133028a01fc3914091955e08ec11181670a22251c7ae81cf1d7101fe0f28f3b0d8204f203dc429003a00845a68bbf1746012609b80d2803f01fc03d8091003e056c1e28cc5081e012420f8a6b009a369489f8e050f363fc46f3404980fe007c048807b198a0f146fb842904b6171403580510092091c6f38def114e12940ba40499b5601246cf409180fe339400f842900fe01ec00e825b1c86088c1e28df700c627542ba89be80f7007c29c406380f6093c017c2471b4d007e05d807f00c6007c0488ae902b610a401783c5155e3f047f08a2108fe11e40728631044e399472287c705ca03c405b8c030942075c30487531b72090418b40f18852014434f84ff022e3b5c432810281cb01fc1e28fc108f211fc0318a211fc22abc0178091003e1084574815b085203c402880b70b4221d443482150312066408a80ff03ae09040b3895501ca251a078c4ff18b2379c08b8033081603c48b8411798b2379c68b840b1fed03fe02c8ed708d20a3c12080fe805f01fc031801f0122042c1e28aaf0b4200bc62c4063803e0244031410b847e390c11189ca80c710a42e2805103ce13fc21980630f39040e6dc82411ca219dc4fb401f80fe056c214801d003e03e602980f8803f01fc214801d02b6007c074c05901f1007e1118e43012201fc2008429003a1084574809702b603a41e28ecf01f23f0400f847903a20fe4085913b0205042e5578429003a02d47ae82030a223b8c0a841038842085408b894c81d3088c721809100fe1084574815b078a3b3c7e0847901d2115400a873d1b3a33d48308c2c81f30f147e084791d9e10040388421012e05041d140e98802025c1cf8eed0c7e252a048d04d00ff008403f80911d6e3742048c429018e00840488dd081a710343e1820b15f902460108429003a374c01080d301d210341db8aaf012230fa074c021081a1f0c61f40d380423632049c0930215024629b80331e6501fe0108dd1004210a400e80151ba61cf46c6404989f206a2017cde70aaa0052010c021009200bc048807f01a33efc5d4409181220edc26880210092103c0178f210eaa2e2c02d84ab15ca2ea2048c021009245240178ba880ff00bc0c24021804200bc5e84049804200bc21481b6805f012401783b903aa085c107821300723de41cb807f0a2e140c20783b908621e6c70288b7020e01747fd8fb10f3a075410b820f04261b7c7bc8fdd011e00e41c5845f08ae411c389835503561b4c0688f8b161d01fe281840f077210c43cd8e05116e041c02e8fb10dbe3f7401c83970bf2411c389871906aa1f042e6851c80c73a2462c402f89a201247bc8fdd08aa0ee402e840f004200bc03187df22923d2436f81d50a0610c4125824d042e1e6c70288b7020e03a423a840f077210c43cd8e05116e05bc281811b085211ec24d8da71e5202dc1038a3c80c710a45978f791fba11541c7847b00c637bc2469053168204bc46c849b009e) (ReplayFast.packedGroup 6 0x9be062826484cf099406280c316a50136209804c84cb00f405040239f32008a131c53f035d098632d82f31315095e70b807a84ab22a4730425388b6066448642518df2093636e8845175e38441238ee70a2a20545cf424b803600947ba8ec4828738b470282471032050c4c3423b807a0502118ce17032d08a66c682291b9108b65dc8229174508ae5d482291791070e02e82130dd2070a110c05f010d052e1f4814a83630cac31d40ab85920fa42df86890fe202ac84c40e78c7e039a007c515001d054e06a815303621972003c41504a2001c4cf4179802a05e45d4421f807a04f20ebc1d700290876020902b00fd027604e892a83cf079c01d8b768437017470b8084842f385c01841e1849e151c2fe856905a209a47a888110d0505ae31181e081031054040404382d6010a073c05901cd05e620a81788417179410540a589a202920d7c3f3035d085625b87848423387400e41d983b23892107cf43003908362de801c832b29ac0ca4043808615ba105c5dd11a5061e20a8186840318fc33641f389720c020f8c3e7087d072644c891f16e1014e02981c901ae05da0f4c92b006d079e5478a9301ae2ef20f2cf25010d077e72186fc83b30ff400e41d7a05601ea009c0f10026059a0eacf1f05a5000e001820c83a7000c8b941d1800609ca0e7c00305e9073600190688393000c54a41c1800637820ddc003165106de0018db28367000c55d41ad800631320d5c003189506a60018b24834f000c58541a380062cca0cdc003169d065e0018c288327000c627418f800634220c2c0030a0105f60018dde82ef000c5e24175800635d20b3c0031b2d05860018dd882b7000c685414f80060eea0a2c003188d05060018bc0827b000c5db413b8006370a09bc0031b7d04ce0018dc0824b000c67f411f800633c208ec0031a0d046e0018b78822f000c5fb41158006376a085c003178d040e0018de48203000c6a140ff8006334a07cc0031a5503c60018d4481d3000c69140df80062bca06dc0031a8103460018b868143000c5e140938006375a048c0031bc5022e0018b2c810f000c5d240858006362203fc0031b2501ee0018d9480cb000c6cd405380062a62024c0031ac901060018d70806f000c5ca40318006355a010c0031891007e0018cb48017193c601400992363eea001c003085200f2001c0030042002c5dd4003878a000c205800b0012088403887548013413400f40038062002400f80370006021200fc037001604447e78f2114f242ec542805b1f62381c49440098012107c1e28a6b144200dc00f800b0ac210a4038904d1f822abc463847f0d3e014413d85a10b3e21d47498869109a18bc3648f1b0c9e028437c903f010900c601b800b1f1e10cc018803b0092219453f801f001600dc7c7803b08663ddc024804100ca000c04c800b00a62e445b98a8b1d41000e005801f045a000c5b34049806e1e74379800b009101067988b5b045a2dca018c01f006e10cc3ce86f301421cfc7c78031204e00ec7bb800900160104024c929171501065748071084e08540c7824504a605f45b98b91221645ba004c04900f60104004800b003e158421488c70d3e06d2020c3c50016007c020811080f70024005801f0ac210a4556811100f50126826807f006e0124042800880ff002c004801f0ac210a4826807b979a13f40da40098016002403d840d081641345e6407b806e007c219807f0f3a0f8437988210ad212f40504009806e007c046800b01221e743798821013e028400480871bea2db4207807a810f0f8425e856880f7007c00580910f3a1bcc04f8009011a01ea03fc01f006e10cc3ce8f8f00120234005807b9bea3bec5d6404d801e2d2a01bc04d001600dc03f8b511692007c27c807a81033814145407f8016088400f807f01020f146fb8515001e021600584f9174d020600f800b01a201fe0058b68801f091c0078e1080f73efc5a5404d801600dc0268a7702210136026800b078a1e4c0888df700b62a2428a807a809b022c0058a7914f60132035c3c517da04446fb853f0bb614ba029c00b003e2d8c7df8ba0808305dc53c4037801602ec5a9400b8852002c063802100a62264379879d006e01047f88dc8808301042108071003e008402988990df21d2c0198037108642a484785a10b4a16ac0c98eeb111e3754327870c8083008400f80370ac210a42e28dd300a600cc01b8041064d014e01b800b004230fa01bc00b085200dc063404b9c2e30b201bc0370042007c02580331132064c37c86f307b221143ce8567073a145402980590375014e44c86f50dda1bc470180330326102c2108e43002a38d442a8245001a21a4421821502de226c6a5404b806e002c00f904d078a3144557840b09f23cf429b87a30f361fb43cb8101048a437462d85a1185a1534049403780a600dc02c83b700d63f0423c847f209a28847f0801f11321bcc3ce8033204e2abc574856108523bac0258ff11bd601446da88750b42075c86d406b803e014c0198561085217148268eeb00a1014e1db8aaf0a6e002c00f856108524134628840b09f23fc43ce87a30f3620843f687970202091486e8c5b0b4230b4028854d17e100de1db800b003e15842148e4304462abc574842100e2042c11f827b0b8a02dc2d0859f139e1644510869f10d208544df874f06ae)) (q (ReplayFast.packedGroup 6 0x740338161165e06ac20980c1027205dc0ba805d0426017a033c01300ce0f1400e80b30d3e014413d8013080600f44208fcd1bee118c233851511ce107c5108a6b027206540e9847f090e122443a81a102de0dbc177827f161200c403f8087037e1cc437540b380260f1400984031f9a118c2338109083e29ac0d380b28213004c201841f14d602cc43881a900b6385a059c099118a2bb405b826280cf00f40a2819b00ba08c2025c423096a216c461402d8fc22e0a00cc7070155004e00c841f026a004c75f847b0096019a009c02d1b92042400980b3006601740168ea51a790426059801900ce004c016813501f63abc44c86f11c0a3724375816f02a502ce03383c9041e004c062802d045a2ef2033c133005b006409a841f005a3afc23d806700970f240258a6b20b62fb424f83e7096611ac29f82c90da217b2048cef500aa10f423d813520b62fb43c9849f207a11ac38b824b0c5e0904095402d8026006403383c9041e0244082802d00ba00fc6a78ea51bcd00b600980911e021bc470186f90dba006403380a9020a04246a58163005a36d40a48d9c805b0f2410780c5005a201411185310165042600980910032019c082805d007e3a9470b8d2c820b0f24107841f14d6031409a809b1d5e03ec06d80cd0562228c1218ec908aa1ddc4028db9044600540b68213128d024600c80670792083c0628013012204145e58b8d1e363f2a082c0190026019c08280c51791041604880c51e021bc44c9825f170902461e4820f1442107c53580c5026a3abc04880db019a2f2c15888a317363cfc37b8e2701f636e487d8bd90b7e21d413b862f061103ee09a8eaf083e0f2406d8a6b019a0ac44518a21018a092c1c0828d01fa088c56b82ee8123107c1e4809101b709ec0f8810e812304d475783c9083e29ac06682b1114620143bb845510ae03f4250828d105d019e00e8013013600f458140358cde01a410988ac8027006409a8013083600d475f83c914d6248c5f6853f08d6012c1f384b31de609ec2f6404b87921e4c00d8025026a11ec24f8e0f104d00d601a8013004e095a01ac013018a030c5a9805d00963142016c135160209f401281270526116c14b80c508360f2453583b114421c5c1608067034220dc11340138026008400e817d005a06dc00c803d1e62028403d81010a9a059417986551e2e11ec0828090805b04cc00e817d005a006401e8f31003a074c2988223100a277c4a784c103d60e643bd8101028601ea016c019026a0a5c00e80a9203608cc58c8b0107ce0fa40168701162e1c5c24b8180802700740dc8013027604dc10d821e802706f401a81b7003a036c009816081b706dc1c5803d0cb6042407d80db00fe0bcc12a40fb882601740e88270806b007401a817c80bf00748108166806b00640de804f007a04d40f6805f08aa03ec064807b03a20e2c01a805d0072085c28d86da806b0504068841302e600d20f6c019037a0e2c027803d026a08cc1498b1921862c041048455005a07b428a822107321dec702822900fe3e2c07c42298a9a3b9404942219612021a0dec01d02fa06f41c581b7007a006406a810900f6196c13a41098282021c20984a5021106f600c804f026a443413f8d7908aa00f400e89a500be05840bb817502ce104c1098039034a44fc39881bc80bf07ac02e821700be01ea10bc217008107ae1108036837300f4872414982920f7a059ce43129d02ae1c58924806b15341238a0d125a1bfc059401980320074013c3fd041a1eb200cc0191ba20064680822b004e00d40dc842300320174099809f0de238141e4847b14d62884055848d1642375409782db08aa248a0dcc0190452009e01380191645009e09980198032345c0f58027003208ac0dc878f04af030c62c41b98716017404783b71442030c5a08b3d08f63c843c98c59091a05a46a780cd025e117c48f8eb301960ba424f86f10dea1454171870f199e06e400a41eb8032345c01380190456030c62c8de708260a4448f402782fa00660f58019004e108c115803900ba09cc1e4847b1e4229ac510848d013e2b8c66b86f10dee04bc25581631c0a389c49180ab08aa248468d41eb831e009e12b80190456108c03b8eb30f1e145440283b708f61e4c5108a6b091a006c0138073087a0b1409782e9093e0b8c0f5425784ae006421183c908f61e4c5108f2114d6030c2468c0b158a12ac0af8ec5025e0ba424c849f1c8e18bc1718c5d199e194c52184e284af0064211847b20a63c8424682571cf21e04713845f020212ac0af8a83099a05bc3298f290121095e790847b076e29ac3c981bb020204bc76284ab02be126424f82e91c8e18bc1718091199e194c40284e284ab153412a88128033006468880190456017470b8cf48033095c1c5822b00ba09e4140845f123e3acc3c7816900321bdc28c8517076e389c59b8b3505b637ac2df82830c9e196c85f8a108507133c26681850952129c3ca428184f2095c0618c5084f3347c13c42778b7e0f24510827684f3095c061822b00ba012a13bc12f019a0e1c3178fc31421095e12b809284eb15341238e610fb638147168987102605bc7bf42578456017412b427381862fea138cae500f509be062803c84cf18bc250422b84ce09941378bbb17a20f2478086f11c0a08ac3c9805b01562df422f82db17a9) (ReplayFast.packedGroup 6 0x17412790188097012c0008c3e8097030c0994029909e3a8a006c3c917d9001e1498029231632847fc4001809609bc0068b7d000209bc0038061079211ec4848793026a009400d8827093d0186006818f04de01e4043807d00c1024620e814c80f300cc030826f000e24ac03e86ff0de62b2c79880f880030004025c0330a6a0182000c26f001a2df4132806104de001c26880cf00f2000401f8e1b15262a3c5de86ff0e0a02b4410874b0fda012a03cc06104de01e2030c02d0122014c00680611ba502460068d1904de001c02983c90f26006c012847b026a127c0488909104d0246137800700a60f243c9807517da11ec09a849f1cd6416c22a841914d60e3c04d85e10f8e01cc6f7866f002901ce23d8135093e1e4c03980750122333c0c690bd040d012e12784150e163cfc85290d503ea0b4410c873b009501860678d18800f001c019805d149a0182031c4a51f09001e0318087001a018c08d814100c2001c0b980d110ca0252003c00702ee003408d8ecb006e398c04acf250279018e031815700c1018e0318061019e034a03ccbd1153e2a8c06b4063801a2df2030c02d00c600b40e08079005a35441e484170166018404c80d5012a01542d681351d5e1f9c06d828f0055025604a816f038d025609a81a106e2226437c874b2052005203cc0b3005a00cc02e8ea51bd1018e0068d1880773bc41d74013807605a4742400d801a017401d8a4d0026014e01681c0805f04540d181108027003401680530026247c3788e05005e3a6c6f4402f802600b40174061805a37a2029c06100a6017e1e483fb00be3bca030c013071e00b4054806300a600b4006803b02d2247c22f878f0dea1c3c79087251aa201e47614053805a374c009c00d2226247a006c265018a0184006801301c900360068265005a26a4029405b82d21ee2029c17917a50036006803b005a014a006c05b001a031405e405b801a031404a400d818210540068061018a2aa45de83fb079e05a4127891f0df21bc437b87ed1c0a389c70d8a8d00b604443d68a2b179614dc252859909b228c42648a4b19f5030603080e1018a079c1e780de801b03141db8061007603840478169018e079c06f8aa715562aa405186f10dea38143878e1b029e004408887870f1a2f2c38e8ee5095a00342a780c081bf038403081e70a8e10540b4803b01461fe437c86f50a2a1fb438790510aa2115483780ac818f02f404a40c188b207ba05ec03b013e1bc401680bd179a097c5d640bd805a01845df8aad022102ce0168bd2812b00b45eb406b895612940688f2102810186030803b00d6027c37c86f1108a1d2c3f68081214e0782035c0611e4a093c137841500d6079448483c9175e05a47b086f90de21fb470280af00b628ac3c9853721ea2e9a035c0611e4a09bc5d5406180c20e3c00980c5038101861c7801317a50036006806101da048c0774053807a014c085406782da42ba026c16902c603fa025c2690d0623ea002c249205e00142c94017806610442528e9f013e005c73e402d8026012c20d83fb079e337421f820f005a013413d8111019e0314061806717a2226437c874b047e088c72189c9203a367c27d8dac80cf08fc1118bfd0ab22d5460f8c2f10c6017480e81c301c61d22026c01300960f3c02c88eb08c62054291852b005a0fec20d843f04f6083c66e8067009a17b40ee84b30d1e13cc276819d090e1b846f840678026012c0678cdd079e083c20d802d00b223ac22a8067018a0fec21f806b08c62054291852b04f622643788e0514d617b41058095048e3a6c6f3409599ee367c7008d2e80d72dfc5ec8bab123e05a401d82470df21bdc07a874b1c4e3d9c840826880cf004c02583cf005a030c1078c5880bf09ec088404d95820664863402d8096004c1e7841b07f610fc13d8111005a0134025801307f6106c1e7843f0186083c0628cdd019e08fc02f845500d61be437b80670e96389c01980951c8640746d440958ca60b6c36a83db19e501ae79f81c880cf1be437b824d1c4e0b6c36a8b7a80bf0f3c8288e5310520be2016c01300960f3c0678cdd018a106c1fd843f009a00b402c88eb08c62054291852b0a2a09ec05488991e4e1be437883d90a8a15344228e050b4e15ac45b85ed0ca6196c0b78da31b7a07cc7c58d30805b01644758455102a1454016891f05b60942016c02d16f5013602580130836030c1e7820f018a337402682230ab20fec1e7843f047e21844e4805f08ce317432982011399017e82889c71ca612fc41489cc809b004c0258cdd018a0f3c061805911d6205428a804d08aa017c61587e11865017e02e8e1718a101360268b50809700740be8013009606ec088404b8126012c0b98413057a017a025c04b0201017e00e8013007a0084201805f08d204d448e81db108203f447381d312960cdc098405f80be00840338013003a01aa033c05f0042004c04a840303ba108c025801d0ebe06dc0e680e706160404130807a80bf004c01084030a1e00f402f80130096007403380b304f602f2059c22303a625440af818e80cf004c025801d01be02f202fc01300961d7c0db81cd0cb607441e28b0c809702a4025809b007a031a025c013003a017c2118159030612d47c184f308ee1a3c01e802108062104025816b128a074c111823d08ce0cbc4a5405f8026))) (q (q (ReplayFast.packedGroup 6 0x1f409a80a3010a030c00c805f08f600341e4905b0f26127c22a846b040a1f1c1ea871700e60052009c089002212ac02f808909a201ac05980cb015e006444c89f90eae1bd41a8870f0062117c43d801305b6023c39681848167022402e406b81460224035405f80be028a058c0c3003102be06180a2811f041c04740ad807e00cc5dd40a981120042051c01f01130d1c0518089031602a2055c65305a9023604683a6815301c483d8697096623fa051c18b2171027e35186350f8a0612044c47b068e062c278868d10d201c42128088811b144c72c408984b2080c1da40878bfe19b2026c04d039d00de05f8036810b02fc0164079879e00c2034c069011a031403c8031006e00b406783cf19ba226402e80390de205a42a387f90a2a044440a800f0446390c43687ce80f303147cf807880d3031404e802f0f1e1b9c034803f0146115437c86f10dba380c00a803700ba430c03c81050107014c0408149009d01e601b88990df23dac42284bf214a00e203ac017009d01ae062803680c70dac6c1406193d2279435089e6809702ec024c0c3003d010e2f48fd6805f058c0b4816d013a00fc1f380c5013e00bc37c808500ea01241298043213e018a017c09d11321be439b816302d205b4017804b00f2021c09a89a5006a01aa017c8990df221140b4816d08760f9c2a6802f0112025409a8bf1121a3b74757812d1b7900be04e88990df2058c0b4843b07ce00bc040825300b900be36e873702c605a41fe83ff047e01840178e0b0105018684f8060805f15341f38edd05e23dbc11781a5048a296407d802e813b0fec0184001800203da04cc001025102560008fb88123000479a408f800205ea044c00118cd021e0008c74810b00045ae4083800231ca040c00118f501f60008ad480f30004648407580022d8a035c0011905018e0008b5e80c30004631405d800231b2029c0011945013e0008c9880970004632404980022d6a021c00116c100e60008cc6806f00045b44031800232aa017c001191d00b60008ad2803f000400f40298f6e398200dc001199100660008be680230004662400f997a000600080c3001d000600780c50002023c00c80110096017404c84150a8e00e461f8c5101561c1c09f80ae80330064008c0110002316200cc001005a316c01c800116a6006402e800f079e105c53584a50a8e10541fd80010c6e018457281870a6e19e433e87db075a28ac47987ad003601d413d8fd30746121c28a85650c9e04846194011805a0004008803918a10046014826f013a0044000855318ba2d4c33e806080532424007401980023142008c0011859003e0dc8039003201f40db8029002200f400789a5042e017401b40198052004401e803900a600c400c8eb711de093c0278415026a21943e682ad02a605bc05886ff0e7e025200cc053082a023c0b3817710ca154c4958019027500a6014802f00a600e4018c16104763adc4958dff043900be0148053082a00bc03f81d104760174572402980a6105425280310dfe00a402180f11f6a03e2021c02d0052134402980310e061efc20a817300c606d2014c053005200c6127892b1d6200f4068402980a6004447781b709a2093c01680a90dfe1c8439f802902e605943be80c911de013c09a8eb71d4e096c41b893e80533adc074892701f10046040817d00a600f4014801100ba01ac75b80370112021a014c0531c361bfc39f803d005206dc75b802f043a010c01b803100f20122021c73f0e66020c0298927010e047c109807900860212040c029036e01f602990a70fb638143d38187010224ac54685fd094608ec0b78679012100a6014807d00a6093c056815b01e200bc3288160815b00a411c8eb7108200bc0e880ac805301f40298415011e00f405e82391d6e00a40598841023a047c09280490aa61d0c05540bd80a61054047816702ee00bc2a9892b02c21c1c39e80ab02ea1d7c09d40b380a6105411c8eb70052210405683dd094a08ec020807f00ba4632056c03d00a6105405686ff03d224ac70d80870022283a056c0530e7e087404ac049006244d4043404980a610540478553205607a400c804880fb01f4007c053226a1054047803d005e08ec2528b89027a0f146fb800f010d01f601e807d006e00bc02e821680fb00f4119875f005e014c03e8095015a086c09e407d80a6093c01680a9094a01f403f84bd03a902b61c580530a8e093c20a8147012a0a9404340958282051c09b407d84b6255201cc02f00fa06e2017c07d005a0704056847b083a01f4017838b011e1054127892b0dfe1c143f68039076e2fb429b80b30eb6154c03d4039807202b4017807d005a025201cc0ad12561c143f686ff0ec6093c20a802f00723c8423d841d00fa0e2c047845f1cf20edc5f687930a6e18dc059875b0aa6059c00d80e10e42020c3d99131036e073426680f902ba0c6448740b387c2128c3a0859a815b01f4132409580720e2c0e084151256077c37f818f1e623adc080817d0a8e3c8a03ec0c3005a025403e86ff0132000420a802f07163c84605911f1e4502760008c5a813300040168c5a812b0314025c00116a500be025805f005d01f6000875c805f012c0008265004200bc029807d0ebe02740db407d80a644d400a402f805a134401781b902fa01e649586ff0e7e210411b81d680c3) (ReplayFast.packedGroup 6 0x2dc721806b00110056004869f00020d3a004c009002a0b94003819d003e08940fd803a803f00bc34f80010022012c00f8043002a0674003800905ca01640fb807700620b0c15b81f903fe017c01a803707ca0fbc8588089009a01d406e891b011900be34f8015000e0024172803c803f0054003800905ca1a7c017801f007b1ca40fb402f800e2004004401f802a067400880090d3e08d400f803103f6013c01a401f802a001c01e8008802b00bc008869f016e00240008007003e0052017c0110d3e023a015c801000d009613587470de62264003401f85d6207c0fb85d505761a6200bc04b002226da006c027000201d4012400980221a7c05b801f0012012c0088001001a1a7c001804d004e01d4012825c8013005c003804b00220004006869f016e007c001804d004e01d402980250f160184198832b1c8608540a8808b0011009638d86950d3205440128068803f004434f80b7001a295a00bc01100021a7c05b807a801b00340ce800d003e004434f804b004e013405b84c6801b004434f802b0002003400e81ca801b1a7c015800100760dac34c85d51f5a00ac017803b0b4600b4000869f001a012c0038011012201e400b88d6812300bc01680010d3e00ac01d800d0b46091402580070022226437c874b21fe005c0db402f8d3e00040e5802b8002004434f804b016e0044017802b06e2187403d8083014a02241368003009a0cc4195823f00a601d410a800902a1020e0a2807f0322045203dc045008500be03d802b0022012c016861d05ce067c0418003009a0dec029807500ce012406c802f02a2121c0d882f88107020c03dc01100f5023e05b802a81131a7c2e38083934626c435189b28103012c120407d8ba61774336407b8d3e02da036c1450cfa06b2027c0b7085d00a60d58145032e00a44574017809e000400b840100a20f9c036807b009a26c435889a280f7000402880390e3600aa036c04f0002005c200805107ce01b44b1804d007201d438d808721f901b60278001002e10041f3832f00720134028806d1e8a40dc15d82ad03ee131a036c9b30d56268a027c3e71406013c197898f00720132027c001002e10040288a5100f2226437c874b04d209141f383e5131e0134027806c80f3194c0d5401787ce101c02e80450206005c0c9402b8056043435886ab14e901ae4f489e10d56029a015c10d14a61a8c52840238056008c035407783f607da027c025009d00f617281f6800f09bc0034005805a0012015c02d0055000e01e8002809b00f4026401b80362b5a017c02f023101d601381f280e700f40c74071807a056a037c03d023d019601e811c80af045c01ec06f001e010c2348057078a0e9428a803d000e226437c817d1d2201ea00bcdeb002e0192037c04b0042007401e80070002018e0e08093002e01ea021c0430265003e0258020801b003c0314005800a0032036c1c5001901ae74c800c80d3452c00640679daa003202fc00f03f901760ec800c80ab2abc0064053a28e0032027ce930019012676f800c808705c4006403f95d2003201dc869001900e6570800c806f2414006403581720032018c06f001900be036800c805b109c006402782fe0032011c1890019007e05a800c80371084006401980e2003200ac6af002a1ac43568a4e802b29443598a7080270cb40a84011817e0032007c097001b007c058800d0022003c01c820d132a007a007c01f0b22010a006c00d0036194c00c801f019e00c401f83db009d0036006801f12120042006c01f0162007c0628019026a000400f80130b7e106c042802312820034164802707d60fa40178f610df21bdc39b8e27001e0054029865b20961154250862f14220dfc0664015803204d4000801f002616fc20d8007010a135c01a8369002a015422d8127116a044a006c0230002007c00985bf0ac2006406780ad076e01a400683851eca430c298809113350036007800d00a5008e01b86b7003204d401184d7003e004c2df841b005a052c1644037803204d43278001003e004c00388990dee389c01682c9094200bc22a904b001d00b6011864f003204d42b0801f019e0edc03c80690dae2bc4048845b0101008e00388990df21b743788e03005a006400f80cf0ac222e420481350002004c04d82410046393c33a84a10c160edc03c88ed01221b5a011c01f0b7e106c2af868500461b32016c561003218ac33a87530c823b7404a8082803300040248019003e0f2402f8037005a00c4007805d08be12941078f67002213ec02d801b0c9e196c2df8a1103c6014a01bc00f00ce00dc00f83fb07860b2400d84a509f6017400f80c3003200cc1e1820f02d200ec7e84067803e0f2c009405f803e010e06280128077194c0084037803e0314003402b878a1504015812f04cd009e04e843e8027001c01c8049003201d4000800e801b12940334007806e0282002c0851e2606bc29f908717610006044805f006200340518027011200e40518085002602240248019000201747b181351d7e1be436e808900fa0034024801901460ff420c804f013200140038052802702240068049003205a422f80e1007e017c05184191ec21e3c37a83b70e1e083c23d8f210076020402180cb125e1262006cf21001a0224040400d80d6022402f80310112028c00980c3003202a403b81630112)) (q (ReplayFast.packedGroup 4 0x6da004c011001a00140db809b0006002434f8677003a000400388d50dee389c87d8082801b0044004869f000a19dc327801d036e012c0018001002e051403686b52252205a002c0090c9e1a7c009800500fa005400080070022012c021801f036600a40268075001a021c33686090c163b4c015832f0071007e0008011003e0024327800700660f6c03f88990dee389c457816900dd007e008800500020024327807102c205a4845891e802b00440048335001200047cc869f0d7e02dc12e40058d3e012c00283710002004400e8083016e0292002c0090d3e001400880b7002a00040aa40158d3e02dc009804700020112002c013046a002433586630d3e0074106805d0aae08440428f6901e60012009c011002a001c01680090d3e000400e807d009608fc012807500a60034013866d010e1824305801f00560e04009837b00ce0364024402b809600ac5048a290d66287a015c0010012193c01786a9112a284c01589f4805f0004004864f110e27c44ff802b81d601c402b806f00ca129444e80aa804b005400e8001009608fc004869f004a18f47cc871b0cda182c19c4025802a001c000804b009a007411f801f803e25a449e8961002e136435580410426009200fc0090d3e067436c895b12c21aac4b44015800e004400a802b0d3e) (ReplayFast.packedGroup 2 0x88001000e012c0108003003a018a001c043000a014405b804b00120e1436086bb033a000c040896712c225a449e84d9013d002600281b500a202dc13d800f00e6024c2528019007e0f1402a802308aa006c005805a800b0014004801106ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30134 : (runProg 6 (evenMask 217) (s30134,get4 s30134 0) p30134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h46 h52 h56 h72 h78 h80 h85 h99 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s30134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R (R Z5457 u22 22) u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1937 101),Z6916,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z166 u8 8),(R Z4318 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1324,Z5963,Z1324,Z1324⟩,⟨(R u99 Z2207 99),Z7067,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3233⟩,⟨⟨(R Z510 u78 78),Z4618,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1483,(R (R Z6385 u52 52) u116 116),Z1483,Z1483⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7253 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3385⟩,⟨⟨(R u80 Z753 80),(R Z5127 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1644 80),Z6762,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2798,(R (R Z7562 u52 52) u116 116),Z2798,Z2798⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z5503 u22 22) u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6957,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4390,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1357,(R (R Z6014 u52 52) u116 116),Z1357,Z1357⟩,⟨(R (R u108 Z2275 108) u112 112),Z7123,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3265⟩,⟨⟨(R Z589 u44 44),Z4690,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1519,(R (R Z6554 u52 52) u116 116),Z1519,Z1519⟩,⟨Z2574,Z7310,Z2574,Z2574⟩,Z3443⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R Z5172 u78 78) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨(R Z1760 u97 97),(R Z6807 u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2839,(R Z7625 u85 85),Z2839,Z2839⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5648 u56 56),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z6998,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4462,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1390 91),Z6084,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2342 46),Z7165,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3305⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z5065 u78 78),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1551 u78 78),(R (R Z6692 u52 52) u116 116),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u99 Z2639 99),Z7372,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3524⟩,⟨⟨(R Z906 u22 22),(R Z5314 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6858,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2899,(R (R Z7744 u52 52) u116 116),Z2899,Z2899⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4254 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1200 u85 85),(R (R Z5843 u56 56) u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 Z2136 46),Z7037,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3188⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨(R u91 Z1423 91),(R (R Z6217 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z7207,Z2403,Z2403⟩,Z3331⟩,⟨⟨Z679,(R (R (R Z5095 u22 22) u78 78) u112 112),Z679,Z679⟩,⟨(R u91 Z1586 91),(R Z6735 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2753,(R (R Z7518 u52 52) u116 116),Z2753,Z2753⟩,Z3579⟩,⟨⟨Z928,(R (R Z5399 u56 56) u112 112),Z928,Z928⟩,⟨(R u37 Z1885 37),Z6891,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2938 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,(R Z5463 u22 22),Z989,Z989⟩,⟨Z1958,Z6927,Z1958,Z1958⟩,(R u121 Z2978 121)⟩,⟨⟨(R u72 Z186 72),(R Z4334 u22 22),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1331,(R Z5978 u85 85),Z1331,Z1331⟩,⟨(R u108 Z2253 108),Z7087,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3245⟩,⟨⟨(R u27 Z522 27),Z4638,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1496,(R Z6417 u85 85),Z1496,Z1496⟩,⟨(R u57 Z2499 57),(R (R Z7268 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3401⟩,⟨⟨(R u80 Z758 80),(R (R Z5134 u56 56) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1654 u88 88),Z6774,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2802,(R Z7589 u85 85),Z2802,Z2802⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5507 u22 22),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2011,(R Z6963 u85 85),Z2011,Z2011⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z300,Z4410,Z300,Z300⟩,⟨(R u27 Z1377 27),Z6018,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7132,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3271⟩,⟨⟨Z593,(R Z4714 u56 56),Z593,Z593⟩,⟨Z1527,(R (R Z6614 u52 52) u116 116),Z1527,Z1527⟩,⟨Z2586,Z7318,Z2586,Z2586⟩,Z3460⟩,⟨⟨(R u1 Z849 1),(R (R Z5177 u78 78) u112 112),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u99 Z1799 99),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2849,(R (R (R Z7629 u52 52) u85 85) u116 116),Z2849,Z2849⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4178 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1152 24),(R Z5735 u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u121 Z2096 121),(R (R Z7012 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z406,Z4478,Z406,Z406⟩,⟨(R u27 Z1395 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7169 u52 52) u116 116),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,(R Z3313 u112 112)⟩,⟨⟨Z643,(R Z5078 u78 78),Z643,Z643⟩,⟨(R u27 Z1558 27),Z6713,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2706 37),Z7376,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3547⟩,⟨⟨Z913,(R (R Z5320 u22 22) u112 112),Z913,Z913⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R Z6874 u52 52) u116 116),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7759 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5850 u112 112),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2158 108),Z7043,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3199⟩,⟨⟨Z475,(R Z4562 u112 112),Z475,Z475⟩,⟨(R u91 Z1428 91),Z6225,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z7213,Z2420,Z2420⟩,Z3351⟩,⟨⟨(R u46 Z689 46),(R (R Z5101 u22 22) u78 78),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1596 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7527 u52 52) u116 116),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3602⟩,⟨⟨Z932,(R Z5414 u56 56),Z932,Z932⟩,⟨(R u101 Z1892 101),Z6898,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2942 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1000 24),(R (R Z5474 u22 22) u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1972 37),Z6931,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4354 u22 22) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1349,Z5990,Z1349,Z1349⟩,⟨(R u108 Z2263 108),(R Z7096 u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3252⟩,⟨⟨(R u91 Z554 91),(R (R Z4658 u56 56) u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,(R (R (R Z6433 u52 52) u85 85) u116 116),Z1501,Z1501⟩,⟨(R u121 Z2532 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3417⟩,⟨⟨Z765,(R Z5146 u78 78),Z765,Z765⟩,⟨Z1726,(R Z6793 u85 85),Z1726,Z1726⟩,⟨Z2806,(R Z7595 u85 85),Z2806,Z2806⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R Z4106 u56 56),Z35,Z35⟩,⟨(R Z1067 u22 22),(R Z5544 u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6969 u85 85),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z324 u8 8),Z4430,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1381 91),Z6038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z7136,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3280⟩,⟨⟨(R u80 Z602 80),Z4730,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1537,Z6621,Z1537,Z1537⟩,⟨(R Z2590 u116 116),(R Z7331 u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3488⟩,⟨⟨(R u65 Z872 65),(R (R Z5188 u56 56) u78 78),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6829,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2854,Z7695,Z2854,Z2854⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,(R Z5748 u56 56),Z1164,Z1164⟩,⟨(R u121 Z2109 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u46 Z3166 46)⟩,⟨⟨Z429,Z4502,Z429,Z429⟩,⟨(R u27 Z1399 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z7178,Z2382,Z2382⟩,Z3317⟩,⟨⟨(R Z665 u78 78),(R (R Z5084 u56 56) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1565 27),Z6726,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),(R (R Z7393 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3564⟩,⟨⟨Z920,Z5327,Z920,Z920⟩,⟨Z1857,(R (R Z6878 u52 52) u116 116),Z1857,Z1857⟩,⟨(R u57 Z2929 57),(R (R Z7763 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4282,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5869 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z7051,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3207 u110 110)⟩,⟨⟨Z488,Z4586,Z488,Z488⟩,⟨Z1447,Z6261,Z1447,Z1447⟩,⟨(R Z2431 u112 112),(R Z7219 u85 85),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3372⟩,⟨⟨Z737,(R Z5115 u78 78),Z737,Z737⟩,⟨Z1606,Z6750,Z1606,Z1606⟩,⟨Z2790,Z7541,Z2790,Z2790⟩,Z3615⟩,⟨⟨Z936,(R Z5432 u22 22),Z936,Z936⟩,⟨(R u101 Z1897 101),Z6903,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2947 57),(R (R Z7850 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1013 u52 52),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1986 101),Z6951,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4366 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1353,Z5999,Z1353,Z1353⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R (R Z7103 u52 52) u85 85) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3260⟩,⟨⟨Z560,(R Z4670 u112 112),Z560,Z560⟩,⟨Z1507,Z6513,Z1507,Z1507⟩,⟨Z2558,(R (R Z7288 u52 52) u116 116),Z2558,Z2558⟩,Z3436⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z5158 u78 78) u112 112),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1737 u38 38),(R (R Z6802 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2831 u56 56),(R Z7610 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4127 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z5588,Z1141,Z1141⟩,⟨(R u72 Z2050 72),Z6990,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u57 Z3117 57)⟩,⟨⟨Z352,Z4446,Z352,Z352⟩,⟨(R u91 Z1385 91),Z6063,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z7150,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3294⟩,⟨⟨(R u108 Z606 108),(R (R Z5038 u56 56) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1547 u78 78),Z6682,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2616 u52 52),Z7351,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3496⟩,⟨⟨Z892,(R Z5192 u78 78),Z892,Z892⟩,⟨Z1831,Z6843,Z1831,Z1831⟩,⟨Z2858,(R (R Z7727 u52 52) u116 116),Z2858,Z2858⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4226 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5805,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u46 Z2124 46),(R (R Z7031 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u65 Z443 65),Z4518,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z6169,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z7186,Z2392,Z2392⟩,Z3323⟩,⟨⟨Z670,(R (R Z5090 u22 22) u78 78),Z670,Z670⟩,⟨(R u27 Z1572 27),Z6730,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),(R Z7496 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3574⟩,⟨⟨Z924,(R Z5375 u112 112),Z924,Z924⟩,⟨(R u37 Z1880 37),Z6882,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2933 121),Z7809,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3792⟩⟩,⟨⟨⟨Z161,(R Z4298 u56 56),Z161,Z161⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5958,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7058,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3211⟩,⟨⟨(R Z506 u78 78),Z4602,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1469,Z6285,Z1469,Z1469⟩,⟨(R u46 Z2437 46),(R Z7225 u85 85),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3378⟩,⟨⟨(R Z747 u16 16),(R Z5121 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),Z6756,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2794,(R (R Z7557 u52 52) u116 116),Z2794,Z2794⟩,Z3620⟩,⟨⟨(R u91 Z964 91),(R Z5443 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6912,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u57 Z2954 57),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z980 91),(R (R Z5460 u22 22) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1938 101),Z6921,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z167 u8 8),(R Z4322 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1328,Z5965,Z1328,Z1328⟩,⟨(R u99 Z2211 99),(R Z7082 u85 85),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3234⟩,⟨⟨(R Z511 u78 78),(R Z4622 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1489,(R (R Z6386 u52 52) u116 116),Z1489,Z1489⟩,⟨Z2488,Z7255,Z2488,Z2488⟩,Z3386⟩,⟨⟨(R u80 Z754 80),(R Z5128 u78 78),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1645,Z6763,Z1645,Z1645⟩,⟨Z2799,(R (R Z7563 u52 52) u116 116),Z2799,Z2799⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5504 u22 22) u56 56),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1998 101),Z6958,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4394 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1358,(R (R Z6015 u52 52) u116 116),Z1358,Z1358⟩,⟨Z2276,(R (R Z7124 u52 52) u116 116),Z2276,Z2276⟩,Z3267⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4698,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1521 u22 22),(R (R Z6556 u52 52) u116 116),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2577,Z7312,Z2577,Z2577⟩,Z3446⟩,⟨⟨Z830,(R (R (R Z5174 u56 56) u78 78) u112 112),Z830,Z830⟩,⟨(R Z1761 u97 97),(R Z6808 u85 85),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2841,(R Z7626 u85 85),Z2841,Z2841⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4161 u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),Z5670,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u57 Z2070 57),Z6999,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4466,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1391 91),(R (R Z6085 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2345 46),Z7166,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3308⟩,⟨⟨Z621,(R (R Z5066 u78 78) u112 112),Z621,Z621⟩,⟨(R Z1552 u78 78),(R (R Z6693 u52 52) u116 116),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2642 u116 116),(R (R Z7373 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3525⟩,⟨⟨(R Z909 u22 22),(R Z5315 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u99 Z1845 99),(R (R Z6859 u52 52) u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7745,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4255 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1206 24),(R (R Z5847 u56 56) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2145 108),Z7039,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3193⟩,⟨⟨Z462,Z4546,Z462,Z462⟩,⟨(R u91 Z1424 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z7210,Z2404,Z2404⟩,Z3337⟩,⟨⟨(R u46 Z680 46),(R (R (R Z5098 u22 22) u56 56) u78 78),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1590 91),Z6737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2758,Z7520,Z2758,Z2758⟩,Z3589⟩,⟨⟨Z929,(R Z5401 u112 112),Z929,Z929⟩,⟨(R (R u37 Z1888 37) u38 38),Z6893,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z990 24),(R (R Z5469 u22 22) u56 56),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1960 37),(R (R Z6928 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z191,(R (R Z4342 u22 22) u112 112),Z191,Z191⟩,⟨Z1344,(R Z5980 u85 85),Z1344,Z1344⟩,⟨(R u108 Z2257 108),Z7090,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3246⟩,⟨⟨(R u27 Z531 27),Z4642,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),(R Z6418 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z7269,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3403⟩,⟨⟨(R u80 Z759 80),(R Z5136 u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6775 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2803,(R Z7592 u85 85),Z2803,Z2803⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4094 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1063 u22 22),(R Z5508 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2016,(R Z6966 u85 85),Z2016,Z2016⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z321 u8 8),Z4414,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1378 91),Z6019,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z7133 u52 52) u116 116),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3274⟩,⟨⟨(R u108 Z595 108),(R Z4718 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1528,(R (R Z6615 u52 52) u116 116),Z1528,Z1528⟩,⟨Z2587,(R Z7324 u85 85),Z2587,Z2587⟩,Z3463⟩,⟨⟨Z852,(R (R Z5179 u56 56) u78 78),Z852,Z852⟩,⟨(R u99 Z1801 99),(R Z6815 u85 85),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2850,(R Z7630 u85 85),Z2850,Z2850⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),(R Z5736 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2100 121),Z7013,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z411 1),Z4482,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1396 27),Z6094,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7172,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R Z3314 u112 112)⟩,⟨⟨Z644,(R Z5079 u78 78),Z644,Z644⟩,⟨(R u27 Z1559 27),(R Z6718 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2708 37),(R (R Z7388 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩,⟨⟨Z914,(R (R Z5323 u22 22) u56 56),Z914,Z914⟩,⟨(R u99 Z1851 99),Z6875,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7760,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4270,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5851 u112 112),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2159 108),Z7048,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3202⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R u91 Z1429 91),Z6237,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7214,Z2427,Z2427⟩,Z3352⟩,⟨⟨(R u46 Z690 46),(R Z5102 u78 78),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1597 91),Z6745,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7528,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3603⟩,⟨⟨Z933,(R (R Z5424 u22 22) u112 112),Z933,Z933⟩,⟨(R u101 Z1893 101),Z6899,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2943 121),(R (R Z7845 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1001 24),(R Z5478 u22 22),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1973 37),(R Z6946 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2998⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4358 u22 22),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1350,Z5991,Z1350,Z1350⟩,⟨(R u108 Z2264 108),(R Z7097 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3257⟩,⟨⟨(R u91 Z555 91),(R (R Z4659 u56 56) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1503,Z1503⟩,⟨(R Z2537 u97 97),Z7285,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3432⟩,⟨⟨Z768,(R (R Z5153 u56 56) u78 78),Z768,Z768⟩,⟨(R Z1733 u38 38),Z6796,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2827 u56 56),(R Z7607 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,(R (R Z5568 u56 56) u112 112),Z1138,Z1138⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6970 u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3105⟩,⟨⟨Z326,Z4434,Z326,Z326⟩,⟨(R u91 Z1382 91),(R Z6050 u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z7147,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3283⟩,⟨⟨(R u80 Z603 80),(R (R Z4906 u22 22) u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1539,Z6622,Z1539,Z1539⟩,⟨(R Z2591 u116 116),Z7343,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3489⟩,⟨⟨(R Z878 u85 85),(R (R Z5189 u56 56) u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6835 u52 52) u116 116),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2855,(R (R Z7708 u52 52) u116 116),Z2855,Z2855⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5749 u56 56),Z1193,Z1193⟩,⟨(R Z2112 u97 97),Z7028,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1400 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z7180,Z2388,Z2388⟩,Z3319⟩,⟨⟨(R Z666 u78 78),(R Z5086 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1566 27),(R (R Z6727 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2716 37),(R (R Z7394 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3569⟩,⟨⟨Z921,Z5328,Z921,Z921⟩,⟨(R u108 Z1859 108),(R (R Z6879 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2930 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4286 u112 112),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5870 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7054,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R Z3208 u110 110)⟩,⟨⟨Z495,Z4590,Z495,Z495⟩,⟨Z1455,Z6262,Z1455,Z1455⟩,⟨(R Z2432 u112 112),(R Z7222 u85 85),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3373⟩,⟨⟨Z739,(R Z5116 u78 78),Z739,Z739⟩,⟨(R u24 Z1615 24),(R Z6751 u85 85),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2791,(R (R Z7542 u52 52) u116 116),Z2791,Z2791⟩,Z3616⟩,⟨⟨(R u27 Z941 27),(R (R Z5436 u22 22) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z6906,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2948 57),(R (R Z7851 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R Z5491 u22 22) u112 112),Z1018,Z1018⟩,⟨(R u101 Z1987 101),Z6954,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨Z1354,Z6009,Z1354,Z1354⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z7104 u85 85),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3262⟩,⟨⟨Z565,(R Z4678 u56 56),Z565,Z565⟩,⟨Z1510,(R (R Z6518 u52 52) u116 116),Z1510,Z1510⟩,⟨Z2560,(R (R Z7289 u52 52) u116 116),Z2560,Z2560⟩,Z3437⟩,⟨⟨(R u80 Z809 80),(R Z5159 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1755,Z6803,Z1755,Z1755⟩,⟨Z2832,(R Z7611 u85 85),Z2832,Z2832⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4130 u22 22) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5615,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u72 Z2053 72),Z6993,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4450,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1387 91),Z6070,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2325 u110 110),Z7151,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3299⟩,⟨⟨(R u108 Z607 108),(R Z5052 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1548,(R (R Z6689 u52 52) u116 116),Z1548,Z1548⟩,⟨(R (R Z2618 u35 35) u52 52),Z7357,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3508⟩,⟨⟨Z898,(R (R Z5218 u22 22) u56 56),Z898,Z898⟩,⟨(R (R Z1840 u35 35) u44 44),(R (R Z6844 u52 52) u116 116),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2887,(R (R Z7728 u52 52) u116 116),Z2887,Z2887⟩,Z3750⟩⟩,⟨⟨⟨Z88,Z4234,Z88,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z5819 u56 56) u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2126,(R (R Z7032 u52 52) u116 116),Z2126,Z2126⟩,(R u46 Z3178 46)⟩,⟨⟨(R u65 Z447 65),Z4522,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1404 27),(R Z6181 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,Z7187,Z2398,Z2398⟩,Z3325⟩,⟨⟨Z676,(R (R Z5091 u22 22) u78 78),Z676,Z676⟩,⟨(R u91 Z1580 91),Z6731,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩,⟨⟨Z925,(R Z5383 u112 112),Z925,Z925⟩,⟨(R u37 Z1881 37),Z6887,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2934 121),Z7810,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4302,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5960,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z7064 u52 52) u116 116),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3214⟩,⟨⟨(R Z507 u78 78),(R Z4606 u56 56),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1470,Z6289,Z1470,Z1470⟩,⟨(R u46 Z2438 46),Z7238,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3380⟩,⟨⟨(R Z749 u16 16),(R (R Z5123 u56 56) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1635 80),Z6759,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2795,Z7559,Z2795,Z2795⟩,Z3632⟩,⟨⟨(R u91 Z967 91),(R (R Z5447 u22 22) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1932 101),(R (R Z6913 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2955 57),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),(R Z5461 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1941 101),Z6922,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u72 Z173 72),(R Z4326 u22 22),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1329,Z5966,Z1329,Z1329⟩,⟨(R u108 Z2251 108),Z7084,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3239⟩,⟨⟨Z512,Z4630,Z512,Z512⟩,⟨(R Z1494 u85 85),(R (R Z6387 u52 52) u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2490 57),Z7256,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩,⟨⟨(R u80 Z755 80),(R (R Z5131 u78 78) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1648 80),(R Z6766 u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2800,Z7565,Z2800,Z2800⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),(R (R Z5505 u22 22) u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1999 101),(R Z6960 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3052⟩,⟨⟨(R u72 Z285 72),(R Z4406 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1365 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7126,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3268⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4702,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1524 u22 22),Z6610,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2584,Z7315,Z2584,Z2584⟩,Z3447⟩,⟨⟨(R u1 Z836 1),(R (R Z5175 u78 78) u112 112),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1762 u97 97),(R Z6810 u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2845,(R (R (R Z7627 u52 52) u85 85) u116 116),Z2845,Z2845⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z5689 u56 56) u112 112),Z1148,Z1148⟩,⟨Z2086,Z7000,Z2086,Z2086⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4470,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1393 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2348 46),(R (R Z7167 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R Z3311 u112 112)⟩,⟨⟨Z640,(R Z5072 u78 78),Z640,Z640⟩,⟨Z1553,(R (R Z6694 u52 52) u116 116),Z1553,Z1553⟩,⟨Z2700,Z7374,Z2700,Z2700⟩,Z3545⟩,⟨⟨Z910,(R Z5316 u22 22),Z910,Z910⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6860,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7746,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4258,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z5848 u56 56) u112 112),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2147 108),(R Z7040 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3195⟩,⟨⟨Z463,Z4550,Z463,Z463⟩,⟨(R u91 Z1425 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R (R Z7211 u52 52) u116 116),Z2406,Z2406⟩,Z3339⟩,⟨⟨(R u46 Z681 46),(R (R Z5099 u22 22) u78 78),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1591 91),Z6738,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7523,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3593⟩,⟨⟨Z930,(R Z5412 u56 56),Z930,Z930⟩,⟨(R u101 Z1889 101),Z6896,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2940 121),Z7817,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R Z5471 u22 22),Z992,Z992⟩,⟨(R u37 Z1961 37),Z6929,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4343 u22 22) u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1345,Z5985,Z1345,Z1345⟩,⟨(R u108 Z2258 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3247⟩,⟨⟨(R u91 Z544 91),Z4646,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),(R Z6429 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2525 121),Z7270,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3413⟩,⟨⟨(R u80 Z760 80),(R (R Z5141 u78 78) u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6776,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2804,(R (R (R Z7593 u52 52) u85 85) u116 116),Z2804,Z2804⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u22 22),(R Z5528 u56 56),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z6967 u52 52) u85 85) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z322 u8 8),Z4422,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1379 91),Z6022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z7134,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3276⟩,⟨⟨(R u80 Z596 80),Z4722,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1530,(R (R Z6616 u52 52) u116 116),Z1530,Z1530⟩,⟨(R Z2588 u116 116),(R (R (R Z7328 u52 52) u85 85) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3467⟩,⟨⟨(R u65 Z859 65),(R Z5181 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6816 u85 85),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2852,(R Z7631 u85 85),Z2852,Z2852⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4186 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1156 24),(R Z5737 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u121 Z2102 121),Z7014,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨(R u1 Z417 1),(R Z4486 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1397 27),Z6102,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7174,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R Z3315 u112 112)⟩,⟨⟨Z660,(R (R Z5081 u78 78) u112 112),Z660,Z660⟩,⟨(R u27 Z1560 27),Z6721,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2710 37),Z7391,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3551⟩,⟨⟨Z916,(R Z5325 u22 22),Z916,Z916⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6876,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u57 Z2920 57),Z7761,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4275,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5852 u112 112),Z1254,Z1254⟩,⟨(R Z2168 u110 110),(R (R Z7049 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨Z481,Z4578,Z481,Z481⟩,⟨(R u91 Z1430 91),(R Z6241 u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u112 112),(R Z7216 u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3353⟩,⟨⟨(R u46 Z691 46),(R Z5106 u78 78),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1598 91),Z6746,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2780,Z7529,Z2780,Z2780⟩,Z3613⟩,⟨⟨Z934,(R (R Z5427 u22 22) u56 56),Z934,Z934⟩,⟨(R u101 Z1895 101),Z6900,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2945 121),Z7846,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R Z5479 u22 22),Z1003,Z1003⟩,⟨(R u37 Z1974 37),Z6948,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4359 u22 22),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1351,Z5997,Z1351,Z1351⟩,⟨(R u108 Z2269 108),(R Z7099 u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3258⟩,⟨⟨(R u91 Z557 91),(R Z4662 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1504,Z1504⟩,⟨Z2541,Z7286,Z2541,Z2541⟩,Z3433⟩,⟨⟨Z770,(R Z5154 u78 78),Z770,Z770⟩,⟨(R Z1734 u38 38),Z6798,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2829 u56 56),(R (R (R Z7608 u52 52) u85 85) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,(R Z5582 u56 56),Z1139,Z1139⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6982,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z334 72),Z4438,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1383 91),(R Z6052 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R (R Z7148 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4914 u78 78) u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1541,(R (R Z6674 u52 52) u116 116),Z1541,Z1541⟩,⟨(R Z2593 u116 116),Z7348,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3491⟩,⟨⟨Z883,(R Z5190 u78 78),Z883,Z883⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6837,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2856,(R (R Z7723 u52 52) u116 116),Z2856,Z2856⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,(R Z5784 u56 56),Z1194,Z1194⟩,⟨Z2117,Z7029,Z2117,Z2117⟩,Z3173⟩,⟨⟨(R u65 Z437 65),Z4510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1401 27),(R (R Z6156 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z7183,Z2389,Z2389⟩,Z3321⟩,⟨⟨(R Z668 u78 78),(R (R Z5088 u22 22) u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1570 27),Z6728,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2720 37),(R Z7491 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3570⟩,⟨⟨Z922,(R Z5336 u56 56),Z922,Z922⟩,⟨(R u108 Z1862 108),(R (R Z6880 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2931 121),(R (R Z7765 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4290,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5871 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z7055 u85 85),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R Z3209 u110 110)⟩,⟨⟨Z499,(R Z4594 u112 112),Z499,Z499⟩,⟨Z1461,(R (R Z6277 u52 52) u116 116),Z1461,Z1461⟩,⟨(R Z2433 u112 112),(R (R (R Z7223 u52 52) u85 85) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3375⟩,⟨⟨Z742,(R Z5117 u78 78),Z742,Z742⟩,⟨(R u24 Z1617 24),Z6753,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2792,Z7543,Z2792,Z2792⟩,Z3618⟩,⟨⟨(R u27 Z945 27),(R Z5440 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z6907,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2950 57),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4062 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5492 u22 22) u112 112),Z1029,Z1029⟩,⟨(R u101 (R u99 Z1995 99) 101),(R (R Z6955 u52 52) u116 116),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4378,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1355,Z6010,Z1355,Z1355⟩,⟨(R u108 Z2273 108),(R Z7105 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3263⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4682,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1512,Z6527,Z1512,Z1512⟩,⟨(R Z2563 u52 52),Z7291,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3439⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5165 u78 78) u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1756,Z6804,Z1756,Z1756⟩,⟨Z2833,(R (R (R Z7623 u52 52) u85 85) u116 116),Z2833,Z2833⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4134 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5628 u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),Z6996,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4454 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1388 91),Z6082,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2339 46),(R (R Z7163 u52 52) u116 116),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3301⟩,⟨⟨(R u80 Z608 80),(R (R Z5058 u22 22) u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1549 u78 78),(R (R Z6690 u52 52) u116 116),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z7358 u52 52) u116 116),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,Z3517⟩,⟨⟨(R Z904 u22 22),(R (R Z5294 u56 56) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6845,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2888,(R (R Z7729 u52 52) u116 116),Z2888,Z2888⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4242,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z5839 u56 56) u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u46 Z2134 46),(R (R Z7033 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3180⟩,⟨⟨(R u65 Z450 65),(R Z4526 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z6201,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2400,Z7204,Z2400,Z2400⟩,Z3326⟩,⟨⟨Z677,(R (R Z5092 u22 22) u78 78),Z677,Z677⟩,⟨(R u91 Z1584 91),Z6732,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),(R Z7499 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3577⟩,⟨⟨Z926,Z5388,Z926,Z926⟩,⟨(R u37 Z1882 37),(R Z6888 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2935 121),Z7811,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3811⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4306,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5961,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),Z7065,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3219⟩,⟨⟨(R Z508 u78 78),Z4610,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1476,(R Z6349 u85 85),Z1476,Z1476⟩,⟨Z2443,(R (R Z7244 u52 52) u116 116),Z2443,Z2443⟩,Z3382⟩,⟨⟨(R u80 Z751 80),(R Z5124 u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1636,(R (R Z6760 u52 52) u116 116),Z1636,Z1636⟩,⟨Z2796,Z7560,Z2796,Z2796⟩,Z3633⟩,⟨⟨(R u91 Z970 91),(R Z5452 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1934 101),Z6914,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2956 57),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,(R Z5462 u22 22),Z985,Z985⟩,⟨(R Z1957 u110 110),Z6924,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z184 72),(R Z4327 u22 22),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1330,(R Z5977 u85 85),Z1330,Z1330⟩,⟨(R u108 Z2252 108),Z7085,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3240⟩,⟨⟨(R u27 Z518 27),(R Z4634 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1495 u85 85),(R (R Z6388 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2493 57),Z7267,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3390⟩,⟨⟨(R u80 Z757 80),(R Z5132 u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1651 80),Z6771,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2801,(R (R (R Z7584 u52 52) u85 85) u116 116),Z2801,Z2801⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5506 u22 22),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z2000 101),(R Z6961 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z298 u78 78),(R Z4407 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1372 27),Z6017,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7129,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3270⟩,⟨⟨(R u80 Z592 80),(R Z4710 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1525 u22 22),(R (R Z6613 u52 52) u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2585,(R (R Z7316 u52 52) u116 116),Z2585,Z2585⟩,Z3449⟩,⟨⟨(R u1 Z842 1),(R (R Z5176 u78 78) u112 112),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1763 u97 97),(R Z6813 u85 85),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2847,(R (R (R Z7628 u52 52) u85 85) u116 116),Z2847,Z2847⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4174 u56 56) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1151 24),(R (R Z5734 u56 56) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u121 Z2093 121),Z7011,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4474,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1394,(R (R Z6087 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7168 u52 52) u116 116),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3312⟩,⟨⟨Z642,(R (R Z5073 u22 22) u78 78),Z642,Z642⟩,⟨(R u27 Z1554 27),(R (R Z6698 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z7375,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩,⟨⟨Z911,(R Z5318 u22 22),Z911,Z911⟩,⟨(R u99 Z1848 99),Z6861,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2909 u88 88),Z7747,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4262,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z5849 u56 56) u112 112),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2157 108),Z7042,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3197⟩,⟨⟨Z471,Z4554,Z471,Z471⟩,⟨(R u91 Z1427 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,Z7212,Z2407,Z2407⟩,Z3341⟩,⟨⟨Z688,(R (R Z5100 u22 22) u78 78),Z688,Z688⟩,⟨(R u91 Z1592 91),Z6743,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7526,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3598⟩,⟨⟨Z931,(R Z5413 u56 56),Z931,Z931⟩,⟨(R u101 Z1891 101),(R (R Z6897 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2941 121),(R (R Z7843 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z995 24),(R Z5473 u22 22),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1962 37),Z6930,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4346 u22 22),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1347,Z5989,Z1347,Z1347⟩,⟨(R u108 Z2259 108),Z7093,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3251⟩,⟨⟨(R u91 Z550 91),(R Z4650 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R Z6431 u85 85),Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z7271,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3415⟩,⟨⟨Z764,(R (R Z5144 u56 56) u78 78),Z764,Z764⟩,⟨Z1712,Z6778,Z1712,Z1712⟩,⟨Z2805,(R Z7594 u85 85),Z2805,Z2805⟩,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4102,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1066 u22 22),(R Z5538 u56 56),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6968 u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z323 u8 8),Z4426,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1380 91),Z6030,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z7135,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3277⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4726,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1535,Z6618,Z1535,Z1535⟩,⟨(R Z2589 u116 116),(R Z7329 u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3477⟩,⟨⟨(R u65 Z866 65),(R (R Z5187 u56 56) u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6817 u85 85),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2853,(R (R Z7693 u52 52) u116 116),Z2853,Z2853⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),(R Z5747 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2106 121),Z7015,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨(R u1 Z424 1),(R Z4498 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1398 27),Z6138,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7177,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,(R Z3316 u112 112)⟩,⟨⟨Z663,(R Z5082 u78 78),Z663,Z663⟩,⟨(R u27 Z1564 27),Z6723,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),(R (R Z7392 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3563⟩,⟨⟨Z918,(R Z5326 u22 22),Z918,Z918⟩,⟨(R u108 Z1855 108),Z6877,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2928 57),Z7762,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4278,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5858 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z7050,Z2170,Z2170⟩,Z3206⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨Z1446,Z6249,Z1446,Z1446⟩,⟨(R Z2430 u112 112),(R Z7217 u85 85),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3359⟩,⟨⟨Z724,(R (R Z5111 u56 56) u78 78),Z724,Z724⟩,⟨Z1603,Z6748,Z1603,Z1603⟩,⟨Z2784,Z7530,Z2784,Z2784⟩,Z3614⟩,⟨⟨Z935,(R Z5431 u22 22),Z935,Z935⟩,⟨(R u101 Z1896 101),Z6901,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2946,(R (R Z7849 u52 52) u116 116),Z2946,Z2946⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3888,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1006 24),(R (R Z5488 u22 22) u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 (R u99 Z1985 99) 101),Z6949,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4362 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1352,Z5998,Z1352,Z1352⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z7102 u85 85),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3259⟩,⟨⟨(R u91 Z558 91),(R Z4666 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R Z6442 u85 85),Z1506,Z1506⟩,⟨Z2547,(R (R Z7287 u52 52) u116 116),Z2547,Z2547⟩,Z3434⟩,⟨⟨Z776,(R Z5155 u78 78),Z776,Z776⟩,⟨(R Z1735 u38 38),Z6801,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2830 u56 56),(R Z7609 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R Z5583 u56 56),Z1140,Z1140⟩,⟨(R u72 Z2044 72),(R (R Z6988 u52 52) u116 116),(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z335 72),(R Z4442 u112 112),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1384 91),Z6061,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z7149,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3291⟩,⟨⟨Z605,(R (R Z4962 u22 22) u56 56),Z605,Z605⟩,⟨Z1544,(R (R Z6675 u52 52) u116 116),Z1544,Z1544⟩,⟨Z2594,(R (R Z7349 u52 52) u116 116),Z2594,Z2594⟩,Z3495⟩,⟨⟨Z887,(R Z5191 u78 78),Z887,Z887⟩,⟨Z1818,Z6840,Z1818,Z1818⟩,⟨Z2857,Z7725,Z2857,Z2857⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5796 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u46 Z2122 46),Z7030,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u65 Z441 65),Z4514,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),Z6162,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2391,(R (R Z7184 u52 52) u116 116),Z2391,Z2391⟩,Z3322⟩,⟨⟨(R Z669 u78 78),(R (R Z5089 u22 22) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1571 27),Z6729,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2729 101),(R Z7493 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩,⟨⟨Z923,(R Z5369 u56 56),Z923,Z923⟩,⟨(R u37 Z1879 37),Z6881,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2932 121),(R (R Z7808 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3791⟩⟩,⟨⟨⟨Z141,Z4294,Z141,Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5954,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),Z7057,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3210 u110 110)⟩,⟨⟨Z501,Z4598,Z501,Z501⟩,⟨Z1467,(R (R Z6278 u52 52) u116 116),Z1467,Z1467⟩,⟨Z2434,(R Z7224 u85 85),Z2434,Z2434⟩,Z3376⟩,⟨⟨Z744,(R (R Z5120 u78 78) u112 112),Z744,Z744⟩,⟨(R u24 Z1621 24),Z6754,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2793,Z7544,Z2793,Z2793⟩,Z3619⟩,⟨⟨(R u27 Z954 27),(R Z5441 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z6909,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2953 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R (R Z5493 u22 22) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6956,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4386,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1356,(R (R Z6013 u52 52) u116 116),Z1356,Z1356⟩,⟨(R (R u108 Z2274 108) u112 112),Z7118,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3264⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4686,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1513,Z6538,Z1513,Z1513⟩,⟨Z2573,Z7309,Z2573,Z2573⟩,Z3441⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5171 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1759 u97 97),Z6805,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2837,(R Z7624 u85 85),Z2837,Z2837⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4138 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5634 u56 56) u112 112),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2058 u112 112),(R (R Z6997 u52 52) u116 116),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4458,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1389 91),Z6083,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2341 46),Z7164,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3303⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z5059 u78 78),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1550 u78 78),(R (R Z6691 u52 52) u116 116),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u99 Z2632 99),Z7360,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3519⟩,⟨⟨(R Z905 u22 22),(R Z5313 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z6846,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2893,Z7743,Z2893,Z2893⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4246,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),(R Z5841 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u46 Z2135 46),Z7034,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3186⟩,⟨⟨Z455,(R Z4538 u56 56),Z455,Z455⟩,⟨(R u91 Z1422 91),Z6202,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7205,Z2401,Z2401⟩,Z3327⟩,⟨⟨(R u46 Z678 46),(R (R Z5093 u22 22) u78 78),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1585 91),Z6734,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),Z7512,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3578⟩,⟨⟨Z927,(R Z5397 u112 112),Z927,Z927⟩,⟨(R u37 Z1883 37),Z6890,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2937 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4310,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1307,Z5962,Z1307,Z1307⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7066,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3221⟩,⟨⟨Z509,Z4614,Z509,Z509⟩,⟨Z1477,Z6357,Z1477,Z1477⟩,⟨(R u46 Z2449 46),Z7249,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3384⟩,⟨⟨(R u80 Z752 80),(R Z5125 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1642 80),Z6761,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2797,(R (R Z7561 u52 52) u116 116),Z2797,Z2797⟩,Z3635⟩,⟨⟨(R u91 Z971 91),(R Z5455 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1935 101),Z6915,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2973 121),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30134 ok30134)
