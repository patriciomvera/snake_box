import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s16991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991674909655092) (lf 57349) (lf 57349)) (node (lf 12953526441) (lf 882808886426894396) (lf 12953526441) (lf 12953526441)) (lf 107598678076771388835266596) (lf 3350935)) (node (node (lf 117110136283283) (lf 8412553066105004310580) (lf 117110136283283) (lf 117110136283283)) (lf 17248559295) (lf 140203907735759) (lf 3539327)) (node (node (lf 10551960982613777399830) (lf 140749501890640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15906480325) (lf 16980599003) (lf 954870335466537012)) (node (node (lf 15906349229) (lf 7231862348601457147924) (lf 15906349229) (lf 15906349229)) (lf 117661972889752) (lf 141304224686273) (lf 7822257240352062128152))) (node (node (node (lf 1597587) (lf 1144024267790205000) (lf 1597587) (lf 1597587)) (node (lf 68723839311931) (lf 9445723861019995635772) (lf 68723839311931) (lf 68723839311931)) (lf 1108016365720846534) (lf 3211601)) (node (node (lf 14429642899) (lf 1135039060378615872) (lf 14429642899) (lf 14429642899)) (lf 125908377215173) (lf 2056437) (lf 92369446264860)) (node (node (lf 303139) (lf 990876586591076366) (lf 303139) (lf 303139)) (lf 14966972615) (lf 139105067180253) (lf 1116999922857476160)) (node (node (lf 2490432) (lf 1062930883168305172) (lf 2490432) (lf 2490432)) (lf 16846119067) (lf 3211529) (lf 1116985077034582044))) (node (node (node (lf 1105927) (lf 138554572603516) (lf 1105927) (lf 1105927)) (node (lf 139101174472885) (lf 8707863109667572662340) (lf 139101174472885) (lf 139101174472885)) (lf 16846266603) (lf 3514795)) (node (node (lf 837756402579759250) (lf 107764152565774) (lf 837756402579759250) (lf 837756402579759250)) (lf 1646665) (lf 8389566565) (lf 954870333990141982)) (node (node (lf 125906229469349) (lf 990895278289027086) (lf 125906229469349) (lf 125906229469349)) (lf 1744981) (lf 2089087) (lf 1117010368419266646)) (node (node (lf 6936804533563976614036) (lf 9445615755937240875034) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1135028616763703452) (lf 3244315) (lf 1116985077168799774))) (node (node (node (lf 1216014782356905990) (lf 109962706288712) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8523341855) (lf 1062971565098647632) (lf 8523341855) (lf 8523341855)) (lf 139104396091597) (lf 3375481)) (node (node (lf 103914386186389) (lf 1112518862949941308) (lf 103914386186389) (lf 103914386186389)) (lf 745539) (lf 1040503) (lf 136352529449080)) (node (node (lf 15503581351) (lf 1071965570347876366) (lf 15503581351) (lf 15503581351)) (lf 1761367) (lf 70927023808577) (lf 136355549569144)) (node (node (lf 1564839) (lf 891802891542118436) (lf 1564839) (lf 1564839)) (lf 70925010329681) (lf 3211569) (lf 16107536552)))) (node (node (node (node (lf 286739) (lf 1035930180151722042) (lf 286739) (lf 286739)) (node (lf 1531963) (lf 9445615774628938547260) (lf 1531963) (lf 1531963)) (lf 134706081079493) (lf 3178821)) (node (node (lf 117110136348821) (lf 9371846808334429126708) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 8855513644349823500462) (lf 878288798956634136)) (node (node (lf 14966841503) (lf 882786895388639246) (lf 14966841503) (lf 14966841503)) (lf 1941709) (lf 17114816699) (lf 1135014320561684532)) (node (node (lf 909359) (lf 8191093040436098662420) (lf 909359) (lf 909359)) (lf 1794139) (lf 1157563659344281792) (lf 9297996766251510611992))) (node (node (node (lf 172037) (lf 126455112319072) (lf 172037) (lf 172037)) (node (lf 35738221977629) (lf 891820483728162884) (lf 35738221977629) (lf 35738221977629)) (lf 8121016421) (lf 3342673)) (node (node (lf 1261038683667218452) (lf 1135017065582428232) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 8412670172895966150788) (lf 2023603) (lf 878307490923020316)) (node (node (lf 1017911383462019235) (lf 846766893925957646) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 53331750412361) (lf 141304224653533) (lf 963880284506996808)) (node (node (lf 1532083) (lf 8781641052375011262484) (lf 1532083) (lf 1532083)) (lf 68725987057749) (lf 3162383) (lf 837764099160358940))) (node (node (node (lf 13355901063) (lf 864790096044884020) (lf 13355901063) (lf 13355901063)) (node (lf 139100905971885) (lf 990900775847329862) (lf 139100905971885) (lf 139100905971885)) (lf 200118431989860) (lf 3178861)) (node (node (lf 1286173) (lf 120958292295694) (lf 1286173) (lf 1286173)) (lf 5436416071) (lf 7852433461) (lf 1144021518340046878)) (node (node (lf 6641602578041397330052) (lf 1153024867290284046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295916741) (lf 115457138711704186634616894) (lf 126456924258400)) (node (node (lf 9002857884217955877012) (lf 1062934181703188506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1826911) (lf 3440927) (lf 1144008873956327454))) (node (node (node (lf 1812111379) (lf 117659287683158) (lf 1812111379) (lf 1812111379)) (lf 17114341567) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 121508719730843) (lf 107764152664132) (lf 121508719730843) (lf 121508719730843)) (lf 1695949) (lf 2089207) (lf 13087637600)) (node (node (lf 11342758052) (lf 129749620490254) (lf 11342758052) (lf 11342758052)) (lf 14967038103) (lf 70926889394241) (lf 1144050657881211000)) (node (node (lf 9076653869361316282518) (lf 990882084149657636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040483) (lf 3326257) (lf 900815594260594734)))) (node (node (node (node (lf 1106053) (lf 900825489865244736) (lf 1106053) (lf 1106053)) (node (lf 855787295844221082) (lf 8781541995173441486908) (lf 855787295844221082) (lf 855787295844221082)) (lf 1099008066820260036) (lf 3293509)) (node (node (lf 7822230220957885309074) (lf 9150620990736868098106) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1630403) (lf 141303419363565) (lf 878304192119652376)) (node (node (lf 12953313433) (lf 999880487445102606) (lf 12953313433) (lf 12953313433)) (lf 7449747535) (lf 70926889492573) (lf 1144021520219095098)) (node (node (lf 130854635823270) (lf 8707709960891962720276) (lf 130854635823270) (lf 130854635823270)) (lf 14967087323) (lf 3293443) (lf 810740302372831260))) (node (node (node (lf 4630683653) (lf 139649252048992) (lf 4630683653) (lf 4630683653)) (node (lf 11658900736126696767516) (lf 9445624786226239815748) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 197918938923080) (lf 3424599)) (node (node (lf 32437673631771) (lf 9372081006510169096264) (lf 32437673631771) (lf 32437673631771)) (lf 98531217821732469624815622) (lf 1859795) (lf 1026927927893983260)) (node (node (lf 1315106069256880132) (lf 990882084149297166) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 184724396580942) (lf 139104664527037) (lf 131954818703432)) (node (node (lf 33538661720085) (lf 8781388854094412939290) (lf 33538661720085) (lf 33538661720085)) (lf 12839492374438441861204) (lf 3326223) (lf 9150422815860589019164))) (node (node (node (lf 145140366753796) (lf 864793394579767354) (lf 145140366753796) (lf 145140366753796)) (node (lf 9298023808193998979228) (lf 1153030364848586822) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507057873125) (lf 3309933)) (node (node (lf 51131384569877) (lf 135805524606990) (lf 51131384569877) (lf 51131384569877)) (lf 5436416069) (lf 16712114357) (lf 107215269986368)) (node (node (lf 8412526040113556504708) (lf 999906875724562446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16443482325) (lf 9445881521099734106302) (lf 139651063988320)) (node (node (lf 1515699) (lf 8707709969688055742500) (lf 1515699) (lf 1515699)) (lf 69825364418591) (lf 3227941) (lf 8486340030305348829214))) (node (node (node (lf 7748434236364146507923) (lf 139649520484448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226783) (lf 9298226494919463764140) (lf 3391869)) (node (node (lf 1548445) (lf 108863664291910) (lf 1548445) (lf 1548445)) (lf 1695939) (lf 13872528070710259515448) (lf 138551552737404)) (node (node (lf 7181131811) (lf 1062970465587003406) (lf 7181131811) (lf 7181131811)) (lf 14430150857) (lf 141304359002361) (lf 783718704340123672)) (node (node (lf 8120639541) (lf 1153011673150914596) (lf 8120639541) (lf 8120639541)) (lf 15772442787) (lf 3506485) (lf 1035923583081955374)))) (node (node (node (node (lf 1204359) (lf 1035937876733116488) (lf 1204359) (lf 1204359)) (node (lf 1126004372998078618) (lf 1062952873400860732) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449927751) (lf 3162443)) (node (node (lf 2080579607) (lf 9371846814931498893376) (lf 2080579607) (lf 2080579607)) (lf 55531042054213) (lf 17181843692) (lf 107212585041944)) (node (node (lf 1581213) (lf 846761396367736846) (lf 1581213) (lf 1581213)) (lf 5302181903) (lf 114852675792889672658419772) (lf 107215269396544)) (node (node (lf 20401618990) (lf 8781532965983954173972) (lf 20401618990) (lf 20401618990)) (lf 14967070931) (lf 3514795) (lf 92369446502428))) (node (node (node (lf 1613957) (lf 1135032461698236516) (lf 1613957) (lf 1613957)) (node (lf 103916399599773) (lf 1071964470836330564) (lf 103916399599773) (lf 103916399599773)) (lf 893035) (lf 3342685)) (node (node (lf 10404369013426366930962) (lf 1144052852273938528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8486466157489772093634) (lf 8389599349) (lf 1135014318951071772)) (node (node (lf 125906229436579) (lf 1153011673150554126) (lf 125906229436579) (lf 125906229436579)) (lf 14698586323) (lf 9445872513900345000124) (lf 116561319559252)) (node (node (lf 101716973625493) (lf 8117450182627737239578) (lf 101716973625493) (lf 101716973625493)) (lf 12839492374438441811996) (lf 3408153) (lf 837761900271321118))) (node (node (node (lf 1417373) (lf 105564659777600) (lf 1417373) (lf 1417373)) (node (lf 8523358271) (lf 9445732873716808532038) (lf 8523358271) (lf 8523358271)) (lf 139104127639725) (lf 3285391)) (node (node (lf 1286299) (lf 882803944261713956) (lf 1286299) (lf 1286299)) (lf 13490503876) (lf 16443547861) (lf 13087604832)) (node (node (lf 11745435815) (lf 108857020432398) (lf 11745435815) (lf 11745435815)) (lf 16443416725) (lf 70927023841401) (lf 131956831969382)) (node (node (lf 2023609) (lf 8191237164420267802660) (lf 2023609) (lf 2023609)) (lf 1144036915530088606) (lf 3195179) (lf 98967590600756))) (node (node (node (lf 46731190542357) (lf 7379535397975390371892) (lf 46731190542357) (lf 46731190542357)) (lf 4362575929) (lf 13503516619794991923246) (lf 3359103)) (node (node (lf 14832345237) (lf 122057803939920) (lf 14832345237) (lf 14832345237)) (lf 1925315) (lf 8523849851) (lf 107214061436974)) (node (node (lf 163834346553378) (lf 1153043558988234766) (lf 163834346553378) (lf 163834346553378)) (lf 16711852233) (lf 141304358969537) (lf 92369178066968)) (node (node (lf 12953526453) (lf 8781650068370359042084) (lf 12953526453) (lf 12953526453)) (lf 7315693637) (lf 3359035) (lf 837768498012176436))))) (node (node (node (node (node (lf 286725) (lf 900822191330361402) (lf 286725) (lf 286725)) (node (lf 16711688377) (lf 8117450201319434911804) (lf 16711688377) (lf 16711688377)) (lf 130307497681093) (lf 3408193)) (node (node (lf 99516339658901) (lf 8486340042399976734772) (lf 99516339658901) (lf 99516339658901)) (lf 17248559293) (lf 140203907735727) (lf 3211649)) (node (node (lf 12819095707) (lf 693635708220506126) (lf 12819095707) (lf 12819095707)) (lf 1679557) (lf 16980598971) (lf 107214464090164)) (node (node (lf 129754989961380) (lf 7305649324896429572116) (lf 129754989961380) (lf 129754989961380)) (lf 136353804877976) (lf 141303956250817) (lf 7896044216647034552344))) (node (node (node (lf 1597603) (lf 116559507619924) (lf 1597603) (lf 1597603)) (node (lf 33539064504349) (lf 9445732868219250393148) (lf 33539064504349) (lf 33539064504349)) (lf 1108016365720846502) (lf 3244369)) (node (node (lf 14429708439) (lf 9371900862525073948744) (lf 14429708439) (lf 14429708439)) (lf 8412670172896167502018) (lf 2007251) (lf 783712101566103580)) (node (node (lf 11208532131) (lf 999883785980035086) (lf 11208532131) (lf 11208532131)) (lf 16040714439) (lf 139105067180221) (lf 1135014321366990912)) (node (node (lf 434227) (lf 1071938082557263892) (lf 434227) (lf 434227)) (lf 9224371956933029675162) (lf 3227913) (lf 1134999475544096796))) (node (node (node (lf 122887) (lf 837765199745728558) (lf 122887) (lf 122887)) (node (lf 106115557073053) (lf 8781650085962545086532) (lf 106115557073053) (lf 106115557073053)) (lf 16040943843) (lf 3539301)) (node (node (lf 981871590655615122) (lf 135802974158862) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535120453701) (lf 8389566549) (lf 107212987695134)) (node (node (lf 125905424130181) (lf 999902477677985806) (lf 125905424130181) (lf 125905424130181)) (lf 51132995510293) (lf 70927023726687) (lf 1135024766928781398)) (node (node (lf 9002857885867424759972) (lf 891797393983979546) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1135028616763637916) (lf 3293467) (lf 1134999475678314526))) (node (node (node (lf 1216014783430647814) (lf 131954818515016) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953575611) (lf 1071978764487606352) (lf 12953575611) (lf 12953575611)) (lf 139104396091565) (lf 3408249)) (node (node (lf 121506572230805) (lf 1153024870713393212) (lf 121506572230805) (lf 121506572230805)) (lf 876611) (lf 974951) (lf 138551552704636)) (node (node (lf 15503515783) (lf 1153030364848504846) (lf 15503515783) (lf 15503515783)) (lf 12618104422856248672278) (lf 70927023611969) (lf 138554572824700)) (node (node (lf 1564823) (lf 8191246171619522560036) (lf 1564823) (lf 1564823)) (lf 70925010313297) (lf 3244337) (lf 810743601713020974)))) (node (node (node (node (lf 548883) (lf 131953878958138) (lf 548883) (lf 548883)) (node (lf 4094124059) (lf 891816085681651772) (lf 4094124059) (lf 4094124059)) (lf 134706081079461) (lf 3195205)) (node (node (lf 117110136283269) (lf 131953475715124) (lf 117110136283269) (lf 117110136283269)) (lf 565315) (lf 9372026984762365821102) (lf 107213659242520)) (node (node (lf 999903581552459926) (lf 891794094777597966) (lf 999903581552459926) (lf 999903581552459926)) (lf 1695823) (lf 16846119099) (lf 1144021519816441908)) (node (node (lf 7449468943) (lf 8707601874500905631764) (lf 7449468943) (lf 7449468943)) (lf 6376104027) (lf 3162371) (lf 131951596666904))) (node (node (node (lf 303109) (lf 16107503712) (lf 303109) (lf 303109)) (node (lf 68723839311925) (lf 8117459212916736180292) (lf 68723839311925) (lf 68723839311925)) (lf 6913040457) (lf 3391829)) (node (node (lf 1253527) (lf 1144024264971386952) (lf 1253527) (lf 1253527)) (lf 1630279) (lf 2056419) (lf 900827138327379996)) (node (node (lf 1351717) (lf 882795691481792526) (lf 1351717) (lf 1351717)) (lf 1513262256791076936) (lf 141304224653501) (lf 109964249792584)) (node (node (lf 1466531) (lf 7231862351899992031258) (lf 1466531) (lf 1466531)) (lf 53332555767837) (lf 3211535) (lf 864785696924631068))) (node (node (node (lf 13356032135) (lf 900818893063913524) (lf 13356032135) (lf 13356032135)) (node (lf 139100905971869) (lf 999907975236288582) (lf 139100905971869) (lf 139100905971869)) (lf 200119438647402) (lf 3195245)) (node (node (lf 33537051025429) (lf 129749620252686) (lf 33537051025429) (lf 33537051025429)) (lf 5436416071) (lf 16980582645) (lf 13087637672)) (node (node (lf 8412526040113757855906) (lf 891820483057057806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 121510330785989) (lf 141304358887647) (lf 16107724896)) (node (node (lf 466967) (lf 1071941381092147226) (lf 466967) (lf 466967)) (lf 69825498701911) (lf 3490079) (lf 6862999530218191224862))) (node (node (node (lf 10134659219) (lf 1144031964640034902) (lf 10134659219) (lf 10134659219)) (lf 12819325103) (lf 9298240007368016167084) (lf 3539321)) (node (node (lf 1286293) (lf 135802840023108) (lf 1286293) (lf 1286293)) (lf 1679555) (lf 2023655) (lf 126456924831846)) (node (node (lf 12349415590) (lf 130849266335758) (lf 12349415590) (lf 12349415590)) (lf 14430036119) (lf 70926620958785) (lf 1144052856904466556)) (node (node (lf 1515577) (lf 999889283538616356) (lf 1515577) (lf 1515577)) (lf 15504023779) (lf 3375413) (lf 954858789789138990)))) (node (node (node (node (lf 1204357) (lf 105564391342144) (lf 1204357) (lf 1204357)) (node (lf 1126004373065261234) (lf 9445624781828193304636) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1099008066820260004) (lf 3342661)) (node (node (lf 7822230218758660702340) (lf 9298276008120105762874) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1728707) (lf 16175186156) (lf 878307490654584856)) (node (node (lf 1581215) (lf 1062930883167813646) (lf 1581215) (lf 1581215)) (lf 5436465167) (lf 70926889492541) (lf 900827140743299136)) (node (node (lf 15973343398) (lf 9445579723841686962196) (lf 15973343398) (lf 15973343398)) (lf 14832853203) (lf 3318163) (lf 837761900137103388))) (node (node (node (lf 4630814725) (lf 1035953269895905380) (lf 4630814725) (lf 4630814725)) (node (lf 106115557187757) (lf 990899676335702084) (lf 106115557187757) (lf 106115557187757)) (lf 197920146882632) (lf 3195229)) (node (node (lf 50031738724379) (lf 131955757416534) (lf 50031738724379) (lf 50031738724379)) (lf 118210990497927) (lf 1859763) (lf 1035935127148740636)) (node (node (lf 10773348927598900822020) (lf 999889283538255886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 184724396580936) (lf 139104664395965) (lf 1117002671837872200)) (node (node (lf 93091568025198314593337380) (lf 846761397710192666) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12839366271999406669852) (lf 3195157) (lf 9297996768450533867548))) (node (node (node (lf 145140366901254) (lf 900822191598796858) (lf 145140366901254) (lf 145140366901254)) (node (lf 4362592315) (lf 8191345269503022563398) (lf 4362592315) (lf 4362592315)) (lf 139104396091627) (lf 3342701)) (node (node (lf 10478164998020038606868) (lf 98416223453204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 598085) (lf 16980549861) (lf 109962437656643)) (node (node (lf 8412526040113757855876) (lf 1062957271447273486) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14832803989) (lf 9445881521099733975230) (lf 131956697751652)) (node (node (lf 1564857) (lf 9445579732637779984420) (lf 1564857) (lf 1564857)) (lf 140202699579551) (lf 3309861) (lf 9150422816960100646942))) (node (node (node (lf 1220629) (lf 9150422825756193669166) (lf 1220629) (lf 1220629)) (lf 17114325167) (lf 9298240007367613317292) (lf 3416479)) (node (node (lf 1810589) (lf 1112510067527876678) (lf 1810589) (lf 1810589)) (lf 1794255) (lf 17249018041) (lf 139651064365182)) (node (node (lf 163831125229602) (lf 1071977664975962126) (lf 163831125229602) (lf 163831125229602)) (lf 14430150809) (lf 141304359002353) (lf 810740302104395800)) (node (node (lf 4362543129) (lf 8191345250811324891172) (lf 4362543129) (lf 4362543129)) (lf 8634112179769926238370) (lf 3522869) (lf 1116988376374771758)))) (node (node (node (node (lf 1335431) (lf 131954818482248) (lf 1335431) (lf 1335431)) (node (lf 1548349) (lf 1071960072789819452) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 3195211)) (node (node (lf 5838675991) (lf 1116998268757999680) (lf 5838675991) (lf 5838675991)) (lf 11953868501719538221060) (lf 958547) (lf 1116999920173121560)) (node (node (lf 1581209) (lf 882790193923571726) (lf 1581209) (lf 1581209)) (lf 7449862223) (lf 114852675792889672658288700) (lf 1026927930309902400)) (node (node (lf 20401618990) (lf 9445615752638705991700) (lf 20401618990) (lf 20401618990)) (lf 16846151899) (lf 3547567) (lf 1026913084487008284))) (node (node (node (lf 11074183301) (lf 131956831748198) (lf 11074183301) (lf 11074183301)) (node (lf 139100906021037) (lf 1153029265336959044) (lf 139100906021037) (lf 139100906021037)) (lf 909419) (lf 3318163)) (node (node (lf 10404369013426501148690) (lf 98416222961678) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7896134315035445444742) (lf 8121131109) (lf 878297595452440606)) (node (node (lf 99517413531813) (lf 882808885621522446) (lf 99517413531813) (lf 99517413531813)) (lf 14698602707) (lf 9445872513899808129212) (lf 131955624009812)) (node (node (lf 103915996881045) (lf 8191237158922709663770) (lf 103915996881045) (lf 103915996881045)) (lf 139103053717661) (lf 3490073) (lf 92369580720158))) (node (node (node (lf 1679533) (lf 1116998272247857216) (lf 1679533) (lf 1679533)) (node (lf 4228341791) (lf 999920069864292432) (lf 4228341791) (lf 4228341791)) (lf 139104396091621) (lf 3309935)) (node (node (lf 12684861595) (lf 98417297195044) (lf 12684861595) (lf 12684861595)) (lf 647235) (lf 16443547829) (lf 125357413171300)) (node (node (lf 11342766215) (lf 990900775847247886) (lf 11342766215) (lf 11342766215)) (lf 134705007206597) (lf 70927023841377) (lf 1117019164512288870)) (node (node (lf 1564851) (lf 8707745998485074772004) (lf 1564851) (lf 1564851)) (lf 1144036915530023070) (lf 3309867) (lf 102266125484090))) (node (node (node (lf 46732801155093) (lf 7822257255745224917044) (lf 46732801155093) (lf 46732801155093)) (lf 8657575997) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 14832607389) (lf 129754385449040) (lf 14832607389) (lf 14832607389)) (lf 1925339) (lf 8389615675) (lf 1135014320159031342)) (node (node (lf 12684992677) (lf 1071986461069115406) (lf 12684992677) (lf 12684992677)) (lf 16711852185) (lf 141304358904001) (lf 1035920283473330200)) (node (node (lf 12416622761) (lf 9445732855025110859812) (lf 12416622761) (lf 12416622761)) (lf 7315693605) (lf 3506491) (lf 900818892795478068))))) (node (node (node (node (node (lf 155655) (lf 102265856458810) (lf 155655) (lf 155655)) (node (lf 12416524441) (lf 8707746011679214305340) (lf 12416524441) (lf 12416524441)) (lf 130307497681061) (lf 3440961)) (node (node (lf 117108525703317) (lf 9150422829054728552500) (lf 117108525703317) (lf 117108525703317)) (lf 17248559289) (lf 9372026984762366017742) (lf 3277185)) (node (node (lf 14966579355) (lf 738671705165299726) (lf 14966579355) (lf 14966579355)) (lf 15906611405) (lf 17114816747) (lf 131954483036212)) (node (node (lf 1433647) (lf 738671708118220820) (lf 1433647) (lf 1433647)) (lf 136353804779672) (lf 9482770506747171700928) (lf 837753100017549336))) (node (node (node (lf 873787397950718084) (lf 131955623788628) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 68723570860085) (lf 9445795918614033694780) (lf 68723570860085) (lf 68723570860085)) (lf 1108012517094375590) (lf 3260753)) (node (node (lf 14429642887) (lf 131954817892424) (lf 14429642887) (lf 14429642887)) (lf 7822338331541218279556) (lf 2007219) (lf 878297595318222876)) (node (node (lf 15235063971) (lf 1062934181702746126) (lf 15235063971) (lf 15235063971)) (lf 16040845519) (lf 139105067049149) (lf 1144021520621748288)) (node (node (lf 483379) (lf 8191345242015231868948) (lf 483379) (lf 483379)) (lf 1810525) (lf 3293449) (lf 783720903631814684))) (node (node (node (lf 581639) (lf 131953073684526) (lf 581639) (lf 581639)) (node (lf 139101174472877) (lf 8781713136357328388164) (lf 139101174472877) (lf 139101174472877)) (lf 16846282987) (lf 3211625)) (node (node (lf 981886983952629915) (lf 12013142030) (lf 981886983952629915) (lf 981886983952629915)) (lf 4899528773) (lf 8389566517) (lf 1116999920575774750)) (node (node (lf 125906229502117) (lf 1062952873400696846) (lf 125906229502117) (lf 125906229502117)) (lf 12544308438262509879316) (lf 115457138711704186634747998) (lf 1144031966183538774)) (node (node (lf 9002857885867424759956) (lf 990876586591518746) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9298154428528259072156) (lf 3326235) (lf 963864888861179934))) (node (node (node (lf 1216014783430770703) (lf 1117002670294368328) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953575599) (lf 1071986461069115472) (lf 12953575599) (lf 12953575599)) (lf 139104127590605) (lf 3424633)) (node (node (lf 12684861595) (lf 1153057306910392380) (lf 12684861595) (lf 12684861595)) (lf 876635) (lf 974935) (lf 139651064332414)) (node (node (lf 101166412513444) (lf 120952453726222) (lf 101166412513444) (lf 101166412513444)) (lf 14967038163) (lf 70926889590881) (lf 139654084452478)) (node (node (lf 2023615) (lf 8781541981979301953572) (lf 2023615) (lf 2023615)) (lf 1585320401457348688) (lf 3260721) (lf 837765199477293102)))) (node (node (node (node (lf 548899) (lf 1116994973444538426) (lf 548899) (lf 548899)) (node (lf 94905178124558541550665754) (lf 8117459208518689669180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307497435301) (lf 3227973)) (node (node (lf 6641530511650192507012) (lf 9371846811632964010042) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 581699) (lf 9372026984762097385646) (lf 878297595049787416)) (node (node (lf 1302685) (lf 81369229328398) (lf 1302685) (lf 1302685)) (lf 5436465223) (lf 9372081034554964132026) (lf 900827140340645946)) (node (node (lf 7449468943) (lf 7231970434992514236436) (lf 7449468943) (lf 7449468943)) (lf 6241869851) (lf 3195139) (lf 756691609286066204))) (node (node (node (lf 565253) (lf 136350717116512) (lf 565253) (lf 565253)) (node (lf 68723839311901) (lf 8191246189211708604484) (lf 68723839311901) (lf 68723839311901)) (lf 8121016393) (lf 3359063)) (node (node (lf 1253525) (lf 9371972920119112007752) (lf 1253525) (lf 1253525)) (lf 98530627489893313900199942) (lf 2056403) (lf 954870333855924252)) (node (node (lf 1315079680977813508) (lf 891802890870751246) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 1513262256791076936) (lf 141304224522429) (lf 1026930679290298440)) (node (node (lf 1466515) (lf 7305649328194964455450) (lf 1466515) (lf 1466515)) (lf 68725987057693) (lf 3244303) (lf 6862999529118679597084))) (node (node (node (lf 108862792450183) (lf 98967590010932) (lf 108862792450183) (lf 108862792450183)) (node (lf 9298023808194401632412) (lf 1062958370958999622) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1639378441399517284) (lf 3244397)) (node (node (lf 51129237069845) (lf 129754385448974) (lf 51129237069845) (lf 51129237069845)) (lf 598087) (lf 16712114405) (lf 95668786454574)) (node (node (lf 8412490009117514285188) (lf 107757508788238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121510330785941) (lf 140204578824415) (lf 136352529055840)) (node (node (lf 516119) (lf 7231970443788607258660) (lf 516119) (lf 516119)) (lf 53332690001951) (lf 3178789) (lf 7822257243650597011486))) (node (node (node (lf 10403094675) (lf 136350985551968) (lf 10403094675) (lf 10403094675)) (lf 12819325087) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 12684861589) (lf 1062957276212330564) (lf 12684861589) (lf 12684861589)) (lf 1794253) (lf 2023639) (lf 16107724972)) (node (node (lf 12349415588) (lf 140746078945294) (lf 12349415588) (lf 12349415588)) (lf 122609976631495) (lf 14167680482238421467200) (lf 6862891440528599253016)) (node (node (lf 4362543157) (lf 1062939679261327396) (lf 4362543157) (lf 4362543157)) (lf 15772475619) (lf 3391797) (lf 95668786692142)))) (node (node (node (node (lf 1335429) (lf 131954281611328) (lf 1335429) (lf 1335429)) (node (lf 9224227824150620029082) (lf 990895278289190972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099004218327990436) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 1080973874617188416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1859779) (lf 140753663541484) (lf 900827138058944536)) (node (node (lf 1286297) (lf 1071938082556772366) (lf 1286297) (lf 1286297)) (lf 6375989319) (lf 70926889361469) (lf 954870336271843392)) (node (node (lf 15973466287) (lf 882786896194338836) (lf 15973466287) (lf 15973466287)) (lf 16846135515) (lf 3326211) (lf 900812294920405020))) (node (node (node (lf 1220741) (lf 131956697530468) (lf 1220741) (lf 1220741)) (node (lf 139101174472891) (lf 999906875724660804) (lf 139101174472891) (lf 139101174472891)) (lf 1925227) (lf 3277149)) (node (node (lf 10404368998033204142098) (lf 1135043453861691488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 127007083520135) (lf 9224480056518695862450) (lf 131954482839580)) (node (node (lf 1315106070263537668) (lf 1062939679260966926) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 5839167571) (lf 139104127525053) (lf 1135017070347386952)) (node (node (lf 93091568025198314593337364) (lf 9445579727140221845530) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12839492374438441861148) (lf 3277077) (lf 9371846795140289593372))) (node (node (node (lf 145140366901252) (lf 1135009372222488634) (lf 145140366901252) (lf 145140366901252)) (node (lf 4362592303) (lf 8781641079862801956934) (lf 4362592303) (lf 4362592303)) (lf 139104127639781) (lf 3211631)) (node (node (lf 1279072875734867988) (lf 98416626106394) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 663625) (lf 16980549845) (lf 109964250382408)) (node (node (lf 6912598055) (lf 1071964470836232206) (lf 6912598055) (lf 6912598055)) (lf 16443416773) (lf 9445881518900173848766) (lf 1117018065000661092)) (node (node (lf 1515687) (lf 882795692287361060) (lf 1515687) (lf 1515687)) (lf 1144036915530088654) (lf 3326245) (lf 9297996769550045495326))) (node (node (node (lf 29138736029715) (lf 1080973873409228846) (lf 29138736029715) (lf 29138736029715)) (lf 17114325151) (lf 1957999) (lf 3441021)) (node (node (lf 14832607389) (lf 1112519963132674118) (lf 14832607389) (lf 14832607389)) (lf 1925327) (lf 1153058410315284664) (lf 837765192699297838)) (node (node (lf 163834346455074) (lf 1062971565098647566) (lf 163834346455074) (lf 163834346455074)) (lf 16711868617) (lf 141304359002305) (lf 837761899868667928)) (node (node (lf 8120705081) (lf 8781641061171104284708) (lf 8120705081) (lf 8120705081)) (lf 1876069) (lf 3359031) (lf 1135002774884286510)))) (node (node (node (node (lf 1597575) (lf 1117002670025932872) (lf 1597575) (lf 1597575)) (node (lf 35738222026805) (lf 1153024867290447932) (lf 35738222026805) (lf 35738222026805)) (lf 131407143526599) (lf 3342667)) (node (node (lf 5838725143) (lf 1135012667535917120) (lf 5838725143) (lf 5838725143)) (lf 11953940559313576148996) (lf 111830139851395718072385586) (lf 1135014318682636312)) (node (node (lf 105563720745112) (lf 891797393312530446) (lf 105563720745112) (lf 105563720745112)) (lf 6375989263) (lf 114852565098911132447113276) (lf 1035935129564659776)) (node (node (lf 2490414) (lf 891794095449096212) (lf 2490414) (lf 2490414)) (lf 14967070875) (lf 3383707) (lf 1035920283741765660))) (node (node (node (lf 13221666949) (lf 1117019162700349542) (lf 13221666949) (lf 13221666949)) (node (lf 139100906021021) (lf 8191345268403510935620) (lf 139100906021021) (lf 139100906021021)) (lf 16040960235) (lf 3375457)) (node (node (lf 102815008792731) (lf 98417296834574) (lf 102815008792731) (lf 102815008792731)) (lf 8486430125394151096454) (lf 8121131093) (lf 878300893987373086)) (node (node (lf 95119098552453) (lf 891816085010481166) (lf 95119098552453) (lf 95119098552453)) (lf 14430134419) (lf 9335178535360133824700) (lf 1135023667417153620)) (node (node (lf 134702859460757) (lf 8707745992987516633114) (lf 134702859460757) (lf 134702859460757)) (lf 1135028616763703500) (lf 3162395) (lf 1026913084621226014))) (node (node (node (lf 112161730035844) (lf 1135012670757371968) (lf 112161730035844) (lf 112161730035844)) (node (lf 4228243487) (lf 1062970465587003472) (lf 4228243487) (lf 4228243487)) (lf 132507057823949) (lf 3539315)) (node (node (lf 14832345243) (lf 135800692539428) (lf 14832345243) (lf 14832345243)) (lf 745551) (lf 16443416757) (lf 126456924799078)) (node (node (lf 15503532199) (lf 999907975236206606) (lf 15503532199) (lf 15503532199)) (lf 121510330671253) (lf 70927023841345) (lf 1135033563021803622)) (node (node (lf 1466535) (lf 8781532974780047196196) (lf 1466535) (lf 1466535)) (lf 1144036915261587614) (lf 3326251) (lf 11544100960))) (node (node (node (lf 46732801187861) (lf 7896044232040197341236) (lf 46732801187861) (lf 46732801187861)) (lf 11806492703664705601592) (lf 140203907735787) (lf 3408255)) (node (node (lf 1302559) (lf 135805524607056) (lf 1302559) (lf 1302559)) (lf 1053962173398220994) (lf 17114833147) (lf 878307492533633076)) (node (node (lf 130304812884133) (lf 1153051255569743886) (lf 130304812884133) (lf 130304812884133)) (lf 16711753881) (lf 141304224751857) (lf 1116985076766146584)) (node (node (lf 12416622745) (lf 9445795905419894161444) (lf 12416622745) (lf 12416622745)) (lf 6778560549) (lf 3178813) (lf 1035926881616838708))))) (node (node (node (node (node (lf 286727) (lf 1026922980896964666) (lf 286727) (lf 286727)) (node (lf 16711622825) (lf 8781532987974186729532) (lf 16711622825) (lf 16711622825)) (lf 125909316706469) (lf 3522881)) (node (node (lf 117110136316053) (lf 9297996781644673400884) (lf 117110136316053) (lf 117110136316053)) (lf 1153027620231151800) (lf 9372026984762366017710) (lf 878287699444989976)) (node (node (lf 14966579351) (lf 846758097832804366) (lf 14966579351) (lf 14966579351)) (lf 1810637) (lf 17114816731) (lf 1116999922052169780)) (node (node (lf 385039) (lf 8117306064141126238228) (lf 385039) (lf 385039)) (lf 136353670561944) (lf 1157564759124410560) (lf 9150422813661565763608))) (node (node (node (lf 1089541) (lf 1135023665605214292) (lf 1089541) (lf 1089541)) (node (lf 68723570860061) (lf 9445804925813288452156) (lf 68723570860061) (lf 68723570860061)) (lf 1108016365720617126) (lf 3293521)) (node (node (lf 1253401) (lf 1117002666804510792) (lf 1253401) (lf 1253401)) (lf 8412634141899923931268) (lf 2023651) (lf 878300893853155356)) (node (node (lf 15235080355) (lf 1071941381091704846) (lf 15235080355) (lf 15235080355)) (lf 130856783569094) (lf 141304224719085) (lf 954873085252239432)) (node (node (lf 1482931) (lf 8707854076080038838292) (lf 1482931) (lf 1482931)) (lf 53332555817045) (lf 3326217) (lf 810742501396086812))) (node (node (node (lf 4764852231) (lf 837768498280611892) (lf 4764852231) (lf 4764852231)) (node (lf 103915996946589) (lf 9445795923012080205892) (lf 103915996946589) (lf 103915996946589)) (lf 1941613) (lf 3309929)) (node (node (lf 981886983818403986) (lf 16576544782) (lf 981886983818403986) (lf 981886983818403986)) (lf 4899528773) (lf 7852564533) (lf 1135014319085289502)) (node (node (lf 125906229436549) (lf 1071960072789655566) (lf 125906229436549) (lf 125906229436549)) (lf 14832804051) (lf 115457138711704186634747966) (lf 125357412614240)) (node (node (lf 9002839869819446395028) (lf 999883785980477466) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1135028616360984732) (lf 3490077) (lf 94568603975710))) (node (node (node (lf 1204243) (lf 1144024268058640456) (lf 1204243) (lf 1204243)) (lf 12953575583) (lf 139104127590573) (lf 3449251)) (node (node (lf 14832345243) (lf 1112497972765573188) (lf 14832345243) (lf 14832345243)) (lf 1486246157188972610) (lf 2040055) (lf 109964250415176)) (node (node (lf 101166412513444) (lf 122052099571726) (lf 101166412513444) (lf 101166412513444)) (lf 14967038151) (lf 70926889590849) (lf 1135043458626453624)) (node (node (lf 2023591) (lf 9445624768634053771300) (lf 2023591) (lf 2023591)) (lf 1585337444088922204) (lf 3309873) (lf 864786797241565230)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135009371954053178) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105016045559963) (lf 8707755018878469062716) (lf 105016045559963) (lf 105016045559963)) (lf 134705543946405) (lf 3260741)) (node (node (lf 7822122132367603810436) (lf 8486457139288823463994) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1614019) (lf 9372022478413690945710) (lf 878300893584719896)) (node (node (lf 1302681) (lf 990873288056143886) (lf 1302681) (lf 1302681)) (lf 6376005711) (lf 2072701) (lf 1116999922454822970)) (node (node (lf 12752117926) (lf 846758099175309332) (lf 12752117926) (lf 12752117926)) (lf 6376087579) (lf 3227907) (lf 6862900449926877265948))) (node (node (node (lf 2483200005) (lf 138549740404832) (lf 2483200005) (lf 2483200005)) (node (lf 68723570810909) (lf 8781541999571487998020) (lf 68723570810909) (lf 68723570810909)) (lf 8121000009) (lf 3408215)) (node (node (lf 1515673) (lf 9372062992111659581512) (lf 1515673) (lf 1515673)) (lf 98531217785703672605851654) (lf 2056371) (lf 107212853477404)) (node (node (lf 1315106070263537698) (lf 90165322481678) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 184723389923400) (lf 139104664527069) (lf 1035937878545055816)) (node (node (lf 1482805) (lf 738675006653104154) (lf 1482805) (lf 1482805)) (lf 68725718556701) (lf 3293455) (lf 837755299040804892))) (node (node (node (lf 145137145528324) (lf 1135006073687605300) (lf 145137145528324) (lf 145137145528324)) (node (lf 9298010295745849426076) (lf 1071965570347958342) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 200119438647396) (lf 3260781)) (node (node (lf 51131384569883) (lf 129750358917134) (lf 51131384569883) (lf 51131384569883)) (lf 5436416069) (lf 16712114389) (lf 107214464679988)) (node (node (lf 8412526037914533249156) (lf 990899676335603726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832804037) (lf 140203773386943) (lf 138551552344160)) (node (node (lf 93696104730989123072213014) (lf 846766895268331556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69825498701855) (lf 3195173) (lf 837756398552432670))) (node (node (node (lf 14161191059) (lf 138550008840288) (lf 14161191059) (lf 14161191059)) (lf 17114325179) (lf 9298240007368015970476) (lf 3219847)) (node (node (lf 14832345237) (lf 1112519962998456388) (lf 14832345237) (lf 14832345237)) (lf 1925325) (lf 2039929) (lf 136352529481848)) (node (node (lf 3959808035) (lf 999920069864292366) (lf 3959808035) (lf 3959808035)) (lf 9076798001593970114710) (lf 14167680481138641207360) (lf 6862900447727854010392)) (node (node (lf 3825639449) (lf 1071946878650286116) (lf 3825639449) (lf 3825639449)) (lf 15504007331) (lf 3424565) (lf 1026916383827197998)))) (node (node (node (node (lf 1597573) (lf 1026930677478359112) (lf 1597573) (lf 1597573)) (node (lf 1126003273486450842) (lf 999902477678149692) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892455) (lf 3227975)) (node (node (lf 7822230220957885309060) (lf 9150485886046581620800) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1613893) (lf 17181843694) (lf 954870333587488792)) (node (node (lf 12953297049) (lf 1153002877057400846) (lf 12953297049) (lf 12953297049)) (lf 7449731143) (lf 68726792364093) (lf 963877535526600768)) (node (node (lf 130854635823270) (lf 8117450179329202356244) (lf 130854635823270) (lf 130854635823270)) (lf 14832853147) (lf 3416479) (lf 954855490448949276))) (node (node (node (lf 1351813) (lf 1117018063188721764) (lf 1351813) (lf 1351813)) (node (lf 103916399665325) (lf 1062957271447371844) (lf 103916399665325) (lf 103916399665325)) (lf 7449976939) (lf 3293533)) (node (node (lf 10404369013426501156891) (lf 1144050653250650208) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 127008023044231) (lf 2007157) (lf 1116999920441557020)) (node (node (lf 95119098552483) (lf 1071946878649925646) (lf 95119098552483) (lf 95119098552483)) (lf 14430150867) (lf 9445872513900345131196) (lf 1144024269602144328)) (node (node (lf 93091568007182266614972436) (lf 882790194729222170) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12839492372788973043740) (lf 3375385) (lf 810740302507048990))) (node (node (node (lf 1417349) (lf 900825490133680192) (lf 1417349) (lf 1417349)) (node (lf 4362592287) (lf 9445723866517553774662) (lf 4362592287) (lf 4362592287)) (lf 130307900350637) (lf 3244399)) (node (node (lf 10537361557) (lf 135800021450778) (lf 10537361557) (lf 10537361557)) (lf 13490512069) (lf 16980549813) (lf 116561320149076)) (node (node (lf 11342766243) (lf 1153029265336860686) (lf 11342766243) (lf 11342766243)) (lf 14295802005) (lf 2105473) (lf 1135032463510175844)) (node (node (lf 1515671) (lf 8117450188125295378468) (lf 1515671) (lf 1515671)) (lf 1004422578034032798) (lf 3162411) (lf 95669055717422))) (node (node (node (lf 29139004497941) (lf 9371846805035894243374) (lf 29139004497941) (lf 29139004497941)) (lf 1581121) (lf 69826438291503) (lf 3539325)) (node (node (lf 12684861589) (lf 120958292295760) (lf 12684861589) (lf 12684861589)) (lf 1794243) (lf 2056315) (lf 900827139535339566)) (node (node (lf 163834346553390) (lf 1071978764487606286) (lf 163834346553390) (lf 163834346553390)) (lf 14430052505) (lf 141304358969585) (lf 900812294651969560)) (node (node (lf 8120639513) (lf 8707863092075386617892) (lf 8120639513) (lf 8120639513)) (lf 6778806341) (lf 3424567) (lf 1144009974139043886)))) (node (node (node (node (lf 1335443) (lf 1135017068535447624) (lf 1335443) (lf 1335443)) (node (lf 35738222026781) (lf 8707854098070271393852) (lf 35738222026781) (lf 35738222026781)) (lf 131407143297191) (lf 3178833)) (node (node (lf 14429659287) (lf 1144019866924875840) (lf 14429659287) (lf 14429659287)) (lf 11953940565910645915652) (lf 2023669) (lf 878288799225069596)) (node (node (lf 1335331) (lf 84667764260878) (lf 1335331) (lf 1335331)) (lf 7449731087) (lf 141304224768237) (lf 131954483134528)) (node (node (lf 20401618990) (lf 8781541973183208931348) (lf 20401618990) (lf 20401618990)) (lf 14698569883) (lf 3178761) (lf 131952670900252))) (node (node (node (lf 13221798021) (lf 136355549347960) (lf 13221798021) (lf 13221798021)) (node (lf 106115557138605) (lf 9445723865418042146884) (lf 106115557138605) (lf 106115557138605)) (lf 15906726115) (lf 3490145)) (node (node (lf 120409073901723) (lf 103366105989134) (lf 120409073901723) (lf 120409073901723)) (lf 8486466157489704943750) (lf 8121131061) (lf 900827138461597726)) (node (node (lf 125905692598437) (lf 103359462211598) (lf 125905692598437) (lf 125905692598437)) (lf 14698569875) (lf 9445872510601273245884) (lf 117660831187030)) (node (node (lf 134702322458773) (lf 8781532969282489057306) (lf 134702322458773) (lf 134702322458773)) (lf 995415378645057692) (lf 3195163) (lf 1035920283875983390))) (node (node (node (lf 1215997190170861574) (lf 1144019870012129344) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8523341871) (lf 1071977664975962192) (lf 8523341871) (lf 8523341871)) (lf 132507057823917) (lf 3252619)) (node (node (lf 10537361557) (lf 1062952878165819452) (lf 10537361557) (lf 10537361557)) (lf 876623) (lf 991351) (lf 16107724968)) (node (node (lf 15503515811) (lf 1062958370958917646) (lf 15503515811) (lf 15503515811)) (lf 9003002017000365523092) (lf 70927023808609) (lf 1144040762276560998)) (node (node (lf 1466519) (lf 9445615761434799013924) (lf 1466519) (lf 1466519)) (lf 53332690051153) (lf 3178801) (lf 125355869667428))) (node (node (node (lf 83418980840616371454885892) (lf 837768493180338228) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953575613) (lf 140203907735783) (lf 3441023)) (node (node (lf 52228882915343) (lf 130853897093200) (lf 52228882915343) (lf 52228882915343)) (lf 14832738501) (lf 16980599019) (lf 900827139937992756)) (node (node (lf 15906218149) (lf 8117261028144852451348) (lf 15906218149) (lf 15906218149)) (lf 136353804878024) (lf 141304224751809) (lf 6862999526919656341528)) (node (node (lf 16711622837) (lf 7305793462074738245692) (lf 16711622837) (lf 16711622837)) (lf 59930162274341) (lf 3277117) (lf 131953476304948))))))
set_option maxRecDepth 524288 in
private def p16991 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32429d8965019e034448f8b1712190ac602f8319061a25a418b896b062a259c18582df0a76259428b844b0c92193c33686590bae18542ff82b101b20e740628b0b041225b413d823085630c3418c891f056225b413d832885630c3418c8045062e25ac18a896706160b6c2a58b0b07b20bec1b0864b091e105c16682b08c971a0c48f453b8a762c7a277c51709dd1836325866f0c1917a630085e896332c643254337866e12d259ec0b9001205e259dc03501be01b404a401b803605322e5c6410b952ce61d98b378862188202fc05f14160c4c49e45b38c9619bc31040558cde16ca029c0550002014a591c04300a1199e1ad834b166118c603480b88b53199c31842138352084a02fc05f0a1e16a45918b3714960c744ac4b37860e0e4407983c28b53017c18985a9061e0c4c02f850f060e03cc4ae8b3587220f0a599c2fd1663111422184b49647293428b8a488b53257c28b895a816f082c05c405f816e017c505456f8052014202fc2df016e293422586490cda175c2d489590086256418e8a4b05be2c8c2b7817700be270c10480fd01b22cbe1ce80c4965b153c1ed4b2b8a96122a354c69f02261aa2555c2ff15552ca62818212964f0bf4592c29509692c8e0c38958964306bc09a456f85be15ba58dca9f0c912bc616e8af08c9b178c0ce460d8bc20672194c20b046102de16f83130652257c49e844b0c9a197c30686490cda16f4189830f12ba0b6c082891d016e032406780cb12b6242c1c8830715560efc4a5834105a200b414d40b786260c3c4ae8105123a03f416e80b6961b0d3c1df464587220c1c07c8aee89df13bc22546338bae19b42ef44ef961a1922218c66f0c650ca61898311061e0c2c16f82dd09de25844af895d12c624f429d854b0896256c325864d0c9e19bc32f86590bc21914306863507b60bdc17682fb073a247406783b5076e0ca41a0830b033a06142478417153a252c218803907ea0aa2341c2df030a15be10581768a770e4458544ef85be2c6c2258313127a09ec189830f12ba0c444b0864f0cb218d4325866f0d0618842ab830b05ba2c7c4ad853b07c60ec4199856f113a0d0416084ef02360e1a58fc30701e60e441ed83bf0786153429bc4d50a6d2c7613d81a096370c4c4af4b198cde17840d04b1780da0e740614b1586662c4e0d085e70c4d2c4627684e907a92c3e0ee84b308452c0e01683fd0c8f191c14e4637860618dc1898307129d18de31b8303160518de1818637061a0c4c4a54b0d8cda16f405bc20b016d18de31b83670c6e0bb417483d50a960c0c188831312a92c2e2a583da960b063c24744f389e60e1231bc30316090a16328863685030a0414281e8961306b40d58024960f143c2254b05861e0c4c4a84b0386260f8c4ab45e78c76179a580c01315ff0c2402e4afd807a0bfc1ae82a48ca318ec32843dd860601721ecc3dd05e60f621ebc2f505f60f5a23ec48108fa0bf255ec4e904de2af22a9c4e90aa52bee103816a95f3069c04181fd038908460d482108217075c0e9810a8c3b18741734af78c161882108c26d0421168e32f85a295eb19bc325420d834a02c4106467b834a083233cc67b0cf12bce1c780ff01692bc603480b48c1719bc3054aef86a60efa2f7c6670bdd2bb603d81b48bf319ec2fc4aeb84e2063a574c15d08492b9e03b8ae58b2e06d255dc4e71575073e0d2825b0162137c0fb8099039d2b8e1b383d695c30d1c25a4adf82b2063a56ec0ef077d2b6e273820715752b6613984889597134c5654ad783c2074c0b544f589ce081c27a45f389ce13d22e4c201084f09a414341cf8202073c21385c88b37166c2f941b5834606d2315c6730c552afe2758abe95ab06a4284821895a701f41d580b112fd2b4630286658cce1992567c5990cd107260d381c8959b120c0c94acb88b614da564c4d70a71181e2cd8606958f0fac2084ac589ce133455f81d509e92b0e27384d103fe13d2316c07b01511676316859d0b6e02a2560c5ed0b712afe1f584248bdb19cc2f64abd8a12154a2fac59d0bea073a2cbc5ed0b2e16e40544a7b839e29ec2db4abb899613d22ddc4db038d16662cc85ba957306a427485090969070e0d381c2838f069c0e345b58872112a0cac67b0c59064e0c981e1032914fe32c85b48383069c0e0453b8a7e128429d4ab78352140c10b4ab589a614f4559c4ab08252ac60d48210955f135429e4aad89d6057c1f78422955703bc1ae83be840b08140b54aa986ce0aea323c6110862164e2c98646954f1934552c65f0c192a8e100816b0bef0784143413d807204f2213c6670bed0af614882bc82db0574213416982d207540b64aa1859a2a2254fc66d0bad2a7614583f9005a0a7254dc6590c692a6614583ff00660a7254bc02b00a1176e2c985da952b18442e9c63b0ba52a4e1cc84b48bb319bc2ec4a918316018a547ca750b992a360318a6f94de1762545c39d05f92a260228050950f10ec0c48174950b00cc1fe8130950719b430a4a818b9e19bc2d04a7f8872112253ec1cf0bd629ee33d85f494f3011c0314a7780c60b7c0ba4a758cda16a2539c66d0b7929c62df8a6f8cde16aa2e8c65f0ba129b61fd8448839b072c0e6827c94d70ea4261851a8c7f190431f4a69866a0d8a533c26f0a12085209ec303054d027e1b7809f070d04de09b813d0049) (q (ReplayFast.packedGroup 6 0x31c29dc26d0c01003e49f8b8d05822b8c29d800f170e273c5bc813d07ea048409885cd14ea2a7c5c54b8d927e2de402180510b42167c2ec8a75171714ec0078043170e273c5c4c187024229da03ac121025a01d42c74b87861205fc01b805c96f314ec184800f004e00ac02e817f139d2d7e21e8aee80cb0c7407f806496bb023426e808e9697110421f84b49643023404784dd03852b8626d81c8952305240a6840b0389286e21d8121169528561a082991642024204bc0970259282e147830105f9175e18085d69403007c0a645d7881a175a04bc1af0123025c009809088ab0c14205840514010a86180840308120a8432583c508aa0bf22ffc39f096914be29785210c9617fc25a4a018c960f0c1df852115c109ae135860093670a3c4c7c2a7054a0bf4201840906720e6c25a4595800e0aba16dc3fd053905be1a1829a801f03cc50a80eb131e24fc0078a01023f0d0c02180291619003e0078a0b01b226cc075898f00d214ec184803916ee273c021818702422d7416d82e316be018a007c31901d6263c01480d9136601a40798a15019214ec5488a1b087a003c50082c7068605bc2ca829b02e218245398b44801f0a34021898f005214ec01c86730b56003c08f8121139e05fc206814d02a22dbc0fd81c495230c64146804301d6263c01480d9136601a429d830916f2280401c8a910b56003c08f8121139e05fc206814d02a20aa40fd84dd03892e1601f840d05512e0e1f5842296870c5c5a14b8187ea04c25bfc35705512df628783b696f70c7c54845958516011416385950c260a6a5bcc0f3142a0c7c21d816e961b0b4c0288b0d05352dde2068b6896eb110421f8b7386920d5425a4b7187fa0b4c14e4b6f8602102423884d505512d3626a8538943311c41dd82a88a77286429d82df127e2d3416f8a1900720c0c021818716de0a9c1fa860d08912dbe160819d0bc2178c2ec85a302ea000c0284b6d806a02525b5c3f516d30b5c09e4b678a960f525b2c6510b212d8e03480cd016914ee29d893e96c329d40304b5f94de05d229dc0430a7603f403085af0bce061c0ce45438072150a5a8c4d906bd2c7e090817482df00b4021828b0192036407589b3131e0e3403482e70c3a16ac2e28595168a05bc031453b927e14ec50c8b5100862c7a545c32515152d76015858b0b3e1734028813105820fd41534b1f96ae2a341c4838d04122c7a5adc4d908252d66017813500fe0fd41a082a896a303644d9853b071a2864554c04316ad285e1b382b88a772d4450c8a1501e614ec50b893f00862aa45abc18716ae16ac0314b578bb210e40c382e7001a05d25aac43905cd2aa60218aa896a707f40e14aa987120e3c4d980c504122a360c38a8d155114ee192853a96a32d4449f4b4f969e05d25a8ca1b03162a44587cb0f0b5d2d3e2ee861c969b169c5004b4b831a05d25a4c12300492c2e06b8b0a880f101c20784b48cbf0e7432f4b4794e60e3405c800b0b192d161c68630968710641574b4180da030a59fc2ff007a0d741544b2d88721632594c04300c10aee19182ba9523010c54848458312211258fc0c513652c5e0c48b0f8bce0672585c06d011d2c0e1c98395080e12d2554c43914d3061c0bb46858a1209bc1094673830e29e2338c0430cdf061c03146478516191a336c2d31605027e276809e82970c340a5465f864a2c2a32ec325165919661908aa885370a2c14d429f85160a7a14ec28b05390d8e27283628c83139453444f189be13c22a4c4e10a91151627085448a8f13842a342af851a0aba0d9c1a3036506de0d181b6855b0a34156460183522ca22cac6010b29177630085dc8bab18042ea45c58c0217122d8c6010b610b9e33782e6801f19bc00745cf8cde173a2e3c6410b8d186e33986708c331964342458f8cbe163a30bc65f0c2d1636336858c8b1719b42c5449d8cba1272173c61b05cd163630c82e6801f163400745958b2a003a2c8c591001d163e2c7800e8b17162c00745a785160b4c1fc802d0b4d29e618c8a7895d313ac57445c98af617220b6c4eb02d92a761698a9c857f0a4415f42b985220ae210cc1a90431085e0d482168aa313a42a842a5851e0a922aac4e90aa901c60d68070838b069c0e2442589d61092210c4eb0841108e275842285770a4415d43f3852a0fca151c28f05450aa614782a8854f0a3c1534129835604a21b7c4ed06dd2bc61478af0895312a45874afd851e2bf209ec28f02792c3630585a095e300fc17f835b081e0aa2577c32305f9192e1ca864a95c70b4c5004a6785fe2c3232dc32115c50ba617482f3077d18ee31d865a8a870bfc147834f055111ee2a1847a8d07143c327c3f5089d169e14e8aa70891054e30085a682970b2c197401582a600540a5464b872612d231ac5db0b8516fe33785be8c2b04fc0b445ff85260bf22ebc28f007e0a9a2dec5bd019e034448145bd921e032c49044ef8352299a1b0c6350cb2183a194c5070aa50ac628b844a842b06a410a405f80be0c64186893f00be0c6418a830d12ce25a41588105123e0ca406480cb019e24344b2830707222bba194c30d06320c544b38105123e03f416f82dd065213bc4b24329861a0c6418a8967020a247c07e82df060e03cc59a850f0896192433685bd15e2191448642b180be0c5c18c830d12d60c544b3830b0562) (ReplayFast.packedGroup 6 0x29d45bd48e3801e0b5401c834b1442003c5c68301051e239447182d7054a0d045ba8bc505fa26cc1c48a230c4b0ecc1878a9b0c492f160648c5712912e3618088e511c60f7c51182d70cb200445c682a497130b541964403802219621a5c34f0602302c1a5830111ca238c2048403178a2e4a1a5ca1d069625225c2c30117090d2e16a839306960c045c4884908ce0ef2630c2d518bf00ac2ed4b9185fe2e4262ec0eb18b7252462cc00f05aa315e50e8c51144a2e1c4e98c55808600ac629c48d00a131460c38313065e2f2c31080070bb205d25cac039069e303a5c4c3051682264c01485db001d29de01a805c891b167c53a85a10bb22e22243c18714ed09ae5ca8612847708ec13542f5891a0bd42434c4f80da03025a4c29100962d22263c4c7036918ae26e80870c5531361d681871241312e04d80a89893174c2c84c47898a06d2622c4bf0365310e0fc8b6589ae070a224c43902422d942244ae3897e2b8a620c55d187f13e42a44177953e29cc0bb817305ca002405c4c3d89e2146c30d866295a312e456841c783f6136c0a081c683ff07fc0e24c3b83fe13440e14c3984920f12213c2030af2109a60fc4cd09e918d61c6820b183e18d45ea4bc1830e2f040a54c3781f630a261ac121150d30ce29984b4961f2dec0c58b0e80ff087c10e807e986319bc601ca751805214618e8850946f254c6188043146e0c4c3374c3192a629d430f8a37062630b2617c187161e19ba614c037185130b616a832e98570be42474c2982f60172118c27b04612f5621d8bd4942f0c8450b4b47841610ec5a34c27871a307a59bcb370769309607e80a70239225e2b188968037004400d4c2380562a82610c3eb08412d0e16a85db8626010c19785c397620142171c045059a2d0c55042318a2a08c2170c2e100160b8c60f820b0b8605e62ed8178983f082c06780b8983b06ec0a44c1b8816101425a433187be0c3c1984637865e18dc1994c1986220c3c5214bbd85da2ef25d6c02d175930061678bf11801115e22884570fc1305e01682d10535114e18282fb08a60f12157c045055d305653e84c28cb30a4416b865898270a4432c462d83de18b2608c09d0c81151627c854495c707c4278404980922b8a607c3030549303604f837e8c4b18941964aef85222bba605c2d705453026189885c96e30e5c5e94b6180662dc242ec2cf065d21561b3838290a303fc594484980720aa225ec4bd09e11eae3d5892b07f224d23d5c3fd07f6254a3d4c30701f601723d3c7a910921e9c10e87aa90931ea410f82231091211e0218b6100a11ea63d4884704522142427cc0910ba213c10e885498133024428822510913026110822b108d301e189806296db069c0d68b6c980b00b401588d897e70b545f94bfb81ea14b41e04bcd919a23144608bfb1799300e30f832e98030fe4167829c97ff12445e44bfd814200925fdc8c5059e23025fcc41d057d19b6145866c97ef13ac274848e893b166c24e4bf58796190231ec6790c792fce16982cd14512fc657b832e97df0cbc01885b697b72f6c40d4bed85f60bb4248846897d713ac274848497d300ac5914be780920af25f2c2d500862f2a5f1c03b01192c360168b0c97c30b445e64bdf87f20fec46c4a79833e2e8c53c4bdd80ca2bce5388af2973700ec048808f034e2e6a5edc83f085e20d25ecc437062216325ebc38b061e0b9a1e3c31316510f061e082ed078d2de65a2807f044a0eda5b1c38d16c518e62e286388c3b082c30e85dd02ed16e621c8178855b011415645b795ee0a6a239cac3029111ae23582ef08e5140604d81ef015216dc2dc81950bda0d8c24d81b489ff13fc28082fc8a8f00f416b8b7884bf097c2a34bd5831205da161c2c306592f4e18380f3077d130e26181f304562bb25e8c55d179f096413e425784ae09f257cc24b15f1207604c862c9033207440c8429102d2b462b381f509e22b4413e4bcd953a169c55282df0c460cba5e5c313065e16c40314bc9887a11ba5cfc4fd0aa5018607f838f173e01825e3c391064a0bf25e2c64b0a420ef25e1c311065d2f062d88a78977f0f7c1954ba7974e052a1ebc2f507ae0f5413a8550874f0e9c14d4bbd85f611b25ddc0dd072e0efa5dcc2fb077d2d0601a80f900b902be06f8b40815702bc05581e896cf0c945b34b6196c2167a314c0d7020a2d022d8c5b10c512ede21c83fb089204c42eac5d50ca52ed60158bae9767052c5d8c1530c512ebe0a58bad8c462eae2d18aa097532dd42364ba78c2e188a5d2c38d05cd2e8e53a85de8a770a4429d4a95824200cc1fe8a85950a2a5414e4ba1828a0242546c31915192e7e2d8861c973b173c098c12102612e6e03581e89733001c0284b978872169a10ac50304292a065408130972b054c0284b8f87360e645c9429f80660ffc14f4b3386ae2e3a29dc323166505d621c8174818f031c29d80c28a130f0c1df84d509fe12d2137c50904de15420b7c03102dd0e7e1d0839f1727100c20484b49687167c5418b4297230d3c5c7c2d705490fbe0af83ef02512d2e21b8448964f0e4418283bf07860d441a3852116962c9a5c6cb75136518be18d858c8c5707f40e240e381c601b40634139827200921a2c33506c60d14315862e971700f45bcc30106ae0a925afc29116bd2b8e02581e8939f10f4545493f878a))) (q (q (ReplayFast.packedGroup 6 0x2b4075835713a6083c0488145175e00ac4e8403d807a02b41ab8b0a980f010c0c68c06994b0e445e94ca3806a2c2a650c3cd1285327e007894518133024471c0430626238c30f40018002000c2434c9d862630761678c1d10b9326e248846c8bbb049420e85dc9287003c16a8943001d2f165e289d2950300ac5408b2299330b5400749439862250a64bc4b1082532560bf846c99270f740c74273890a0f741944271890609cc2a8419784e2065a5a0c271168122762ac855f11392e661008b988333061c0cc866e992314a41e143c59092083c23383c4991f2e4c09e4c89864a123c244854b0931320e1f58b72931f0a3c008898e97ff06043d44ba786ba31ca333c43705610cf6333833c96d706042958bfe81a706d406985c70be12cf62c185f2836f07bc03d81b6807700ec0dd81508bbb10fc1f9433d851e0bfc5e340a1867a028403845c58b8a177459e40db974e036a46cc0ef015a322205ac5bf0169233616a8c83119a2dac64088d9180a314c4604c8183ba07440b58c80991b03c45c34c8b862619c2644c3530121321e0ee81d102d5314e0218c52990b14d407a4b63834e06b401a8b62990723340ee81d102d63204167802d152a176c45e4c818356069c01b817f029130c61898043186123b621e8305178d23365b588ed005a0b442ed88cc98ff018c63ec5ad0b462c8a5b5cb6b185b010c189866f16db29d430f8c2c96d723340ee81df18422db402688bd18fa00ac2d085cf16d604c263ec04118ed31ee021818700c616b42d18c7698f3010c63bc2d5152d31d60d887d8974706742f38627185918ce0908a87031218cc0ce419997460662635c029175d30e657a8a7e96db00e40bf8b6c8caf0d7432b4c21851e00e45844b8b86ae28225b6c1ab034e10340a84b4b80722e42556c30516bd195e07c8b6c8cab060457f461794e60b7456c43ed87da108a0b6c16d18422ab40a6459585822e2a23cc40d0602274a18bcb4b0ca231aa0bac437062e11e432a86570bb2185c2ca8174894f129c20a4c3389da0e0a292c52518650d361a6806f011d0a6e0dd829a95bb0c1456e429b80760a6a5a9c0ed0a6a1802123c24701250a6e14e829b07ea0d0461c4453853a0a6c1fa834108a50b0e18682c285bb082c16e42df812a2d4c04742dd85ba0b7c59e4c7387222b7228ac31112ed0ee628a83b895ef2bdc14e4c718a6a0c142384c6f85a20b1c5284c6d87460bf2635c627178531a6082865a88f7063423d43b187160ec254cc0ad01de0d4c54c86008093012460945b78b6e0cba070c1bb01c1025e003809682ef082c0bb4c6782b22bea300c353078108d613182350c01090605680ef07820474120809098bb02b41a98c5c8c7b0a5409280248a93152431e83e698b702b462d40f581ea0f025eac20b17a92d8e075808c8c73319c31c8b62850b0a14227436182de0d84633c38d068603341d941b983720242632c517089d318e0338c2698bb03bc0474c5b83760242509ca13065d2e661328286954f139c1c24a9996ca0242226caa708990abe07b81bb055e007c5f14a85805a2a641ff8613150a054c5cc4c59837603dc04880a700a51556134855498af0e345aa4c43883e0afa620c41718852c1e5838c4096c316843058b60988b04941f9436586ca2d9a621c367057d3076310860b1839112e21b844a98830c1c07c83c49873025400f8150975b2eb40a545d58baa184261bc1a70356053a0e0c13b03f6091c0e04c018062300260ec03305b5303e0d381ab094a12cc208814e97f309dc1264bc587ea29fa43ac18910e917563288a7e81bf10e409885d5089902be59d80df060e0e5c5108c39015d2c6658c844e977f0d4c50e80ae976f0d4c05742af82f60aba070c06d01c22f8a500c50905f9252618389488a67051c1df85330c95051e1e183c106a2192a071c39701c504e60a3813888d7004c5004453860a11ac229847097670484542462f871610ec3174b8d871a0e2c4e3432d87c20cb2074c0e90a6a0c141cb83c28bff0e842ff4af795ee0cca5c4c2ed05f611c25bfc2c118252d1e3108330968b12842558414968313b405181e896670c1429a80f5166911ee18d847a964b0a7457ccaf713652a160198a8495b3033c5a34061863a018240ec1ef10392a360238a8c85c300341704a7183e23112513c259188128961918bf8944700f4599465f820a197a510c307168128761838c36848309046214a098072303a424c303109126d626b8af8932729c405d458d8b1a0cba2c5c58b0b3e01424a4c39715dd163657b829c87bb2b6424242af80763072107c03907b9036e18682cb055d030606d820f02060302185c105073a036c0614171943a31744c9894918b203644da8069144628841c680c900860c2c5048343005a0a2c60b83130c121634539858b02e22d12511c0f318b5284e5aa862093670c3c5df493f85262c92472c2d304d62a72057c30701f201b41cb893f015d15be0bf84708617003c16a800f061628946288948869700ac5db4315851a0e2c18a858c86170c2c50988e5069610344d9434b91ca0d2c1858a13008a0c044e9856f1325274e01e8b7e8c530e7431449b39846274a472c30b14262ecc00740dd872e037453348e394ea19ba1a5c30b059a284a185c34b1442003c471830b0642288c1ef8b8911c625241918a270c3e) (ReplayFast.packedGroup 6 0x73e2578565101d040604c810081a709a42bd823f050e034c08c811b03ae109c24b84fd0a0a141c25084ad0902016c2a682fd15de008400b836f011a209c1c140d384d215ec11f85c90232046c0898685050e07ac21382770aa211fc069880909160fd441487fd107a1e343bd40d38af61724342842701a6073c22f8498839f2034214880681a709a42bd823f0b92046408d811304e2154c1e4828703d6109c2a082770a66096c0d284e3039e034c21487a10fe61df40aa809914fa263a0e7c7910ee620040e787e281a71e340b881a10bca1de430c87a1105a1df42b680b1075a034a3bcc77b0f321de43f681cf82aa073a3c6c223044a1e8c565879a8ef705c42b281a10bc22bd4227840308c6117c41c45338f1a1f043db87bb044605c42b284290f862b2c3de448b8aa211fc40487bf0f3a1ff43bd883300ee263c04c8596847f07e411f828681a701dc262822f01a50586242816109151496180840d08d913b62768aa6868f2cfc5558af11605051e0a38533068e149245cc64b140122de27684eb0571227e45b88b90ace227a45dc41d1889091e123808e902f2e3c59e40f781ee30a23fbc523030215223fac51f0a4e24fa291c5230a6224fa3aac2d1176519ee3aa819c8bf7135c0e2453f80d20e341a1816f0c12183c539853f15362de22e5c2d500a514de27f853680bb0c1c02e410184b619ec08085cb0bf51fc612a8ad08fdf01a4624462587be0e2c31247eb97622c8a3f4c31305a22fc2106c4fb041905960ac81648fcf03fc428838f13251f7e5798850816b214407f838f00d202d42d54771863230ba30ac8630c2a206a20fc04b083e0af2326cb9d0c410cae59c832a82eb10640c48174856310e415845ef85a22a522f4c3e30665146661c862089670c942488b2a879f0ea42ad83ce895f01dc0548acf15c512a60fb84b9187912960fa8256885f20745608aec8827080c2f9423d84d20ca210ac4c5045606ca108c1b7158218b20ffc24b1591077e26881fe83a302f410840a5814a2ff20adc23d042904de0ad8136835b0b545e141ab98fa2dea0cdca1b14de2dea026cc870099064616885da8293194c2f4818b033901360268149119a111c2494149809a124c02688ff0292013425484470aae07740ed81a9034e06240c887e30fca1f5c3f8846308be1fd43f784c1044a13ec21584290a321fa43f986750b060df41bc85ef0fce1dc426187ea8293013425781dd03b607442a88495088e233447f8901032206240cd87d711b605f41438149001d066e02681dd03b6062461a81910fae1fdc54f84630bbe1fd42ae819a809b013422388cd1902236c0d583f507e217441e9864c8357013422388cd1902236c24881d1094a17cc0ee816b005607740ed88c507a6063c0d5404d809a23ea0d5cc530fde10bc3f9414984f61f9a026c1d103ba05ac0d581a7009a00dc5338149181e0fd402c8c21008206b416a860d118906b60d68c390b4106b60d381ad00a601440538029011a183445d404d83a207740b584b3094a104c40b87df184207740ef82d700991f7e0e881dd02d612942598413102e0b0416c8bdf05221f7c02b8b0900822f3460288e50bb623a240bc13d17be205c16a82d311d118360c3860d14fd1d562f085d9163d16ce53f85b3029510b6216875494cf00dc61b45f58712299a1e9c187118909d61e982750146154c256836e84bb097404c85f4994f12242a8482785260a3c17583c306bd1436286893e8f2f09a42a943af904e0ebc1d683a90f2d209e413882f07561e8a1d7c3af0f31327e1878c1c8a930bac17c8470879f13e41e782610a91083612d820c98870f3c1308c3e8d571aac0124c2b85e230aa40cc42510312d3e1848468824b049425a4823800e2d3a1d7c823075e20ba608c17112860f84007483f80960c8c621414d8246053241dc3d1182120de41f881b085a20ea40cc819106e10ac217883c906f20cc216883698e70ebc1d6873898db098c109415782b6055a0cbc159032d31260908c490261170e1c882c781e6299a161c02d058e01142e182c290d304ec434415782ae00924c7c22300ee131a1f6c3210cb20b5c4c7804b07da285a634c28b0c5d2ee629483c0826b0bbc5dc412f826a000c0974ab389422aca258c4b109560e8a1f8c02b026104a60118129096212ac1f88c6c90e303dc4384bdd87160c745544baf81fe211a5d3c04311cb00b44724b6b8b8a194a5b0c0cf04161e4a5a0c35318e52cf621e8325141502be1a980ae85430bcc1504a77873a31a2438c309030229da435cb61164521a60fd8b648f9305645a047c78aee09c23e2c7c510d21f1c1e888708f8b21ac3e283cb0f9121ae1e683cf10d5162e14680450596162a544c0f3170d287e0158a88942b0bfc5d3489d8ac22272507c305192109061a982408bbb10142ee44c984062cf20dbc4c9036d18061848b6a81df03bc30048fb919a23ea502c03314290a8614782a08a130bec28449d18a0a0bf2201c403001d264618e8945808630ba471c34100862c32470c069019a2f7246fc3031445100e4a288e30806250c4e88331143d100e20189910642327c502828f11c2237c18182d70cb2285c09e82a500960fac1aa834916e60e6c17e853b07d9100e4c88c9f080628124e8c991193e2d2c5024991941e2744635899093a3327c5028303141e)) (q (ReplayFast.packedGroup 6 0x118c095832d088e10ac1f484010c86166c1a283ad0dfe07b410a417d882e024c142817d092e0ee409d812b065a1c8438d842b07d20eda1dccb990b9230aa1dbc44705f20bc427a84b7099e1004321859b076e109c5cc848e876f1bf43898715036e0df434943ad8eae10ac39a43ab88521d1c2b28756850b05a4049414f829e10b4396414f88560a12049c32d0d96118c01180170db610ac21486d50dc20de4561814f0d9e1b5c37182f705d60a3c00b802106fa0ef436c80930d160ea403d8996865b117c19686ca86d31d9c3b4855b0e990d8e0788654868b0a3c14882d8865b307c22d845f016e1bc437785650dd10a2614a828f0046005c23984cd08290a16214873284db0a4414a8421051e239c47784190eb1097617c82eb157617cc266846884b71d2c3b185650ec1094e57486d0848f13ac0f281e709d22c1205bc291016e31bc147829105b2094c12381690da9094e24c8730848f05fc3734245801204b205bc245051e28ec1488a31061a255c02382cb18a219bc52385ab170e16fc06480d901e603c407589c1147e05c44cd8069071a02da122c291051e28c451d89df12ae0b2c62a423d8242162a018c0cb006214fa11dc2d310d508e617f834f181508de1cb8aac84670414597421187c60ee20f8c02d05a22c920f5c30f065907460b08abf0909070627581c0839f0b5440d41cd8736306a0e1c18712a907062738836836b2bbc16c414388ce116c0a187e08367205c18082a68127024c1238c3a834b0c741c58b56833f282409e834107ea0a141db418587762d320b2c17b041d05260a4844a82b7140c29e4157899a1042054c077045206d42f885ed0b32180c0e680a8828312e42b284f0820307bc03b84c5045e2b92045c57f0825020e21c867a810322640ad88890116219c0408101116208b43da808303822082080c1011041022e0458820810322ac44c88af02b62224040866b0c0e15ac0fa827d04aa094c43b888d10ce08dc11d858702e1022e0ad8889011604ec433408b82b622240fd88ab113222bc040866b0c0e15ac0fa808b0436070c26e8386811709f412a816510ed020644c88ab0ad607d439b84bd114613c425d88ad1042071c0fd81410102022c0ab816682b722bc44c88ab02b612fc2b581f515c6198c2f681b3025605a4410415b8452219c02c87b4826f026c10840bd817a09b40ad4101849221a2058c23903a1027604e83cd0ad612940fa86050cca16a405840d5899a1322069c34f078102c61b1849b09e1016e13480d300b615ec11e85070aa211fc13882fb03023222050c4cf0825016e134857b047e034c10d82330486091405081130162035402d847c81ab15ec24b40b383de311a058c0c504d215ec08d82770042005c175808d078603542aa8551094213dc41380b30d321b0c357874f0e7201e40588c7312fd02ce1e482eb0786005c010808d051203140d28137030a04041d581cf0d8e1a2435e84c500f207bc62389a912fe17c42cd80b3033e18fc33b85df07ca2f6428e41cf87562b4c058868f00f225fa080c6c10d2e02c4080413785d60f0c00b8021011a03140f581370d81069634386a90d4e1ae435681ef103a01ec5608c4681ab0bac1e180170042023406281a508fe120c06a81cf03d61acc34386a90d4e1a94271815504b602640f78a7b103907ae1d581eb00fa01e434741eb92fe243c05881870d75073e06a8017004202340e786c70d3e1a2436084fb104e120426786c4839f005c010808d026e1acc3568827099e136435b84290d6104de17583c3002e008404680b1026e073c34e8c4d0d19073e03b87090e0213ec4138481099e1c1a09bc97f12060eb40c386fa81ab069434c87490d861c0c357874f0df20264271815504b607bc03b8a7d188d028608980d3048a090c119821b04d215ec11f81cf0142035444287d30f62224c0d181ef00ee311c2f58acd10e604dc448847f0302125209bc4e303d5035605082690af6034c12282430466086c11f813704ba12dc25084cf099a154c1e480d5013207c43d6888710fe220443d83ad00f20d1443e8375085621e20f8c09901a6090c119857b043612a40f840d5899e12dc3e587cf0f1e1f543e681ef075a01dc57685f10b8e035212ec57b082507c60f78793100e01dc2cb84c6826f15ec1348413096e1284267855108fe220c3e8888f03de10ba050c57b01a608cc08d81cf0f0e02841e48797094213d43ba40a181a608cc134857b023608fc3bf876f039e1e1c121876d048a1e2426282030f0a0eb40f884e904ba1e243b68785075a1a443bf804d078202443c0807d134a0e045978369014207a43ba813702d1097626784c883e30dd41bc87830f0202741e6807d0689073e134857b0236034c1218233047e073c138855108fe07c4254877483e3086c0fb84a90ff21e4c25f81a309be01dc0da85eb10121ee43f281eb82aa09720e7c0d3046609a42bd823f039e07c40fb877e839f034c10d823304860914134857b047e073c245887f0f5e1f3c0f58784895305a40be84988917086c24587ad0f66159457186630bda29c40958168891713dc245877f0f1212fc2b283ad0a3619d43328ae2891712043ea888703d7026425f8ae6839f13dc0698245048608cc10d82690af608fc3dc81eb0f261dd404c81cf110e12062b283ad095107ae06982331009) (ReplayFast.packedGroup 6 0x74010838709aa13b425a85030e1a087410f86ff02ae1aaa043c563016e008c00b801d004215f439a8087043608b411582210dce1aac37f870d03be022439383cf01621afa043c563016e15f439a80870d02181c33e861b09f229ac3938bd103e60dec34a4087944e02cc1e483cb0d7e028c394405b80b6021c08d8731009a04ec26a84cb070d021e02d872b0e6e1cc42c080b70abe022c399405b8e6a016c04385790e6612e42ab813702361a540aa86610bf20bdc0118017003a008408981190d7e1aac06180a109de1c3209bc7350506016a043c6d50e6a1cdc27c805b0aae1cac1008731009a160c10387330972021c0a786610cf204dc05986f70f921afa0a7c15502361a52043c7330972016c2ab87290796065c33f86650b52050457181550396053c37f869517ea071c0438726832f13e402d8557026e068c2a286f70d7e11d40cb41a384c20f4461f417d89ce30ca0abc08902ad059e265813a810b021426a8157851e0a4c1dd835e820329ec08040a385260a44051836e82ab07dc278413788ee097a06ac0d500b61c8a04ac0cf0129045e17d83d682230c242b7410183ee312a059c55b18850286113820c8117132c04540998646107a02dc50f00b501d62e88074812b2a7c30b409385de142203bc2ff0789016e02d8ac301aa016c03b871f012a055c38d809306f61c5414c837d0e25025637e871f02ae1c6c0498693012a1c5414c871306ea1c5c1fe8136812b133c27a86d080ef016c05082f705260bc4148807703c6076c134826704c6055413f87510e221b241ed84d106de1c2c3a28225194101de02d8203050e01dc04a8243002e195424c40958232028402d80951586093a04ac0210de60c2c08040778dda016c101828705ee0bac121823f0786025414282030126104c12e84cd0d6a0d143a98c7307f2269a02dc0b700ee159406a8719016e01dc2b2826d04b6016c374407781420354390876904d201dc11f86ee80ef1c1c06a872100ee08bc08b407781aa1c84383809902221a6c0598077022f046435b411181aa046c390410184d22b5204cc0d50e4202843b4826905ee00842f585f901321a6c08881170d8a030c35b820d15aa1c3a04cc0a10ed20a44080809901361b1413a87408203035439087070232040435b40a1816e1504050826c82ab0be417b81e504c61432050c0b701421d8c2ad874a814302840aa837d06f21a741ba874f15861cf43a187090796026c03d81ef0b3a19020aac157014209c439a40a182ae02dc2ad874709f202dc2ad84e101261304050837d06f21a641ba8ac30e721cfc0b38702814302dc2ad815502fa028439c417d816e156c04982990e55059e19a81a307fa0fdc24e81b682ab15040be80b681ab02dc13b80d50a8205f206ac0d502ce05540ab876282ab02dc19681670ed6094c3ae84e315861c240d181ed04e21cd41bc873d0dc613d41ba837d09421d0c34e87c701361bec316825502aa29ea138c75701260a6439e84cf09ea1b8a0b3c0b70ad203541448167065a09c425084f50db10a2606a8289016e15a404982950522059c37c827504aa1cfc27286d9183e2b0c27a8ae90e8e1c0c2678749034607b439c815505321cac1be869901363052144c0d5016e15a437c86c307561b620abc15705110eae12a80b70ad2024c14a8291183e2b0c27a8ae90e8e1c0c2678749034607b439c84e302aa0a64395837d0d32130c04c8a7c8513307c144415788be055a1b4c28f05222fca103c2950522081a1a2c73b00fa1c120bec16702f90c2e1858abc81ab035405b4157852a0a3c0ab428585ee133c4134095816e005c010808d012a0dec12d4253852a0a44129409381260a3c148849905b22fcc398426d86d209b43a885590e9d09b62af85650ed50856007820b136d059e0b3876b0ac61d3a06ac0d50ece15ac3a741c38312070a0acc187129d04fe46688e881ab159c2b4874c812704fc06a815908c6024c37742078e5e2ba436a4093827e056422d8463009a024c17c82eb052a008c00b82f10522081c27484fd0a5e148c5648151042a094e23f8420842b05a436e4207809a02dc10a85610abe081c3a48295052213ac212852303aa17da10ac29505221d7c57486e4840f0a5414882530e39056606a813f012602dc0ac875b0eba15943a44159852a0a44210829505222ba423f86e10dc6156437240d5827e013405b82950522139c06a842115d2109423f8ac503aa078455d815902fa1fdc143417d8e461c942ad871882b3056405b41678ad215743a841598dc6157437240d5827e024c06a84630dd5035604980b70eba03543af855b0e910356049875d027e0be417581590e3a035402d847082b302dc2b48748827f02dc1368093052a0a443ac842503ba07540f0825d02fa1c7c143852304b5024e0498207050a08540498207050a1b7c20b87530ec21c7c1008345016e0be4175828f05e211bc3b1813f0ab22d140b3876503c20564653426d85f20bc45f5826c868b119c376428584ba080c38f420781260a1410386de865b1d8c2b4874a850b024c0be421588521d820bec17d0ec1081e103825c82fb02dc2b5874a827713a427e893e81270cb4049813b0a922b6c0be413b865a02dc23183ab065a04ec0bec345029d04ee0be8463065a02dc09d87570ad21d1a09dc09309ea12dc0be82850276)))) (q (q (q (ReplayFast.packedGroup 6 0x194092830d04ba3004134408981ce0e5c5078307166a329459981050a4203140448c6d07b20dcc08e414b80b60374069412f81b22e1a02dc2c902960904097805b178203645c38970829704bc0328c5118d6243a097cbc102aa016c032812f01b22e1c0a5415584de0b346288c6b00ca2424016815484df09d402d812f00ca03645c3826e84eb016c0b2806518d60b241868c5104e909f61c583df166e0cc213cc04101c1067e1c5819e84eb02dc4834271925605bc482423d975a24aa0a5cc6b1225016e5e0814b0c46168c0328c6b00b5051e221814683470cf465240f980b2117c3cf40d384820c3414680f301a603e42fa8a1281f301946358bad03462422069c23d01a62f0449240d3848203cc069823d01f22eb44de40f9847a090407982ab170e03e416c8169008a2eb401482e300a2206c4df85a30922080431189c113760f84011423d8482019411e826d04df31ac5e0891284db03cc069c20f0a86119c069423d861a08f40228bad185e254a12ecbad146d08f612080f3170e03e40348bad00522a842cf8a750ce608f449540f9848203cc5c38065008a2eb44c080f9091a24220bcc59105ca05e212ac1c90fb109060978c6b048109163398bab0b59090603281a3121d05960788164825f31ac0974173805e03440d8824503622d620a0c4db109104be0328bc112062f040978bad0282052c3108431071a0a341868ba5086a05cc032838d061a0a345aa891282e72e1c5c2840d01920d045be811082830194484412f97820194092c14b0c46168c02dc05b120903e602d898081ef10f412b832508e2078c1258531073204940a840e1819601a4090820b0b1e1704318406585920192039ca21060e236407782490135019603980af00e601940a5862115ea03e2032c8cd00ca2eb4070807312a6234459f83f5068e24d412e85a10b9e04bc0d788d880cb31440398bad01c20c1c0b980f7080619cc2d585d900ca02b40a04065830e26f4105806517aa29a45208a45086a07d20b9c073175a03845108c550ce6060c4ed8a7506ba285430f8bfb13ee07ac4fe410187c208ba07cc30d051a10e45aa838906a62c1a070c07301f200d45c38bff176e0c1c04dcb410482042c54c40738592026c03981a301c225c4181814b0c422bd45e240e188f224c418189d307ea011463b80db8b42173c1f8409b80e6068c5d6894e80e709b45d681a301c211e418180f713a60fd40a586230b46187c54186270b26179c039830d0b66100c46588cf01b60ab40d0819d00a610cc20d825504f2026c08040e184c2052c31185a30c420c34146895300a6029c0b98c5701c105ce186817284db2eb40d1826d04d20c0c4e983f50296188c2d1862115ea29fc12e426d83462eb4134830902d2274c438803501d62bfc22f84670296189c31185e70b46308c494879f034208b6116884084d32ed4495426782422a02130c0eb170d097e2018c27124906e60dc8b9a82af0c940ab425d80b624d212bc32504ad096e1cd81e281c3246c070893a84b300b42ed4257873611140f1425386de0e02117c22f152d090e29a818117fe03ec0138452847f24ec56c891a845f2ec41994225864a2fac54981e283fb328c59d81fd16c9083616782da802f005c45c4207802e14da052c0170149080e00b89ce8403005c4764139802e04e20fbc01709fd07d600b8bc683e7005c54541ed802e11f20f1c01705f9009600b802483970e2c195418b830e01920b9c2c9016d02ee0c58bca80cb082c1c780ff00ca16ac2df85d902e602ea0e3c17b0f4906de2d889b283470c34601867282e700240b9413787f604da0cbc50b042d06562ec8c3482cf0fd42a14163819602d20afc303175221220aec02b0475056e29680d282af152c0e84155861a0b2c146814b0c420b0c30583a716a9053e1c88b66828328841ae80f917422cfa03bcafd06ba03e459f82a100ed04ee5d889b2826f113c097822b0341046e25183a2822717a413d8b1281ab0e1c04f838481870dc41ec40bd8a320cba05bc32f0c422bd415840b381ae313a058c24916c9028e0ae8abe81430e8429d409f89b20cda04ec2cf0bd1022600b826f11da2af2043c01702be058c0124085802e0ca44e8855280b70b2c50f402385aa0cca010cbdb157e20da00bc28f05220b6400b401d81ca195200bc3690e62013402d8017003a15dc0b380d4803b016c39880170e261cac399856b03ea02dc2b98735003a00840a0866b0c0e008c35f8257043608ac31586fe8047016c3988017021e0072010c7330e6a1c4c0fa872b0ad61c9c1d484bd0cd218fc395829305220f9c1e48c0c803b0e1c389872b0e6615ac05b85730e6a0a54149801d0456088437f870d09ba2ae200ec72b0e661c4c2b580b70ae61cd43f88acd0ded005e02687130e560a5414787370ac6096405b80870e66161c0fa8017003a1a541c384d504fa181427686650fea055425d84110e5900763958737003a1c9c1b98729013a043c35f401d83ea158c25e866b0c0e2f3a00bc72b0e6e021c39981f50ac6013417b829305e20a4404480850e4e12f43308195002e26d437f821d0e1a02f41ed86bf013e20ec394401784360bdc1758023002e007401086ab077e08a410f86ff0dce1c3426b846302b5021610d8023002e007401080850c561aac11486fe81130a5401180170526) (ReplayFast.packedGroup 6 0x2c8c4ad4079804a0a14011802b004a18040228bf301f20214118894a8047009414280250c02008c093802b05a2176c64f896e80470094300830916be00ac0428b4300560604438895712a224241f1813b0046001c31086230b9e168c2e580790a1e2e045c4407985aa254414c8079024900960128447119a0c24022843d01620c9412b81e30732030c479895b193a28ac5c981730279030e0158b43008a009418480b104ae111c46681cf007200ac0ac843d064a078c1cc88c303662e4c16a81131092030c4b141cf98c217bc4a54159968624f2058c025008a02c40ac417385823152092c1251365058651682d102e502c60588c6112b502c60b4802b016203e41ef87dc81f32d0c4ae40b182d2058418481cf041a0f7c233845f016208b407c420d82f231ec4ae41cf8056274c424813d06820b040b989b30c4a188c06885a31646242a0b9cc5512b905865f98c55152a252a0acca0d127a08d44a140bf8f2601643ed40b185aa2c52032c49100c902963f0880b00b21e7c111821f044e1ffc40a884103f202c202bc32317d6036401a806d015a2d7459085ff03aa10740b94025804a0c8c22388cd087a091c1468159087a0c245af802504ae111c46680650646091c1cc8367107e015c0b983f5083a2d3c25a8b4d09960e0c055807d8212153c1ec4065864610f45f5830916be0e6412b80650a9612140b0841d031e12d413285270b0a13345a740578eaa02fa012c057004a1244052830900fa0c8c5af811b096210f4123819702d2111c46682d7141204f41aa8b7308be0724283820f0232073c10683e1109e250a106c2951025073e4278170814b151c02b4025861201f402b80390a8e10f45af832302d2009402581cf02e5009619180250a0e0b5c242816105760fbc052825a80af0564191843d00fa0c245af816902522d3c5de81f707460cec41f817300ae00940e7c2b5039d07f60fb811b074608f4293833905bd0096191802480fb01f40fe820d04d70364107420d88be2da20fec07d02b312442f780be824f0b544a78a3d147e04060218100817f02fc4a7815917c902fe16a8c6112ae044c49d408585a200ac1fe8af70b1a0f7c1f1831312f101f622388cd04d60a7403e83f502d2021426984d90eaa0b5405f811d98aa253a05fc0c9075d02161848b5f064610f45f58447119a01f41fa826b053a03241ce802b0bfe0fac1ee8485010a049c233857515fe004401a8a25057a07241bb82c1023a03f405f87a712860c3c423893b041a2502093c30916be0e74191843d07ba121404281690eaa05cc41f809906ea0dc42c483af04ee253c1898043033101f622388cd04d60a74191843d17d60c245af8b4f024e17fc29384d509ae07f40b485ef05aa20943ff807d131a265c089899a853b05a406c879e824f0c8c20e83f3024e05ca14cc94f04fa254211cc041057d08de11b88d511ae08e214ac82f0aba20c2135c2d706020c8c21e8beb04d6282c23482a70546004426a82bd083a17fa149c2d315290a4613d83e1162908e65c98238851f05a440d428d8cb20b5c00881b2846b010c09d423180561fac4d9413b98ee0b5409d403380660ff43234229925e0a3c4f5420d859e2be410640e7801e253410a8a3b146626dc0c380e6804b00941d1833b107d06d61ef838b16720cc20bcc30f06262572092c62108620492073c0cf046205dc2fe40c3864a10f424880c281c3082c3ed40db893e129a062c1f7159100be0178121041603840348178808b01145c380f301b5011606d805b05560314023805b125e10f4182804703ea016c182828d123e259c022802b071e039c5a9818118e224341fa87ee81cf247c007809b01c22432062c0e702d20e5c182843d018a2f4c06e80e907860d440da8bf3001e07243fd87950452088c408823510050a3e0c589ae851300ac02740c5860a0d4c07788d9015a2b740be85210a52069c1c98ac3070e031416c40d780da035c590422582121972027c66f091a013c2d6407584ae0892027c075009d0a1e015884684bb0c0421e8b6f08da11c4248825c850b00e41b140db808e036a141c5d717e509be1d487dc82532d141374025874604a419f802484ff061c3eb427589aa2d34438835e84df12c41d184a3082908f6037806d0745011e023877082e7324c24440c380ca152c0b080c2823707dc08d853881b7016c0b9823d08f224bc18480da847b05cc02d894d058a03ac5c38a95125d05ce02d8965061210f44868045005208f455080390b42169402a85cf0bce0d8c0078173163a24bc4b6817f081a326a061caeb018509ae1cf81e281b7274c02282cd152e0fd406d426986720cec1bf425d83ee14e212dc129004a01c619f8070848300b4135829c847b25944a6890d02ab0d0c58640ed837603b45f1414b86920a9205cc20b017104961ef83b0820b033431240d38882096a063c43f188902e606580b8818b2e4c4e9408997ae2d1a032c43d0965016e164805b060e034c0738065020a034c062805b072e0c1c1558089064e078c0738397060e03a41e184591602031a062c14b0189041602d830701a6039c0828065970e052c5e08397061a01941df83c30682143c0928bef12a50496197862115ea16d2032c065175a2422082c0d300b60c1c0a580c504062f040738397192208f40228bad12ae04044a840c59782)) (q (ReplayFast.packedGroup 6 0x214a038c13900e22d7a04ec2571835008e4278c110045026e15b8384810b2bec41f8375013101e62318461018a005203bc33b06720e0a02cc8cd027e2354469800f00b223da02bc86f10da159c42c402380ae008a032c3590121015e44f889d116a157444d4023804605c2012c323048d008e426886f04562162009c023008a004c01289e112b23154017c2c1172a2fca012c0250046011400989e112b20d8c62a803917e50096011800f008a004c52489e112b2010c01289c305c200bc4ce8c550b2a2fca012c023008a004c0218309087a07cc525831d185d004e009830916be0e5421e8949004a21c40c080fb0a6a31c4027c0270432009c0e982630b760942013c24f049a07e42dd40258046003c009843d129208041148013087a0c8c012830916be252412380410046003c1c98395009e009c1608c8f046e032c469404f802610f4012830916be25240cb8023001e008c009816906122d7c1c9839501e61e4c10582368083195c03b40258046004c21e894904020c245af8197004a275449789eb006700b4169818700ad00960078033004a009c02080cb05a62652020c2d3136d009e01380cb18aa2432019c00f02d203cc3c9821504160b4c013cc55123d0096184809a803b2dbc12a401380460094438801313d226144978363008600e40204013804a008c1b18039006600941b180390022004c0c0830916be0c8c16082bb0676304c09483a303ee2e22009c0250302008c0b4801d002600e4060803305820b4c04c894d031e09fa012c023004a27a4007816906122d7c01389af019e013a02cc2d30061013e4d7800f032e082c05f404182aa2752013c023004a0c245af839d13d626444974025809e009401c80270056008c007816906122d7c1c48323087a091c0cb805904ae0e6402082c1013206cc0ed83d318422354469818f0d9a09e2020c43d048e008c007808501f23154020405986122d7c0138197004a013c011800f02d20c8c5b483f50812072402c82c114120ce41d181f700ca083c08c884e80cb008c007816908be029202cc00f00b2099c00780e1123d0166133804180b20102027c547004901064b28b61123d0096020802300f2009c00781690066013c012806505a6039a027c033009e0b4c06489b7129a02d44ca4041804601e4013809d00ca010204ec30916be009c01a8023064604a407581fd17da010614980e6804f05a4013830916be0e74011800f013a069c0d481db03ba0f4c61088c511f2063c020831d03321f9410e87e2813b10f419182470612030c5af408598aa2312013c02700f3111c149813e804f008c1848b5f073a009400780d902d2009c027405780860c7463f404f805600cc1698a33129a2654021831d01a21a840274033952a31544a6402781b20c245af83a1073a10f401a823d00ae12440138323048e0e74087810316ba035c19485ff03aa107458240278166084c0e980ad01ad00960158967047628d2011c025008a008c100802713c60c3c16a892d006626b45b68850806703cc1cb80af141e260c4f3802907c21fac1994027804a008c022803303021ea401c8bf3087a060463883f50f5200e40138601040205e40b0858d129604045184033808a008c0128169040205e416a8c1d041a09b402289ff05b20a4440d849114610096011843d12920804019802503021ea4638802700720fd416a8085061e16344d58baf125500961848b5f087a008c4a48197006605a410082d500f202141878025135624ac6018850804b0b54042830f004a2172042c9d904b224ca019c447119a008c1848b5f072a10f41918201010a060430087a90a6a31c4008803907ea036c04e8033013e00ac62a813112ae174c31381ea813f31544a840338066105c64282bd06e20afa04ec32305820af415d80f5083a027a042c16905aa0c245af843d004625240cb820100f217bc04280a5092231544a8829112ad021662a893a80f32d2c011c02300f218044388363004e00e404289310322275a042c2d5022602145528623013a0cbc189893882270b545a1827080f30114011807905aa30c44964079804601e4616893080f3008c03c8323088e233421e824700ca0a3416a811d022624e460489de823b24a460489cc81f300e45c9825c80f3008c03c89f3061e25144984079887a0c8c123816900f2008c16a830916be03e40cb802506620cbc189893281f30c245af8447119a030a012c6270bce06740c38929004a124405240c3873e2da2058c26f04f901e6011807913ae00b45a1893080f3008c16a8079010a00b405889b30c422d0c305827081632d0c4994085930224ac0148b4280f3008c1848b5f064600d40758085025207f45f6807907be0f8c4fd407985aa01e4199408586120b545af8447119a10f402b849100f20cc42f489fa80f3189c30f85e714ea322c012c929163a24e2011c079004a008c1848203008a05a41428bf305b200ac0428a2b0476256a042c87101e231843ca890b019a247203cc025050a008c1928025010a0b541b1801100f20472042c02b061210f4011832503c60e2410180250c020604438836300222dfc2ed807912ae242448d83e3045e17a406680070c42188c21885cf0b460ecc1da85cb0a1e01ec5c483f5026501e6620866c804700943008045004601e45298a5700560b540f586230b46) (ReplayFast.packedGroup 6 0x2ba08ac03501d602b4585808f00ce19c40098447128e309c06a40af928e2454057834301a229dc312897682270b445e18b170c4d043e20b823881530c1c0798b35194a13541c8832503ea2c440548206821b0e3c30e410b82de183c54d8343002611d406880310422035432f897c81270c1c0fa8443064603cc6528b350126081c1b6814e82130db40494103864203cc5934101887611ea07cc34b1255012e01c830306460b5c024813d116e012a07bc1c906b6050207ac02b0052262a070c02b0052261a050c1b710a1012e203840f01410046070801080930b5c0a5401185ae0c8432c8367142e22dc008804b1706108c15384ab05da196c1ea81090aa2012405584f280430c0416b802081cf2ad44244021864222dc01040e1864a035c16b88b6813b0d2c496408186460c0c16b813d141222dc04084d916b6035c04e40db85ae196409e8a1700962e0a06bc2d7141204f41818a1704ae320a06ac92700262492063c9610026257a005c38d062210ec60385ab0b7e0b9c0058c26818b31e44a940b785aa02da061c5b1035903061ef81ca81470c3c05140bf927a258448e80a5121502d624c8013092d02ce32485b4815f249c48a8031128d02a61b28b3080cb06f403240a580d218d2051c3130a29027e4d9862115ea04941a0864f10910276258853a813703ac0568357010d025e1ff85d5053d022e502829e810f083c5d08848810b212434183c08107061c04140818946325a03bc3fb106901d6053809680e30b5416b80598c2a04f202bc53d155e103c154404593ca28440d8899e804b0bcc1394023880a031a010c28d07d9006e0f780a8802b3224009c43d002a004c00d8491081a01d200dc013002a124403b8015088e01140118057004a0084045851f0a561244009814308ce111c02b82d900e2006a010c015087a004c2488075088e01140118057004a005428f801300b20084038cb87081a1014223805705b2020408a80d48043008c02c8015088e011402b802100490166009843d004600542488157088e011402b80250a3e14ac294805880df250c312800e80b32e1c0a18467081a0fd4223805700f20b64130801b01b2077c55b809f00e1008605184910ae2319c17a40158026005408c8b8680370704010883718360754091806f010d005622380450046015c012801300b2006c1928309170e05fc10080d303fe005404d80810109026e009803700b2006c1008447008a008c02b802506120c940698b8703fe10f40f1839904ea05fc0a88123002a2b6c16c8205070d021601f8301064a03dc12e408183b2079c0b5401b80b2111c022802300ae00942878013087a006c56d8309170e05fc01b80c9010a2e1450c834101022b5c1b18b9f013609ec04e88588137250c00781b5141902160098b8701e6004c5c380c9088e01140118057004a006c287808102fe2b6c042408194a2296413e8a568037016422380450046015c01280130102118c00a8ac300362e142eb8b8708f2092c0c285fb09fa0dc4135810b0fba30443e2809d14b1006e02280130046111c02b802500b202042318015158600dc0a6846b003618f404d409d84f6216c2af885e81370b6440c408580f20b6443088650ad6215a040c059002601de21e80758612325202cc447008a008c02b8025002610f4202840b08b6119403a8023088e011402b802508b6016456b80a3173e2b7c17a40598026008c223804500ae009422d8059081a0b6422d83f500ee2e7c0f0802080ef0b6403c8b8701e6020403b88a50ac6225202ccabb158a07540e98b9f0109015e46688f0804b004c21e811100b211740098057064a10f40f182470049015e009817f0046015c248843d0026149403c82d910c501be0378a90810b063c17a405780ae2a240094057802610f402b811080f30b04141405780262e1c08c8013061205fc5e4804500460fd4206807700ae2fcc16c808509d201e40f640858102021444e8896810b22ac4548559114d01e62838269183501de5288a57146207c452c40578046004c206840b07ea011402c845f170e00dc2f981d306c60364558805700e3003c506894303e227fa02cc013087a0c240bf846e80af2b0c209884e8047004c02b817f0026008c21e8059060a1774191846d08e20134297405983ca016202bc0570046079400985dd0816076c3258aac80af015c02cc323087a079c0c78bf680af004c0118c81002603cc22a402587320732011c013191a0c245af8013170e10f42238079081a03640758059004a008c1cc809c804701e4042845b0922004c21e817f06122d7c5c380d9032e102c0758025088e103402c8115021a046402b802303be17cc1ba884f03a6250c19487c48047004c5af8197081a01dc5a88c1b0706141c159836b00e2008a02bc079010a116c248801302fe0c245af8b8701b2065c075811900ae077c4278c991822218202bc09900f2021422d8491002610f40bf830916be2e1c06c8197022a03ac08c840b0646015c0e281d703a601c40c783290136123a02bc84f02e2304402b4085802610f40bf830916be2e1c06c8323006e111c0758079081a0164012846f03ee306c19f8b4906720cec08a838315f61f8203cc30916be004c01b817f170e0c8c21e811108da07dc2488079169a2b2404281510246081406c88550235027e42b884b043a))) (q (q (ReplayFast.packedGroup 6 0x16c0038c2d1295002e003800b088e00642a183f505aa006c00c854307ea002c306800c8037287402f80bc803330b4003800d02ca016c4ad800b088e001c02f805b016e24f2006c00700b602740054007800e03cc006831305aa0cbc313861f0c46179c53a85a303420f1c02982771849003600380f3060e006c00e80050016111c46082d500422874054893b12a20c3c19786210c4e187c57a85d90bce16d40d0850f04420f0c2dc8389001a2cb2003cc2d003600144a780071276002c00280b705620c3c324895114e62a7c53b891b019e0b72003c0230036001416a801d0016111c078817b185218dc31086270c462bd42ec85e70b46014c0538019121200a402880070b6a16e40d0850f04122fe200cc32318b603b40328019003e00ec2088ac7144a0dc415e40238036008600280f90015006e01c8b9100160b54628801d0646008400d83030072002c16b8a23009204f450488b707ea136401788c91282012c29d843914fe24842de83890046194a017c2d7027a0fd41818a23003a008400d82d5001600bc28b8c6500b2027c3248651009a29cc54f86270096004419789230b7a0b72017c2d714120d041818a23117e241c025801112320334037401b80420b5400e800b088e05a4181832305ae288c09e8a09013222dc1478ae1156a2d6c02680b50ff6207c1f580810aae13145f382b901b20a041b987951022006c3bb402185aa002c0b28c5102d20b540058439069622f449882d700221b4c0448932803b001402d8041003a252c03a8a2e803b0104005801d0a860fd4022802f062d0076020802100b6002c0228165035a188430f8af514ea0072022c0410042016c4b08b430052026c4cf402180b6002c0108437035a188430f8af514ea2dec536892c8083001402080450622070c5d140458082001461689548083002c223849300e1008e10585c48043016c4b08c6113c900765bd895b0cce24f2005c05b0016007416a8c31018d007602d800b003a06b430f8a7516f6257a00ec00500b6002c0098023004228bc47a8039151201045ff80f7008a150c0b487ff08ae117c00e40218046016c0058a89161e0082011c013000a016c00588cd00f228bc47a8039012605fc2068b8502da008c050409380b6002c009807913ca31840634079812605fc01b8013000a016c00588cd02da008c03c88f3145610345c280a196e6057c5ba84970a3e044203cc00b00f22e1c01b801300b62f0c30f8a7516f60d8c13080d9017d024e02d800b0c6624b403ac0c316f50086319892c8017002c01c8b910016008403a8c2d05ae28241a08b8b119a23444b8891305aa024c02580d7124a04144ba40938326124c43a897a80eb002c01082d7171604f450480f507ea2d6c1f58a17185a25c449a897505aa19344d9402180162d2c0058b770016233416b854700420b54009813d02d200e41b1881b08be1144135820f0126032403a400b800a028451b8037000a004c1848b8704c205fc1b181c301e603640518c190156002c4aa8999137e2384521400b8016187c53a8b7b047d02ae4a78a3d1406062c4dc400b866225444a1800b1375028e00280130386064c19080d3042e02ac0578a07014626fa057c005035a187c53a8b7b121224ec052891a8157280c4dc80a38416210a050c0050142276c4a98043091a0312050c005002602844958b0f13b902860028633002631844aa40938126317c05080e1035627d2050c043014202ec4d8409398be27e44c48029035501d600980a300ea24cc049893080eb004c0518b6f039201d4049890f128206c400e40938162030203ac94318ea2442018ca1d015100160168b4317c201d402d802d05a2044c14b88fb11a2031c4bd800512e200c44ba830f065e16342db862107ea0d042df80f317a62dc409a838907260354049891300d21eac50e80b90805024e0798307064601cc46c81bf1176005a018c075022600144b8805b018e25ec19188d111f60e44049830701e6051c0f1400580b6031c168800514ee25d44d986210c16305c0b78341122602b4651400592f6016c06382d1052e0354002897503e226cc1ef86210c460d842df860b0b46244c60b80ad068200d4075808f00ce1eac62c825e800b0c8c46888fb05a20f241b3883f00fa02ac05780fb000a100c61482ed16ce196c4be80b501fa041c1f1882b0c7207a4459878b03f61404445400591a20b4410d8031122606e41a08c17161a18240028a7304bd03ee07580f11226042c20140af852e24d43d5866d021e090203dc43b021901d603a807b002603cc5c3805b022617bc4f2407b822601d402d82d10026258452a87e902de267c1308c5513c901d61688013015e0c1403a80fb048614d45528b350c46028c1974075802604240518113015e00b416880f3170e01d419785b70c42189c30f86230682173c2f38a750b462ee408a8be900f501d605780f3170e044c01682d100260cbc2db86210c3e188c1a085cf14ea168c03a81158ce224da084c0af088e2334009830506420e440f1843f01a603cc50781171622042203dca970342014c003812d00f6241c13d891680eb2a5c03a8052815f02bc0898013191a30241688118815f004c08980af181225ca057c2d10026045418980af04c2046654a8936822b00b41688013065e16dc310861f068216fc53a81150ce2) (ReplayFast.packedGroup 6 0x440068a1d001e064c0c48645177e03bc00c801f156e0c6c10586f500f5004623a834b002e111c0088027001e199c324802b019e007c01e8629004231a400c402b801e009c07586670c9211d40c981890d460254317801f0c520062013c02700532e5c0104027805200341a58017006e009c5c8800880530d2c00b8165001e007423a851701a2009c00480db05ae067c00c4027859a05d2011c43905620e345b540018002031a010c001015d007e0008092803b0004020401b800200ba00cc0010045005e0008020801b000400e400b8002006a004c00100310016000800c8007002c000c00300020014587809a8007002400f830701e62cd4287814900050026004801f0002005a00fcb0f1322000404e40178b86027a00ac3ff089a0a7a004cba70007000c0048001000a00540cd809a802b03cc184812b002a003c29a8871030203a41e18395009e2e2200ac0010256066c00a80430056048405081b1025a173453a8a9f090d0026000800301aa03840008b7b01a9000e00b801f000a02f450e800f0002035418f830700862dec2d5843b00aa17645348bd5150e082404480030012038c5dd80bf068201fc0cc401f803e3234007401f95120004002809b031a0c7c5c3804300c616ac2ec80d917aa01d200bc017018a01240228001000a014c081806f1666003c1c8804d01e60624507805904f629e200bc00500020134062805b00a603cc5bd85af0c760054028801701020e5c507810100b1005e183816300d2003c3f38535030208241e180271711005607a8072800b2c3c002401182f6064c2498844800b00040028085002a0134008809d063a005c06a801f10e2060407280a1041e027c021828b0511007e0008011013a0c7400a804d000a021406c802b003e00d403680ad011a048433881af012d007e0008015009a003c002808501b2010c008809d063a02840688193030e1a8c1444017800200445ee809c802b000400a8011013900565ee8001000a021409780d4800b000400b8005071a000400880eb013a2e1c18e8aa901a90016000804d003e004404e831d01fe00540028b8b05820a1a00ac001003e004404e80ff063a013401480d501d602b45428015165100a6000801f00220274438818b001d007e0008017814201a406680110fbe0272008c011023e000400882d3005a010c0d580a101d623940ae80d5170e0132008c01707922c3c00080470021005e0008b0f013d0046038809d01920042002c005013d000600280130002005c01480bf142a02f4056835701d6083c048808702d2007a014c029000a004c00088fb002e004412280c2803f0ebc12480e6802f004c0008991018100060008005015204f200ac5ab0b9e182c0454005800a005401986450c52004c00b8a37016602da00bc015001e00cc056864501d600d43148013174e02f40448043005a0b4c5868b230682168404785bf18c500560098015002e28dc06f860c802f00540098ba700f9005601980ad01d601940098c2902f60abc07682ed05de007c112803b158e2b7c00a4005802600cc0028a370162010c07b8353060e2eec00b40058066028c0308017001e004c00280d701810016007805f0a2e001403c820b01f1001618e8043000a2d5a02fc05f0175005e0568b6301d600d446c835314420c1c0398c5d069a06fc174817d026a051400b806b188a107416c825280c300cc009806100fa0b4c07d40618066028c053828b01d600d405680ab01060d04047806700c20a2c021802d01320ffc22440618176018403a40ab806600d4056817b037603b400f815101530fd430640a7943a01ca051c033015a238c6514097951e04b2041c0830086025c04cc1a500b5020e04b805280fb0574062405f831601d2019c013006628dc01980ab01a600cc05180a7015202dc08280b906ce29dc41f807d0132033405b8187010602cc0c7805f01e2071a082c043016e0c645ab8a8d071a0824082809881a700cc4c880b080030b040004033974e02fc01988fb01a602a408f80bc80672e9c01980c081f310e407c8a68820b036411940a9860e03cc0548147020d02ce0078099019e145c08280b2820f0c1c0fa4105830e05da07ec51700ad03ee075802d02f60a6c3098153164503e658d85b481ef069405b40df87f20fec02f40618872061c0304001830e06742f085df0bc6176453a85a300022c8a012c1d10aa600940f08abe80c30c741c7882300c1015e1fd802b01bd00fe01f8056804b0bec01240f590e22eda070c1950b55035e0c58088800b00145c640d5800a2992069c00511f9003e002800e8193001447f40c7800a231a062c00513d9030e0028a4c8183001453040bf800a268205ec00514b902ee0028a5a8173001451440b7800a28ca058c005146902be002894c815700144ca40a7800a23a2051c00511d5028600289a2813f001451c409d800a298a04dc00514bd026600289b68127001448f4089800a2722042c0051395020600289ae80f300144e34075800a2712038c005149d01be00289e080bf00144ea405b800a27aa02cc00513e1014e00289e880a300144c2404d800a27ba024c00511b5011600288dc80830014486402f800a25aa011c00512cd0086002892e803b00144b2401b800a231200cc00512b100360028968801700144b64007869e0212002c00b000a)) (q (ReplayFast.packedGroup 4 0x140018009001a001c50e800f0a2609ec0b38b18800f00e400080b500260014004800d002e05a403b8ab317220b1c17982fb004900060008009001a004c00280f3000e2e5c0ad8020800f004c0028017001e001c32885e70ba604da003c013000a184454e80210072060c00d40018026001400c8009001a002c0008a1d001e2e5c01080f3068e007400380dd003d001e21c8009001a0e3c065820b0b8a194c003401b80120034079805c801300440098009000a2e5c0108165005900260078009002e004400980fd0009002600a800f003600740088013000a10e406880190a2e002c2da80230c92007c18a8b970012012c010401b801e004400980050872005400c85170b6a192418a85a70012237c01040118022006a00ac01500560014008801b074a009c0018511005e0c0c12b80b500ae005c0b2803f001e210413d8aa3114100be01580290009009e0158005004e0c0c01440278056001401380f1185200b61a58016804f004400d865f003e00ac0028015001e033c0114015801a0e445e98341060e03cc1e1850f005600040058027000a10e400d80310346005c00a80208047082c011402b8022004c00d4011804e00440028633002e2e1c1308c8d01b2007400780a5003d009e0068011000a2a243198016802311d41a58017004e) (ReplayFast.packedGroup 0 0xa80110026001401480130002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16991 : (runProg 6 (evenMask 217) (s16991,get4 s16991 0) p16991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h24 h38 h52 h56 h68 h70 h72 h80 h85 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u71 := (R u80 (R u72 (R u70 Z381 70) 72) 80)
  have u88 := (R u80 (R u72 (R u70 Z393 70) 72) 80)
  have u104 := (R u80 (R u72 (R u70 Z394 70) 72) 80)
  have u16 := (R u80 Z777 80)
  have u20 := (R u52 (R u24 (R u4 Z1008 4) 24) 52)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s16991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5349 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1425 91),(R Z7689 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2566,Z3613⟩,⟨⟨Z495,Z5592,Z495,Z495⟩,(R u80 Z1642 80),Z2840,Z3886⟩,⟨⟨(R Z747 u16 16),(R Z6626 u104 104),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u101 Z1937 101),(R u121 Z3137 121),Z4436⟩,⟨⟨(R u70 Z1141 70),Z7205,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R (R u108 Z2271 108) u112 112),Z3305,Z4993⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5381 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1504,Z7722,Z1504,Z1504⟩,(R Z2641 u116 116),Z3690⟩,⟨⟨(R u91 Z554 91),(R Z5748 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1752,(R u121 Z2931 121),(R Z4127 u20 20)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7062 u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1995 101),Z3192,Z4544⟩,⟨⟨(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56),(R Z7269 u104 104),(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56),(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56)⟩,(R u101 Z2322 101),Z3352,(R Z5085 u20 20)⟩⟩,⟨⟨⟨Z88,(R (R Z5413 u20 20) u56 56),Z88,Z88⟩,⟨Z1539,Z7760,Z1539,Z1539⟩,(R u101 Z2734 101),Z3763⟩,⟨⟨(R Z665 u69 69),(R Z6130 u71 71),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1818,(R u57 Z2951 57),Z4220⟩,⟨⟨Z924,(R Z7122 u71 71),Z924,Z924⟩,Z2117,Z3211,Z4640⟩,⟨⟨Z1354,Z7361,Z1354,Z1354⟩,(R Z2378 u112 112),Z3445,(R Z5205 u20 20)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z5466 u22 22) u112 112),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1572 27),(R Z7809 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2793,Z3858⟩,⟨⟨Z703,Z6524,Z703,Z703⟩,(R u37 Z1882 37),(R u57 (R u27 Z3012 27) 57),(R Z4304 u20 20)⟩,⟨⟨(R u91 Z980 91),(R Z7143 u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2170,Z3271,(R Z4712 u56 56)⟩,⟨⟨(R u91 Z1387 91),(R Z7531 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2443,Z3546,(R (R (R Z5323 u20 20) u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5358 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1447,Z7696,Z1447,Z1447⟩,Z2584,Z3632⟩,⟨⟨Z504,Z5616,Z504,Z504⟩,Z1659,Z2855,Z4056⟩,⟨⟨(R u80 Z760 80),(R Z7043 u71 71),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u101 (R u70 Z1941 70) 101),(R u121 Z3144 121),Z4464⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z7210,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2276,(R Z3316 u112 112),Z5000⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5398 u20 20) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1512,(R Z7733 u104 104),Z1512,Z1512⟩,(R u52 Z2649 52),Z3696⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5772 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1763,(R u121 Z2938 121),Z4148⟩,⟨⟨(R Z878 u85 85),(R Z7084 u71 71),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2016,Z3198,Z4560⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7281,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2341,Z3382,(R Z5090 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5432 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1544,(R Z7770 u104 104),Z1544,Z1544⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3810⟩,⟨⟨Z671,(R Z6146 u71 71),Z671,Z671⟩,(R u52 Z1824 52),(R u57 Z2956 57),Z4252⟩,⟨⟨Z930,(R Z7127 u71 71),Z930,Z930⟩,(R u108 Z2145 108),Z3234,(R Z4656 u112 112)⟩,⟨⟨Z1358,(R Z7374 u104 104),Z1358,Z1358⟩,Z2382,Z3463,(R Z5221 u22 22)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z5481 u22 22) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1586 91),Z2800,Z3863⟩,⟨⟨Z707,(R Z6538 u104 104),Z707,Z707⟩,(R u101 Z1889 101),(R u121 (R u91 Z3038 91) 121),(R (R Z4344 u22 22) u112 112)⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R Z7149 u71 71) u104 104),(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,(R u108 Z2203 108),Z3280,Z4728⟩,⟨⟨(R u91 Z1393 91),(R Z7540 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2490 57),Z3551,(R Z5330 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5363 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1494 u85 85),Z7703,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2588 u116 116),Z3639⟩,⟨⟨Z508,Z5699,Z508,Z508⟩,(R u101 (R u65 Z1698 65) 101),Z2887,Z4076⟩,⟨⟨(R u80 Z809 80),(R Z7048 u71 71),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u37 Z1961 37),Z3172,Z4512⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z7245,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u101 Z2304 101),Z3325,(R Z5075 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5402 u20 20) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1524 u22 22),Z7740,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R (R u52 (R Z2670 u20 20) 52) u56 56),Z3719⟩,⟨⟨Z621,Z5788,Z621,Z621⟩,Z1789,(R u121 Z2942 121),Z4168⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z7089 u71 71),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3202,(R Z4576 u56 56)⟩,⟨⟨Z1324,Z7318,Z1324,Z1324⟩,(R Z2350 u38 38),Z3390,Z5135⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),(R Z5443 u22 22),(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨Z1552,(R Z7775 u104 104),Z1552,Z1552⟩,Z2780,Z3816⟩,⟨⟨Z690,(R Z6160 u71 71),Z690,Z690⟩,(R u4 Z1831 4),(R u121 Z2976 121),(R Z4272 u20 20)⟩,⟨⟨Z934,(R Z7132 u71 71),Z934,Z934⟩,(R u108 Z2155 108),Z3259,(R Z4672 u112 112)⟩,⟨⟨(R u91 Z1378 91),Z7519,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2401,Z3491,Z5253⟩⟩,⟨⟨⟨Z455,(R (R Z5493 u22 22) u112 112),Z455,Z455⟩,(R u91 Z1596 91),Z2804,Z3874⟩,⟨⟨(R u80 (R u70 Z711 70) 80),(R Z6570 u104 104),(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,(R u101 Z1894 101),(R Z3075 u44 44),(R Z4364 u22 22)⟩,⟨⟨(R u21 Z1060 21),(R Z7160 u71 71),(R u21 Z1060 21),(R u21 Z1060 21)⟩,(R u108 Z2251 108),Z3291,(R Z4938 u20 20)⟩,⟨⟨(R u27 Z1398 27),(R Z7545 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2532 121),Z3569,(R Z5335 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5377 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1499 u85 85),(R Z7709 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2600 52),Z3661⟩,⟨⟨(R u27 Z518 27),Z5716,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1726,(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z4096 u112 112)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z7057 u71 71),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u37 Z1971 37),Z3180,(R Z4528 u112 112)⟩,⟨⟨(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24),Z7255,(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24),(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24)⟩,(R u101 Z2313 101),Z3337,(R (R Z5081 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5406 u20 20),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1534,(R Z7746 u104 104),Z1534,Z1534⟩,(R u37 (R u21 Z2710 21) 37),Z3749⟩,⟨⟨(R Z643 u5 5),(R Z5852 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1812,(R u57 Z2947 57),Z4184⟩,⟨⟨Z918,(R Z7094 u71 71),Z918,Z918⟩,(R u121 Z2096 121),Z3207,(R Z4596 u112 112)⟩,⟨⟨Z1347,Z7356,Z1347,Z1347⟩,(R Z2355 u38 38),Z3433,(R Z5196 u20 20)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R (R Z5457 u22 22) u112 112),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u27 Z1560 27),Z7790,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2788,Z3823⟩,⟨⟨(R u80 (R u70 Z699 70) 80),Z6362,(R u80 (R u70 Z699 70) 80),(R u80 (R u70 Z699 70) 80)⟩,(R (R (R Z1867 u68 68) u104 104) u116 116),(R u121 Z2980 121),(R (R Z4288 u20 20) u112 112)⟩,⟨⟨(R u91 Z967 91),(R (R Z7137 u71 71) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2159 108),Z3265,(R Z4696 u56 56)⟩,⟨⟨(R u91 Z1382 91),Z7526,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2431 u112 112),Z3519,(R (R Z5314 u20 20) u22 22)⟩⟩,⟨⟨⟨Z472,Z5588,Z472,Z472⟩,(R u24 Z1617 24),(R Z2829 u56 56),Z3880⟩,⟨⟨(R u70 Z715 70),(R Z6610 u104 104),(R u70 Z715 70),(R u70 Z715 70)⟩,(R u101 Z1899 101),(R u57 Z3106 57),(R Z4396 u112 112)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z7166 u71 71),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u108 Z2263 108),Z3297,(R (R Z4945 u20 20) u112 112)⟩,⟨⟨(R u91 Z1421 91),Z7559,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2553 52),Z3589,(R Z5340 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5353 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1427 91),Z7691,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2573,Z3615⟩,⟨⟨Z497,Z5593,Z497,Z497⟩,(R u80 Z1648 80),Z2841,Z3888⟩,⟨⟨(R u80 Z753 80),(R Z7037 u71 71),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u101 (R u70 Z1938 70) 101),(R u121 Z3138 121),(R Z4444 u112 112)⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z7206,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R (R u108 Z2272 108) u112 112),Z3308,Z4994⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5383 u20 20) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1506,Z7726,Z1506,Z1506⟩,(R Z2642 u116 116),Z3691⟩,⟨⟨(R u91 Z557 91),Z5760,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1759,(R u121 Z2933 121),Z4135⟩,⟨⟨(R u65 Z859 65),(R Z7063 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1996 101),Z3193,Z4548⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7270 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2325,Z3353,(R Z5086 u20 20)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5419 u22 22),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1540,Z7761,Z1540,Z1540⟩,(R u101 Z2738 101),Z3783⟩,⟨⟨(R Z666 u69 69),(R Z6136 u71 71),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1819,(R u57 Z2952 57),(R Z4228 u112 112)⟩,⟨⟨Z925,(R Z7123 u71 71),Z925,Z925⟩,Z2135,Z3219,Z4644⟩,⟨⟨Z1355,(R Z7362 u104 104),Z1355,Z1355⟩,(R Z2379 u112 112),Z3447,(R Z5206 u20 20)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z5469 u22 22) u56 56),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1580 91),(R Z7810 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2794,Z3859⟩,⟨⟨Z704,Z6530,Z704,Z704⟩,(R u37 Z1883 37),(R u57 (R u27 Z3014 27) 57),(R Z4308 u20 20)⟩,⟨⟨(R u91 Z982 91),(R Z7144 u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2193 u44 44),Z3274,(R Z4716 u56 56)⟩,⟨⟨(R u91 Z1388 91),Z7534,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2449,Z3547,(R Z5327 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5359 u20 20) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1455 21),(R Z7697 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2585,Z3633⟩,⟨⟨Z505,(R (R Z5634 u56 56) u112 112),Z505,Z505⟩,(R u37 (R u1 Z1666 1) 37),Z2856,(R Z4060 u20 20)⟩,⟨⟨(R Z776 u71 71),(R Z7044 u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,Z1958,(R u121 Z3150 121),Z4468⟩,⟨⟨(R u24 Z1158 24),Z7212,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u37 Z2278 37),Z3317,(R (R Z5038 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5399 u20 20) u56 56) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1513,Z7735,Z1513,Z1513⟩,(R u52 Z2650 52),Z3708⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z5773 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,Z1765,(R u121 Z2939 121),Z4152⟩,⟨⟨Z883,(R Z7085 u71 71),Z883,Z883⟩,(R (R Z2032 u38 38) u56 56),Z3199,(R Z4564 u112 112)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7310,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2342,Z3384,(R Z5091 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5433 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1545,(R Z7771 u104 104),Z1545,Z1545⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3811⟩,⟨⟨Z677,(R Z6157 u71 71),Z677,Z677⟩,(R u4 Z1825 4),(R u121 Z2973 121),(R (R Z4256 u20 20) u22 22)⟩,⟨⟨Z931,(R Z7128 u71 71),Z931,Z931⟩,Z2148,Z3245,(R (R Z4660 u56 56) u112 112)⟩,⟨⟨(R u27 Z1365 27),(R Z7375 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2388,Z3465,Z5235⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5487 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1590 91),Z2801,Z3864⟩,⟨⟨(R u80 (R u70 Z708 70) 80),(R Z6540 u104 104),(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,(R u101 Z1890 101),(R u121 (R u91 Z3040 91) 121),(R Z4352 u22 22)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R Z7150 u71 71) u104 104),(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,(R u108 Z2205 108),Z3283,Z4732⟩,⟨⟨Z1394,(R Z7541 u104 104),Z1394,Z1394⟩,(R u121 Z2516 121),Z3563,(R Z5331 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5366 u20 20) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1495 u85 85),Z7704,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2589 u116 116),Z3641⟩,⟨⟨Z509,Z5705,Z509,Z509⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2908 u88 88) u104 104) u116 116),Z4080⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z7050 u71 71),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u37 Z1962 37),Z3173,Z4516⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z7247,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,(R u101 Z2307 101),Z3326,(R Z5076 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5403 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1528,(R Z7742 u104 104),Z1528,Z1528⟩,(R (R u52 (R Z2673 u20 20) 52) u56 56),Z3743⟩,⟨⟨Z628,(R (R Z5819 u56 56) u112 112),Z628,Z628⟩,Z1800,(R u121 Z2943 121),Z4172⟩,⟨⟨(R Z907 u20 20),(R Z7090 u71 71),(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3203,Z4580⟩,⟨⟨Z1329,(R Z7345 u104 104),Z1329,Z1329⟩,(R Z2351 u38 38),Z3413,Z5136⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),(R Z5444 u22 22),(R (R (R u4 Z166 4) u8 8) u20 20),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨(R u27 Z1554 27),Z7782,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2781,Z3817⟩,⟨⟨(R Z694 u16 16),(R Z6202 u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u52 (R u4 Z1834 4) 52),(R u121 Z2977 121),(R Z4275 u20 20)⟩,⟨⟨Z935,(R Z7134 u71 71),Z935,Z935⟩,(R u108 Z2156 108),Z3260,(R Z4680 u56 56)⟩,⟨⟨(R u91 Z1379 91),Z7521,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2427,Z3495,Z5255⟩⟩,⟨⟨⟨Z459,Z5529,Z459,Z459⟩,(R u91 Z1597 91),Z2805,Z3875⟩,⟨⟨(R u80 (R u70 Z712 70) 80),Z6580,(R u80 (R u70 Z712 70) 80),(R u80 (R u70 Z712 70) 80)⟩,(R u101 Z1895 101),(R u108 Z3097 108),(R Z4368 u22 22)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7161 u71 71),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u108 Z2253 108),Z3292,(R Z4939 u20 20)⟩,⟨⟨(R u27 Z1400 27),Z7552,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2537,Z3570,(R Z5337 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5378 u20 20) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1500,(R Z7710 u104 104),Z1500,Z1500⟩,(R u52 Z2604 52),Z3663⟩,⟨⟨(R u27 Z522 27),(R Z5735 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1734 u38 38),(R u57 Z2917 57),Z4112⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z7058 u71 71),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u37 Z1972 37),Z3181,Z4532⟩,⟨⟨(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56),Z7256,(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56),(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56)⟩,(R u101 Z2316 101),Z3339,(R Z5082 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5408 u20 20) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1535,(R Z7747 u104 104),Z1535,Z1535⟩,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨⟨(R Z644 u5 5),(R Z6102 u71 71),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1813,(R u57 Z2948 57),Z4200⟩,⟨⟨Z920,(R Z7118 u71 71),Z920,Z920⟩,(R u121 Z2102 121),Z3208,(R Z4608 u56 56)⟩,⟨⟨Z1350,Z7357,Z1350,Z1350⟩,Z2374,Z3437,(R (R Z5201 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u72 (R u70 Z289 70) 72),(R Z5461 u22 22),(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R u27 Z1565 27),(R Z7803 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2790,Z3824⟩,⟨⟨(R u80 Z700 80),(R Z6370 u104 104),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u37 Z1878 37),(R u121 Z2981 121),(R Z4292 u20 20)⟩,⟨⟨(R u91 Z970 91),(R Z7139 u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2160,Z3267,Z4700⟩,⟨⟨(R u91 Z1383 91),Z7528,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2432 u112 112),Z3524,(R (R Z5315 u20 20) u22 22)⟩⟩,⟨⟨⟨Z475,Z5589,Z475,Z475⟩,(R u24 Z1621 24),(R Z2830 u56 56),Z3881⟩,⟨⟨(R u70 Z717 70),(R Z6618 u104 104),(R u70 Z717 70),(R u70 Z717 70)⟩,(R u101 Z1901 101),(R u57 Z3112 57),Z4416⟩,⟨⟨(R u70 Z1138 70),(R Z7170 u71 71),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u108 Z2265 108),Z3299,(R Z4947 u20 20)⟩,⟨⟨(R u91 Z1422 91),Z7560,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2554 52),Z3595,(R Z5342 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5356 u20 20) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1428 91),Z7694,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2574,Z3616⟩,⟨⟨Z498,Z5595,Z498,Z498⟩,(R u80 Z1651 80),Z2853,Z3890⟩,⟨⟨(R u80 Z754 80),(R Z7039 u71 71),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u101 Z1939 101),(R u121 Z3142 121),(R Z4456 u56 56)⟩,⟨⟨Z1148,(R Z7207 u104 104),Z1148,Z1148⟩,(R (R u108 Z2274 108) u112 112),Z3312,(R Z4995 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5386 u20 20) u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1507,Z7731,Z1507,Z1507⟩,(R Z2644 u116 116),Z3692⟩,⟨⟨(R u91 Z558 91),(R (R Z5770 u56 56) u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1760,(R u121 Z2934 121),Z4136⟩,⟨⟨(R u65 Z866 65),(R Z7065 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1998 101),Z3194,Z4552⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7278,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2329,Z3357,(R Z5088 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5427 u22 22) u56 56),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1541,Z7766,Z1541,Z1541⟩,(R u101 Z2740 101),Z3794⟩,⟨⟨(R Z668 u69 69),(R (R Z6138 u71 71) u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u52 Z1821 52),(R u57 Z2953 57),Z4244⟩,⟨⟨Z927,(R Z7125 u71 71),Z927,Z927⟩,(R Z2140 u44 44),Z3232,Z4648⟩,⟨⟨Z1356,(R Z7371 u104 104),Z1356,Z1356⟩,Z2380,Z3449,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5470 u22 22),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1584 91),(R Z7815 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2796,Z3860⟩,⟨⟨(R u70 Z705 70),Z6532,(R u70 Z705 70),(R u70 Z705 70)⟩,(R u37 Z1885 37),(R u57 (R u27 Z3015 27) 57),(R Z4312 u20 20)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z7146 u71 71) u104 104),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R u108 Z2197 108),Z3276,(R Z4720 u56 56)⟩,⟨⟨(R u91 Z1389 91),Z7537,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2457 u16 16) u44 44),Z3548,(R Z5328 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5360 u20 20),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1470,Z7699,Z1470,Z1470⟩,Z2586,Z3635⟩,⟨⟨Z506,Z5671,Z506,Z506⟩,(R u37 (R u1 Z1672 1) 37),Z2857,Z4068⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z7045 u71 71) u104 104),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u37 Z1959 37),Z3155,Z4476⟩,⟨⟨(R u21 Z1164 21),Z7238,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2285 37),Z3319,(R Z5057 u20 20)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5400 u20 20) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1516,Z7736,Z1516,Z1516⟩,(R u52 Z2655 52),Z3716⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5778,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,Z1787,(R u121 Z2940 121),Z4156⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z7086 u71 71),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,(R (R Z2033 u8 8) u38 38),Z3200,Z4568⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7311,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2345,Z3385,Z5115⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5436 u22 22) u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1550,(R Z7773 u104 104),Z1550,Z1550⟩,(R (R Z2778 u22 22) u38 38),Z3813⟩,⟨⟨Z678,(R Z6158 u71 71),Z678,Z678⟩,(R u52 (R u4 Z1828 4) 52),(R u121 Z2974 121),(R Z4259 u20 20)⟩,⟨⟨Z932,(R (R Z7129 u71 71) u104 104),Z932,Z932⟩,Z2150,Z3251,(R Z4664 u112 112)⟩,⟨⟨(R u27 Z1372 27),Z7512,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2389,Z3488,Z5249⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5491 u22 22) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1591 91),Z2802,Z3866⟩,⟨⟨(R u80 Z709 80),Z6558,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u101 Z1891 101),(R u121 (R u91 Z3041 91) 121),(R (R Z4356 u22 22) u56 56)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R Z7151 u71 71) u104 104),(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,Z2207,(R Z3286 u56 56),Z4909⟩,⟨⟨(R u27 Z1395 27),(R Z7543 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2525 121),Z3564,(R (R Z5333 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5369 u20 20) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1496,(R Z7706 u104 104),Z1496,Z1496⟩,(R Z2591 u116 116),Z3642⟩,⟨⟨Z510,(R Z5713 u56 56),Z510,Z510⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2909 u88 88) u104 104),Z4084⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z7051 u71 71),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u37 Z1969 37),Z3174,Z4520⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z7249 u104 104),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,(R u101 Z2310 101),Z3327,(R Z5078 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5404 u20 20) u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1530,(R Z7743 u104 104),Z1530,Z1530⟩,Z2700,Z3746⟩,⟨⟨(R Z640 u5 5),(R Z5850 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1801,(R u121 Z2945 121),(R Z4176 u56 56)⟩,⟨⟨(R (R Z909 u20 20) u22 22),(R Z7092 u71 71),(R (R Z909 u20 20) u22 22),(R (R Z909 u20 20) u22 22)⟩,(R u57 Z2067 57),Z3204,Z4584⟩,⟨⟨Z1330,Z7352,Z1330,Z1330⟩,(R Z2353 u38 38),Z3417,Z5156⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),(R Z5452 u22 22),(R (R (R u4 Z167 4) u8 8) u20 20),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨(R u27 Z1558 27),Z7785,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2784,Z3820⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R Z6262 u104 104),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,(R u52 (R u4 Z1837 4) 52),(R u121 Z2978 121),(R Z4276 u20 20)⟩,⟨⟨(R u27 Z954 27),(R Z7135 u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2157 108),Z3262,Z4684⟩,⟨⟨(R u91 Z1380 91),(R Z7523 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2429 u112 112),Z3496,Z5256⟩⟩,⟨⟨⟨Z462,(R Z5547 u56 56),Z462,Z462⟩,(R u91 Z1598 91),Z2806,Z3876⟩,⟨⟨(R u80 Z713 80),Z6596,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u101 Z1896 101),(R Z3100 u116 116),Z4375⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z7164 u71 71),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u108 Z2257 108),Z3294,(R Z4940 u20 20)⟩,⟨⟨(R u27 Z1401 27),Z7555,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2541,Z3572,(R Z5338 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5379 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1501,(R Z7711 u104 104),Z1501,Z1501⟩,Z2632,Z3670⟩,⟨⟨(R u27 Z531 27),(R Z5736 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1735 u38 38),(R u57 Z2929 57),Z4116⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z7059 u71 71),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u37 Z1973 37),Z3183,Z4536⟩,⟨⟨(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56),(R Z7257 u104 104),(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56),(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56)⟩,(R u101 Z2317 101),Z3341,(R Z5083 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5409 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1536,Z7754,Z1536,Z1536⟩,(R u101 Z2729 101),Z3758⟩,⟨⟨Z647,(R Z6114 u71 71),Z647,Z647⟩,Z1814,(R u57 Z2949 57),Z4204⟩,⟨⟨Z921,(R Z7119 u71 71),Z921,Z921⟩,(R u121 Z2106 121),Z3209,Z4616⟩,⟨⟨Z1352,Z7359,Z1352,Z1352⟩,(R Z2376 u112 112),Z3441,(R Z5202 u20 20)⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),(R Z5462 u22 22),(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u27 Z1570 27),(R Z7805 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2791,Z3841⟩,⟨⟨(R u80 Z701 80),(R Z6372 u104 104),(R u80 Z701 80),(R u80 Z701 80)⟩,(R u37 Z1879 37),(R u121 Z2982 121),(R Z4296 u20 20)⟩,⟨⟨(R u91 Z971 91),(R Z7140 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2161,Z3268,Z4704⟩,⟨⟨(R u91 Z1384 91),Z7529,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2433 u112 112),Z3525,(R (R (R Z5320 u20 20) u22 22) u112 112)⟩⟩,⟨⟨⟨Z478,Z5590,Z478,Z478⟩,(R Z1629 u16 16),Z2834,Z3882⟩,⟨⟨Z724,(R Z6620 u104 104),Z724,Z724⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4428⟩,⟨⟨Z1139,(R Z7171 u71 71),Z1139,Z1139⟩,(R u108 Z2269 108),Z3301,(R Z4949 u20 20)⟩,⟨⟨(R u91 Z1423 91),Z7565,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2557 52),Z3598,(R Z5347 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5357 u20 20),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1429 91),Z7695,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2577,Z3619⟩,⟨⟨Z501,Z5596,Z501,Z501⟩,(R Z1654 u88 88),Z2854,Z4052⟩,⟨⟨(R u80 Z757 80),(R Z7042 u71 71),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u101 (R u70 Z1940 70) 101),(R u121 Z3143 121),Z4460⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z7209,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R (R u108 Z2275 108) u112 112),(R Z3313 u112 112),Z4999⟩⟩,⟨⟨⟨Z35,(R Z5388 u20 20),Z35,Z35⟩,⟨Z1510,Z7732,Z1510,Z1510⟩,(R Z2645 u116 116),Z3694⟩,⟨⟨Z565,(R Z5771 u112 112),Z565,Z565⟩,Z1761,(R u121 Z2936 121),Z4140⟩,⟨⟨(R u65 Z872 65),(R Z7066 u71 71),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R Z2009 u71 71) u104 104),Z3195,Z4556⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7280,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2330,Z3359,(R Z5089 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5431 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1543,Z7767,Z1543,Z1543⟩,Z2753,Z3799⟩,⟨⟨(R Z669 u69 69),(R (R Z6140 u71 71) u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u4 Z1822 4),(R u57 Z2955 57),Z4248⟩,⟨⟨Z929,(R Z7126 u71 71),Z929,Z929⟩,(R u108 Z2144 108),Z3233,(R Z4652 u112 112)⟩,⟨⟨Z1357,(R Z7372 u104 104),Z1357,Z1357⟩,(R Z2381 u112 112),Z3456,(R (R Z5215 u22 22) u112 112)⟩⟩,⟨⟨⟨Z406,(R Z5472 u22 22),Z406,Z406⟩,(R u91 Z1585 91),Z2797,Z3861⟩,⟨⟨(R u70 Z706 70),Z6536,(R u70 Z706 70),(R u70 Z706 70)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 (R u91 Z3029 91) 121),(R Z4332 u22 22)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R Z7147 u71 71) u104 104),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u108 Z2201 108),Z3277,Z4724⟩,⟨⟨(R u91 Z1391 91),Z7538,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2458 u16 16) u44 44),Z3550,(R Z5329 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5361 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1476,Z7702,Z1476,Z1476⟩,Z2587,Z3637⟩,⟨⟨Z507,Z5675,Z507,Z507⟩,(R u101 (R u65 Z1692 65) 101),Z2858,Z4072⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z7047 u71 71),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u37 Z1960 37),Z3158,Z4504⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z7240 u104 104),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,(R u37 Z2291 37),Z3321,Z5061⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5401 u20 20) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1519,Z7739,Z1519,Z1519⟩,(R u52 Z2661 52),Z3718⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5787,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,Z1788,(R u121 Z2941 121),(R Z4164 u112 112)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z7087 u71 71) u104 104),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3201,Z4572⟩,⟨⟨Z1307,(R Z7312 u104 104),Z1307,Z1307⟩,Z2348,Z3388,(R Z5131 u112 112)⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),(R Z5441 u22 22),(R (R (R u4 Z162 4) u8 8) u20 20),(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨Z1551,(R Z7774 u104 104),Z1551,Z1551⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3814⟩,⟨⟨Z681,(R Z6159 u71 71),Z681,Z681⟩,(R u52 Z1830 52),(R u121 Z2975 121),(R Z4264 u20 20)⟩,⟨⟨Z933,(R Z7131 u71 71),Z933,Z933⟩,(R u108 Z2154 108),Z3257,(R Z4668 u112 112)⟩,⟨⟨(R u27 Z1377 27),(R Z7514 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2392,Z3489,(R Z5251 u112 112)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5492 u22 22) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1592 91),Z2803,Z3868⟩,⟨⟨(R u80 Z710 80),Z6564,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u101 Z1892 101),Z3052,(R Z4360 u22 22)⟩,⟨⟨(R u21 Z1053 21),(R Z7158 u71 71),(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z2222,(R Z3290 u56 56),Z4925⟩,⟨⟨(R u27 Z1397 27),(R Z7544 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2529 121),Z3566,(R Z5334 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5376 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1498 u85 85),(R Z7707 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2594,Z3645⟩,⟨⟨Z511,Z5714,Z511,Z511⟩,Z1712,(R (R (R Z2910 u88 88) u104 104) u116 116),Z4088⟩,⟨⟨(R u80 Z815 80),(R Z7052 u71 71),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u37 Z1970 37),Z3178,Z4524⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z7251,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R u101 Z2311 101),Z3331,(R Z5079 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5405 u20 20),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1531,(R Z7745 u104 104),Z1531,Z1531⟩,(R u37 Z2703 37),Z3747⟩,⟨⟨(R Z642 u5 5),(R Z5851 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1811,Z2946,Z4180⟩,⟨⟨Z910,(R Z7093 u71 71),Z910,Z910⟩,(R u121 Z2093 121),Z3206,Z4588⟩,⟨⟨Z1331,(R Z7354 u104 104),Z1331,Z1331⟩,(R Z2354 u38 38),Z3432,(R Z5195 u20 20)⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z5454 u22 22),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u27 Z1559 27),Z7786,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2786,Z3821⟩,⟨⟨(R u80 Z698 80),(R Z6264 u104 104),(R u80 Z698 80),(R u80 Z698 80)⟩,(R u108 Z1846 108),(R u121 Z2979 121),(R Z4280 u20 20)⟩,⟨⟨(R u91 Z964 91),(R Z7136 u71 71),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2158 108),Z3264,Z4688⟩,⟨⟨(R u91 Z1381 91),Z7525,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2430 u112 112),Z3517,(R (R Z5313 u20 20) u22 22)⟩⟩,⟨⟨⟨Z471,Z5550,Z471,Z471⟩,Z1606,Z2824,Z3879⟩,⟨⟨(R u70 Z714 70),(R Z6606 u104 104),(R u70 Z714 70),(R u70 Z714 70)⟩,(R u101 Z1898 101),Z3105,Z4384⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z7165 u71 71),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u108 Z2258 108),Z3295,(R Z4942 u20 20)⟩,⟨⟨(R u27 Z1404 27),Z7558,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2544 52),Z3575,(R Z5339 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5380 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1503,Z7720,Z1503,Z1503⟩,Z2639,Z3689⟩,⟨⟨(R u91 Z548 91),(R Z5737 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1737 u38 38),(R u121 Z2930 121),Z4124⟩,⟨⟨Z830,(R (R Z7060 u71 71) u104 104),Z830,Z830⟩,(R u37 Z1974 37),Z3186,(R Z4540 u56 56)⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z7263,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,(R u101 Z2320 101),Z3351,(R (R Z5084 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5412 u20 20) u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1537,Z7758,Z1537,Z1537⟩,(R u101 Z2732 101),Z3762⟩,⟨⟨Z660,(R Z6126 u71 71),Z660,Z660⟩,Z1817,(R u57 Z2950 57),Z4216⟩,⟨⟨Z922,(R (R Z7120 u71 71) u104 104),Z922,Z922⟩,(R u121 Z2109 121),Z3210,(R Z4624 u112 112)⟩,⟨⟨Z1353,Z7360,Z1353,Z1353⟩,(R Z2377 u112 112),Z3443,(R Z5203 u20 20)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5463 u22 22),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1571 27),(R Z7806 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2792,Z3854⟩,⟨⟨(R u70 Z702 70),Z6522,(R u70 Z702 70),(R u70 Z702 70)⟩,(R u37 Z1880 37),(R u57 (R u27 Z3003 27) 57),(R (R Z4300 u20 20) u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z7142 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2168,Z3270,Z4708⟩,⟨⟨(R u91 Z1385 91),Z7530,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2437,Z3545,(R (R Z5321 u20 20) u22 22)⟩⟩,⟨⟨⟨Z484,(R Z5591 u112 112),Z484,Z484⟩,(R u80 Z1635 80),Z2837,Z3883⟩,⟨⟨Z739,(R Z6622 u104 104),Z739,Z739⟩,(R u101 Z1936 101),(R u121 Z3136 121),Z4432⟩,⟨⟨(R u70 Z1140 70),Z7182,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R (R u108 Z2270 108) u112 112),Z3303,Z4979⟩,⟨⟨(R u91 Z1424 91),Z7688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2560,Z3602,(R (R Z5348 u20 20) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16991 ok16991)
