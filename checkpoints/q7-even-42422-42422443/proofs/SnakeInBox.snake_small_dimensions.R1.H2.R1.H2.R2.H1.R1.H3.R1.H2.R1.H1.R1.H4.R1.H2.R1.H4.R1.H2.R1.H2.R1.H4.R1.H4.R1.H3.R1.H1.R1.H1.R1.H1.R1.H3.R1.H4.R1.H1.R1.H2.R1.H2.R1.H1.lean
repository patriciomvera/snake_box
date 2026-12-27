import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634616894) (lf 6493884492663606050824) (lf 57349)) (node (lf 6778331141) (lf 711652308504789016) (lf 999907975236288582) (lf 6778331141)) (node (lf 8523341883) (lf 756691608480841758) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8264979106917989695528) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3178761) (lf 8560009903114404757516) (lf 1155085)) (node (lf 3288702989) (lf 1008913529518686238) (lf 3288702989) (lf 3288702989)) (node (lf 127008023044231) (lf 7895909108658213191704) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063176) (lf 8486511175887282241582) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3825410057) (lf 3440955) (lf 10335420442) (lf 3825410057)) (node (lf 132503030833297) (lf 131953073414190) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 9297870667660967264284) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 9150621011627589025888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117414157133615939724) (lf 3408249) (lf 120958090969136) (lf 8117414157133615939724)) (node (lf 4094124059) (lf 139651400097918) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 9150341752166807830558) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 11811577904) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1335435) (lf 70927023841377) (lf 96766150443016) (lf 1335435)) (node (lf 8486285992611741450374) (lf 131954482806808) (lf 8707863122861712195676) (lf 8486285992611741450374)) (node (lf 70922862583857) (lf 1035920282936459304) (lf 70922862583857) (lf 70922862583857)) (node (lf 134156258156770) (lf 8265105207707556298792) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 148439304618014) (lf 3408153) (lf 8781496932788888633356) (lf 148439304618014)) (node (lf 1062952877965025420) (lf 864783491928686632) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876611) (lf 6641584554839210524696) (lf 876611) (lf 876611)) (node (lf 1126030764565946594) (lf 1080969475765305396) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 50031738740763) (lf 3162443) (lf 1071941381092147226) (lf 50031738740763)) (node (lf 1532083) (lf 1116999922052169780) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 9297933718055750565916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056437) (lf 806221308240166920) (lf 2056437) (lf 2056437))) (node (node (lf 855771900802187414) (lf 3441023) (lf 8191345257408394657840) (lf 855771900802187414)) (node (lf 68723570860085) (lf 1026943873429831776) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 9297969747952281223198) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 16577429564) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617319431) (lf 141304359002337) (lf 130851011411976) (lf 2617319431)) (node (lf 128104984289447) (lf 109961632899100) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 1026916382216585262) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 1080959579623637036) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3277089) (lf 1044912086343876620) (lf 10403111059)) (node (lf 104465417232550) (lf 878297596391964716) (lf 104465417232550) (lf 104465417232550)) (node (lf 1925259) (lf 8486340027006813945880) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 9150548933142830039098) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 51129505521691) (lf 3293533) (lf 10738073632) (lf 51129505521691)) (node (lf 1564851) (lf 1135014320964337722) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 7084387479601361141788) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 9396215820) (lf 8389599349) (lf 8389599349))) (node (node (lf 53330676293657) (lf 107213927612460) (lf 8560181066288524214332) (lf 53330676293657)) (node (lf 106115557187757) (lf 1117018061242564708) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 9150611968144450551838) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 14898937907) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9740061028098481635332) (lf 141303956119745) (lf 8781695088973470040072) (lf 9740061028098481635332)) (node (lf 163834346455084) (lf 1144000076588236828) (lf 163834346455084) (lf 163834346455084)) (node (lf 9445602263833815416992) (lf 131956428898400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659625) (lf 6862999539014284247086) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2080563219) (lf 3260721) (lf 720660608143589402) (lf 2080563219)) (node (lf 1369129474381414440) (lf 131954482970668) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 909391) (lf 9298167903037351002136) (lf 909391) (lf 909391)) (node (lf 132507192058031) (lf 1008923977697722454) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537361549) (lf 3309929) (lf 1071944679627030560) (lf 10537361549)) (node (lf 4362543129) (lf 1135012668542779456) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 8412724189696705167388) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 846761400327438362) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863938193) (lf 123158389719136) (lf 122060555403356) (lf 123705863938193)) (node (lf 139100905971885) (lf 1135043458626453624) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313249) (lf 8264925063722461151272) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653533) (lf 17181892736) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 548871) (lf 141304358887615) (lf 8559919828922833928200) (lf 548871)) (node (lf 1315106069726691332) (lf 810731505138958360) (lf 1153030364848586822) (lf 1315106069726691332)) (node (lf 12953575611) (lf 837756401773658142) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 9297996775047603634216) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206988891270258692) (lf 3178765) (lf 96766418878476) (lf 1206988891270258692)) (node (lf 59926672416781) (lf 131954482855966) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9150287705672744402968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 9150620984139798331438) (lf 1925227) (lf 1925227))) (node (node (lf 88520954929289) (lf 3309885) (lf 129752707727386) (lf 88520954929289)) (node (lf 132504104607889) (lf 1135014320159031342) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 900812294920142876) (lf 1761367) (lf 1761367)) (node (lf 141303419347121) (lf 9298276029010826690656) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214846487) (lf 3539321) (lf 130853695766576) (lf 2214846487)) (node (lf 855787295844221082) (lf 1026937276360065108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 900814494077648926) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284712) (lf 891811144321777712) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597603) (lf 70927023611969) (lf 8191147077034557440008) (lf 1597603)) (node (lf 57727112241161) (lf 1135014318682636312) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738221944865) (lf 1144006673993547816) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 9298167911833444024360) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 97317584773261) (lf 3277083) (lf 122055186694156) (lf 97317584773261)) (node (lf 401455) (lf 963877533915988008) (lf 401455) (lf 401455)) (node (lf 1679555) (lf 9150341748868272947224) (lf 1679555) (lf 1679555)) (node (lf 1639370194860933164) (lf 9150593965840568942644) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10404369013426501156891) (lf 3293515) (lf 6936768493214165762080) (lf 10404369013426501156891)) (node (lf 11363716799950966136882) (lf 878307492936286266) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167513) (lf 7895990175650529263644) (lf 5839167513) (lf 5839167513)) (node (lf 2056439) (lf 16577003528) (lf 2056439) (lf 2056439))) (node (node (lf 999903581619609750) (lf 3309953) (lf 8560289146082511536176) (lf 999903581619609750)) (node (lf 35738221977645) (lf 1117015862219309152) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 8412553054010376405022) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 1044938479656304700) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 581639) (lf 141304358969537) (lf 8191246156226359771144) (lf 581639)) (node (lf 128104984289417) (lf 963877533110681628) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115557105825) (lf 1135006071808557108) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 7084387488397454164012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295670937) (lf 3227941) (lf 8560280119092047478796) (lf 14295670937)) (node (lf 1071961176731410598) (lf 878304193461829676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480269) (lf 1008916277895102488) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 9150593969139103825978) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537319477261) (lf 3244383) (lf 129753110380576) (lf 33537319477261)) (node (lf 1564823) (lf 954870336271843392) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 900825489059872796) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 1112497969007476748) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357631633) (lf 107214464483380) (lf 120959567364166) (lf 88521357631633)) (node (lf 103916399665309) (lf 1144039659006836836) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051105) (lf 6420241649148895789096) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658288700) (lf 15570722920) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110510650499205) (lf 9482770506747171569856) (lf 84671790792716) (lf 110510650499205)) (node (lf 1417261) (lf 878296495940796446) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 1117018061578109028) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 7084387489496965791790) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3391797) (lf 7305703371390492999706) (lf 10671562903)) (node (lf 132503030849709) (lf 878300895061114926) (lf 132503030849709) (lf 132503030849709)) (node (lf 184724396580942) (lf 9150620972045170425880) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 1135030264822464608) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 3309933) (lf 8707854082677108604960) (lf 121506572230797)) (node (lf 8120639513) (lf 116561655914580) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 9298167905236374257692) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 991351) (lf 135800021450778) (lf 991351) (lf 991351))) (node (node (lf 123708011454617) (lf 126456924602470) (lf 140752253354076) (lf 123708011454617)) (node (lf 9298023808194401697964) (lf 1144052856904466556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010214945) (lf 9297942731852075089960) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527037) (lf 990900781685899334) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138821) (lf 140203773386943) (lf 84671522357256) (lf 1138821)) (node (lf 6912548903) (lf 109964250251288) (lf 999920069864292432) (lf 6912548903)) (node (lf 12819325103) (lf 131951999713310) (lf 12819325103) (lf 12819325103)) (node (lf 7852630117) (lf 8265006128515753967656) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 3293453) (lf 8191147079233580695564) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 1135014319085289502) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490503816) (lf 6641539518842936737816) (lf 13490503816) (lf 13490503816)) (node (lf 893035) (lf 1144046258425413678) (lf 893035) (lf 893035))) (node (node (lf 101715631349897) (lf 3440961) (lf 8117459189826991996954) (lf 101715631349897)) (node (lf 8855301943827497320592) (lf 109964250480692) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470535) (lf 9150341751067296202780) (lf 52232641470535) (lf 52232641470535)) (node (lf 1085498367919587504) (lf 1135039062794535012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 8191246178216592326704) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 1135023667417153620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 8264925058224903012382) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315186360) (lf 999895880608145456) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 73733) (lf 70926620958785) (lf 7305757404690416893960) (lf 73733)) (node (lf 3825541129) (lf 878296495806578716) (lf 3825541129) (lf 3825541129)) (node (lf 70922862534705) (lf 864785696119324716) (lf 70922862534705) (lf 70922862534705)) (node (lf 108203214782563847118569510) (lf 9150620980841263448104) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 96766755176584) (lf 3440925) (lf 140746884644876) (lf 96766755176584)) (node (lf 7449485359) (lf 1035935127954047016) (lf 7449485359) (lf 7449485359)) (node (lf 1695939) (lf 8264952076524132401176) (lf 1695939) (lf 1695939)) (node (lf 132507057873069) (lf 1144046258828066868) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6862900449933387776138) (lf 3244369) (lf 8117360113933724549152) (lf 6862900449933387776138)) (node (lf 516153) (lf 1008908580441292858) (lf 516153) (lf 516153)) (node (lf 8120967253) (lf 9297942725255005323292) (lf 8120967253) (lf 8120967253)) (node (lf 2056419) (lf 1112516660436992008) (lf 2056419) (lf 2056419))) (node (node (lf 35736342749213) (lf 107212853870620) (lf 12617121852) (lf 35736342749213)) (node (lf 68723839311917) (lf 1135030264486920288) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 1008916278297755678) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846119099) (lf 13288529990) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355901063) (lf 141304224751857) (lf 8191345235418162102280) (lf 13355901063)) (node (lf 1044931881915957384) (lf 1026927927893983260) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 141300197695665) (lf 123158725263456) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500754985) (lf 9298023798844391161900) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954862087519273106) (lf 3424553) (lf 8560289126291302236172) (lf 954862087519273106)) (node (lf 35737416622125) (lf 954870334929666092) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 9150539907251877609496) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 1117024661466447930) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478020867438799962124) (lf 3514795) (lf 8117459193125526880288) (lf 10478020867438799962124)) (node (lf 2023575) (lf 1026926277485690944) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 1026930676673052700) (lf 14967070875) (lf 14967070875)) (node (lf 7852433461) (lf 999876089398845452) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910169) (lf 107215269789760) (lf 130855172161606) (lf 106113677910169)) (node (lf 139100906021021) (lf 1135033563021803622) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 900814494748737576) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768221) (lf 15839158380) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 6198790635083801870468) (lf 3162371) (lf 8191048000041778364428) (lf 6198790635083801870468)) (node (lf 7315267629) (lf 837756401438113822) (lf 7315267629) (lf 7315267629)) (node (lf 56630687948871) (lf 139654084034686) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 8486340039101441851438) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546503) (lf 3359031) (lf 8560081968405024210970) (lf 10671546503)) (node (lf 106114751783057) (lf 878307492130979886) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580942) (lf 6641539521041959993372) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 8265105231896812109908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14832378013) (lf 3285391) (lf 9445732852826087604256) (lf 14832378013)) (node (lf 16711622837) (lf 125357748478052) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 9150620974244193681436) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 10737836064) (lf 2040055) (lf 2040055))) (node (node (lf 8265006124671624773784) (lf 136352529252472) (lf 140752387571806) (lf 8265006124671624773784)) (node (lf 9298023808193998979228) (lf 774704907478728732) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345474209) (lf 8264952085320225423400) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 127555362160720) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 9445881518900173848766) (lf 8559982879317617229832) (lf 1138823)) (node (lf 11745419427) (lf 1008889888743620632) (lf 1062971565098647632) (lf 11745419427)) (node (lf 17114325167) (lf 837761899331797032) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 9371810772940340330536) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7527046286980775231620) (lf 3244303) (lf 103363488743436) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 810740296400142376) (lf 130304812884109) (lf 130304812884109)) (node (lf 15570903176) (lf 8412426949922274918424) (lf 15570903176) (lf 15570903176)) (node (lf 15906726115) (lf 8264979113515059462196) (lf 15906726115) (lf 15906726115))) (node (node (lf 32437673631771) (lf 3211591) (lf 990876586591518746) (lf 32437673631771)) (node (lf 434227) (lf 1026927929504596020) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 7084324429206577840156) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 9298276032309361573990) (lf 1007715) (lf 1007715))) (node (node (lf 122606352326807) (lf 3539325) (lf 999895880608383024) (lf 122606352326807)) (node (lf 35738222026781) (lf 1035945575126450262) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424395685918) (lf 8264952079822667284510) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833435) (lf 1112519961656279088) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1155205) (lf 14167680482238152835136) (lf 120955406614536) (lf 1155205)) (node (lf 57727649128457) (lf 878300893853155356) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228421268288241696) (lf 1135001673762045996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777063) (lf 9298275998224501112872) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3440927) (lf 8781541968785162420236) (lf 1204243)) (node (lf 7449468967) (lf 1116999921246863400) (lf 7449468967) (lf 7449468967)) (node (lf 1794243) (lf 900822190256504856) (lf 1794243) (lf 1794243)) (node (lf 139104396091565) (lf 1026930678686318650) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8043618172539877081226) (lf 3473755) (lf 103364830920736) (lf 8043618172539877081226)) (node (lf 1564857) (lf 131954483085370) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 8264952078723155656732) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 806241099718197260) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293663) (lf 92368641548328) (lf 129754989428796) (lf 53330676293663)) (node (lf 68723570810909) (lf 1035953271707844708) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 8486511167091189219358) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889607261) (lf 974928) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 22541666164741) (lf 141304224686273) (lf 9445723832432693313544) (lf 22541666164741)) (node (lf 3959808045) (lf 1116978478823964700) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595545776) (lf 138551888052348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843598295080) (lf 1080987067414741036) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1237015) (lf 3309867) (lf 9445777877827245113356) (lf 1237015)) (node (lf 11215908654132681343016) (lf 1026915282369413164) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 8412724187497681911832) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538449985582) (lf 1080989267780206656) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805813403) (lf 3359079) (lf 990879885126402080) (lf 10805813403)) (node (lf 3825639465) (lf 131954281373760) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 8412679153700431380508) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 1071955127001006092) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454623) (lf 116561319952468) (lf 15570108496) (lf 123708011454623)) (node (lf 106115557073053) (lf 138554572365948) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 9150359772062875484200) (lf 8657838173) (lf 8657838173)) (node (lf 139105067049149) (lf 15973376110) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7379454317793767399558) (lf 3416479) (lf 87970325725196) (lf 7379454317793767399558)) (node (lf 4094009357) (lf 878307491057238046) (lf 4094009357) (lf 4094009357)) (node (lf 98531217821735768159698950) (lf 6641530511643681980440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 1080969475362652206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1253401) (lf 3506487) (lf 8117414153830718210074) (lf 1253401)) (node (lf 97318390276241) (lf 1008913530592428078) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 7895918118056491204636) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107241) (lf 9150593984532266614870) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12684861581) (lf 3359091) (lf 8191201142220318539824) (lf 12684861581)) (node (lf 12416524441) (lf 16107765955) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 9298275991627431346204) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2039929) (lf 98417028759584) (lf 2039929) (lf 2039929))) (node (node (lf 124256760676515) (lf 139647641542782) (lf 130857722298476) (lf 124256760676515)) (node (lf 4362592287) (lf 109961632940060) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668512) (lf 9297969753449839362088) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872510601273245884) (lf 140749501890640) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 155653) (lf 141304358985967) (lf 76974940848136) (lf 155653)) (node (lf 6778429485) (lf 878294296514854936) (lf 1044943972181082182) (lf 6778429485)) (node (lf 4228243487) (lf 774706006990356510) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 8486340035802906968104) (lf 15369789603) (lf 15369789603))) (node (node (lf 147336437276676) (lf 3211529) (lf 8707583855704349605900) (lf 147336437276676)) (node (lf 7315267629) (lf 1026907585788018718) (lf 7315267629) (lf 7315267629)) (node (lf 8486466157489772093634) (lf 8264843990133075312664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063144) (lf 1080987067548958766) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10330428900450345598984) (lf 3506491) (lf 120956614574106) (lf 10330428900450345598984)) (node (lf 106114751733905) (lf 131954482987054) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 6641584557038233780252) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363505) (lf 1117024664016584800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302559) (lf 3424633) (lf 122057602613296) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 963886881576763476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 9297915704756752678942) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956283625) (lf 12013928496) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 70927023841345) (lf 7305703361494888349704) (lf 1597579)) (node (lf 1384489) (lf 1116976279800709144) (lf 9445732885811436437596) (lf 1384489)) (node (lf 70922862583841) (lf 131952670801960) (lf 70922862583841) (lf 70922862583841)) (node (lf 134156258181349) (lf 8486511172588747358248) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 1216014783430770694) (lf 3490073) (lf 108861046964236) (lf 1216014783430770694)) (node (lf 129754989961356) (lf 878307491728326696) (lf 129754989961356) (lf 129754989961356)) (node (lf 876635) (lf 6862945483724127797272) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 1026930678283665460) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707987) (lf 3195211) (lf 8707854079378573721626) (lf 50031738707987)) (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 6641611578635998052380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 806241099449761800) (lf 2007267) (lf 2007267))) (node (node (lf 999887088878043286) (lf 3473791) (lf 8560280138883256778800) (lf 999887088878043286)) (node (lf 33539064438813) (lf 1035951072684589152) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 900822190659158046) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599019) (lf 891816092325429308) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 141304359002305) (lf 140746616209416) (lf 4764803079)) (node (lf 128104447402121) (lf 109964250284060) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744817) (lf 131953073455150) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 6862999537914772619308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 3293473) (lf 1071933684510752780) (lf 14161240211)) (node (lf 1071961176731410598) (lf 810742500255236140) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8634058124478226382986) (lf 9150422813661565763608) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 8412724206189379584058) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 33537051025421) (lf 3342685) (lf 120957017227296) (lf 33537051025421)) (node (lf 1466535) (lf 1144021520219095098) (lf 1466535) (lf 1466535)) (node (lf 104576584825608357357961242) (lf 8264979100320919928860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131109) (lf 16577036300) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164884652056) (lf 95667176431662) (lf 8781541995173441486908) (lf 10625756950164884652056)) (node (lf 106115557187741) (lf 1117018065000661092) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 9150620975343705309214) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 14899634270) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1188972293469052934) (lf 141303419248833) (lf 9445777875628221857800) (lf 1188972293469052934)) (node (lf 1342130966965370924) (lf 1144021518205829148) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1597507) (lf 1135030261064368224) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 7084360467899201519662) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080563207) (lf 3309873) (lf 8707583863400931000346) (lf 2080563207)) (node (lf 97318524526761) (lf 1116999921515298860) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972615) (lf 8486529178191163850776) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 1117010368754810966) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12684861595) (lf 3178861) (lf 1153009474127659040) (lf 12684861595)) (node (lf 8120705081) (lf 1135014321366990912) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 8486511165991677591580) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 12013748250) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454621) (lf 125353990381668) (lf 127558113624156) (lf 123708011454621)) (node (lf 139100905971869) (lf 1144050654123114616) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838161) (lf 8412499016312405999656) (lf 8657838161) (lf 8657838161)) (node (lf 141304224653501) (lf 108857020432435) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548883) (lf 141304358756543) (lf 8781280757807751200776) (lf 548883)) (node (lf 1315106070263595012) (lf 837753102903230488) (lf 8560280150977884684358) (lf 1315106070263595012)) (node (lf 12953575599) (lf 109961767157790) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9371783751342576058408) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3195149) (lf 7305703363693911605260) (lf 95117487743109)) (node (lf 4094009357) (lf 1116979578335592478) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489704943750) (lf 9297861658262689251352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 9298194936729743179822) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805780617) (lf 3350935) (lf 130852219371546) (lf 10805780617)) (node (lf 7084346957107568115856) (lf 1144021519413788718) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839151175) (lf 8264898035527627112476) (lf 5839151175) (lf 5839151175)) (node (lf 141303419314353) (lf 1080990369707769956) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6375612447) (lf 3187075) (lf 140749300564016) (lf 6375612447)) (node (lf 1126004373065261234) (lf 1035944475614822484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 8264916051025648255006) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854497302812360888) (lf 98418102501424) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 70926889590881) (lf 8707655911099364409352) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 711654512359882780) (lf 3825606697) (lf 3825606697)) (node (lf 70922862567473) (lf 783720902826508332) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273252903) (lf 1080989266169593896) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 97317584773257) (lf 3293467) (lf 127552744914956) (lf 97317584773257)) (node (lf 7449485359) (lf 1008913530189774888) (lf 7449485359) (lf 7449485359)) (node (lf 1794253) (lf 6862972505321892069400) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517228) (lf 9298167918430513791028) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10404369013426366930962) (lf 3342667) (lf 96767761055776) (lf 10404369013426366930962)) (node (lf 12685090997) (lf 109963646165050) (lf 12685090997) (lf 12685090997)) (node (lf 8120967255) (lf 8264925057125391384604) (lf 8120967255) (lf 8120967255)) (node (lf 2023651) (lf 98415418146824) (lf 2023651) (lf 2023651))) (node (node (lf 999903581552459926) (lf 83572548526104) (lf 8781650074967428808752) (lf 999903581552459926)) (node (lf 35738221977629) (lf 1117015865977405536) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612375) (lf 8486340030305348829214) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816731) (lf 1071960077420576828) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10134560903) (lf 141304358904033) (lf 999873890375827464) (lf 10134560903)) (node (lf 128105521160329) (lf 1008892087766876188) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728433) (lf 1026922979286351930) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908841) (lf 1080966176693501996) (lf 1908841) (lf 1908841))) (node (node (lf 14295670941) (lf 3309861) (lf 8707854071681992327180) (lf 14295670941)) (node (lf 130854635823270) (lf 864785690951942188) (lf 130854635823270) (lf 130854635823270)) (node (lf 129757137707148) (lf 1117002668952191000) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 9298167921729048674362) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 3277151) (lf 130852622024736) (lf 51129505521677)) (node (lf 2023615) (lf 963877535526600768) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 8486367050803601473564) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 98415686582284) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677910173) (lf 102264246198330) (lf 122059079008326) (lf 106113677910173)) (node (lf 139100906021045) (lf 1144039662764933220) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 6641602578033813061672) (lf 6510338129) (lf 6510338129)) (node (lf 114852565098911132447113276) (lf 15570231400) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 92919001391241) (lf 9482770506746634698944) (lf 7305604284502109274124) (lf 92919001391241)) (node (lf 401453) (lf 783713205909569566) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 1135032460087623780) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 7822257252446690033710) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429659287) (lf 3424565) (lf 792718202181648410) (lf 14429659287)) (node (lf 106114751783081) (lf 837765197531136046) (lf 106114751783081) (lf 106114751783081)) (node (lf 184724396580942) (lf 9298194924635115274264) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773255855) (lf 131956697792612) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121508719730843) (lf 3342701) (lf 8781641058972081029152) (lf 121508719730843)) (node (lf 12953526453) (lf 117661167542358) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 8486529180390187106332) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1040503) (lf 990890334647713818) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454609) (lf 16107307147) (lf 127558247841886) (lf 123708011454609)) (node (lf 9298023808194401697948) (lf 131951597060120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 9371729708147047514152) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 1044943977214443590) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 7305604282303086018568) (lf 1204357)) (node (lf 6912598055) (lf 954870333587488792) (lf 1044956066809086032) (lf 6912598055)) (node (lf 12819325087) (lf 1116979578671136798) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777378) (lf 1080969474959999016) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 7526974222789667537028) (lf 3326221) (lf 8560081960708442816524) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1144001176099864606) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839325832) (lf 6862900447727854010392) (lf 127556839325832) (lf 127556839325832)) (node (lf 909419) (lf 7084387492795500675124) (lf 909419) (lf 909419))) (node (node (lf 828750302635278472) (lf 3522881) (lf 8191246166121964421146) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 963877534721294388) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 47834326425623) (lf 9297915703657241051164) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837104) (lf 1144046262049292388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521357615255) (lf 3416479) (lf 8560181059691454447664) (lf 88521357615255)) (node (lf 1548349) (lf 1008923977362178134) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 8486285987109820284958) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 999895882286219312) (lf 2056315) (lf 2056315)))) (node (node (node (lf 106501) (lf 14167680482238421467232) (lf 8560136001704948105224) (lf 106501)) (node (lf 7046897705) (lf 783712106397941788) (lf 7046897705) (lf 7046897705)) (node (lf 70922862469153) (lf 1008900884195442732) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 1117024660258488360) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 96767761850508) (lf 3490077) (lf 891789697402585100) (lf 96767761850508)) (node (lf 385063) (lf 131952670761000) (lf 385063) (lf 385063)) (node (lf 1794255) (lf 8412526029114077249560) (lf 1794255) (lf 1794255)) (node (lf 139104127639725) (lf 9298276004821570879540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043492070650799079562) (lf 3260753) (lf 8191147090228696973344) (lf 8043492070650799079562)) (node (lf 516135) (lf 1008913531397734458) (lf 516135) (lf 516135)) (node (lf 6510256153) (lf 6862999529118679597084) (lf 6510256153) (lf 6510256153)) (node (lf 2056403) (lf 1071955126732570632) (lf 2056403) (lf 2056403))) (node (node (lf 53328528793629) (lf 86871083409438) (lf 120958896275516) (lf 53328528793629)) (node (lf 68723839311901) (lf 1144037459983581280) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699514015) (lf 8265105202209998159902) (lf 140202699514015) (lf 140202699514015)) (node (lf 9372081034554964132026) (lf 16577511494) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13356032135) (lf 141304224751841) (lf 8560280116893024223240) (lf 13356032135)) (node (lf 1044936279962468488) (lf 1035913685531148316) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 141300197695649) (lf 125357748519012) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500738601) (lf 1008916279237279788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087250788484) (lf 3162411) (lf 8781650055176219508748) (lf 954862087250788484)) (node (lf 35737416622121) (lf 1008900883859898412) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 8265105198911463276568) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 9298276008120105762874) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164998020239958042) (lf 3375461) (lf 8191246169420499304480) (lf 10478164998020239958042)) (node (lf 9076653869361316282518) (lf 1026927930309902400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 131954818383900) (lf 14698569883) (lf 14698569883)) (node (lf 16980582645) (lf 999897532962947084) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954585) (lf 13422952587) (lf 140750776959046) (lf 123705863954585)) (node (lf 106115557138605) (lf 1144040762276560998) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332689952801) (lf 8264916056523206393896) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768189) (lf 15838666860) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7379382255801213173892) (lf 3195139) (lf 8559982881516640485388) (lf 7379382255801213173892)) (node (lf 499757) (lf 837756396606275614) (lf 499757) (lf 499757)) (node (lf 12027736550504854511682) (lf 5829873772398985314328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 1080966176827719726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 3408183) (lf 8781442897289941483546) (lf 14429708439)) (node (lf 132504104607919) (lf 109964250431534) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549364817) (lf 6862900449926877265948) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762365821102) (lf 9150548947436481200212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914654638221) (lf 3309935) (lf 9445777888822361391136) (lf 103914654638221)) (node (lf 12953526441) (lf 125357748936804) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 9298194926834138529820) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 12013797408) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671624773776) (lf 138548129915004) (lf 129757942218856) (lf 8265006124671624773776)) (node (lf 1564735) (lf 783712106733486108) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8486313014205142695976) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 135805256138832) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 8707556831907562078216) (lf 1204359)) (node (lf 15503515811) (lf 1008913529116033048) (lf 1071978764487606352) (lf 15503515811)) (node (lf 17114325151) (lf 109962438246440) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611234) (lf 1026930677478359080) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 148437157003270) (lf 3260687) (lf 7305757406889440149516) (lf 148437157003270)) (node (lf 103365905588364) (lf 878300894658461736) (lf 103365905588364) (lf 103365905588364)) (node (lf 745551) (lf 8486213926217247342616) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 8486340042399976734772) (lf 16846266603) (lf 16846266603))) (node (node (lf 50029859676187) (lf 3227975) (lf 999883785980477466) (lf 50029859676187)) (node (lf 483379) (lf 1035935128759353396) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 900814493943431196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007667) (lf 1135043461646352504) (lf 1007667) (lf 1007667))) (node (node (lf 122608365609119) (lf 3359103) (lf 1044931877553176624) (lf 122608365609119)) (node (lf 68723839311931) (lf 131955758227542) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658223678075989245982) (lf 8412526032412612132894) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 8523833403) (lf 12616958003) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 14167680481138641207360) (lf 122054918258696) (lf 1105927)) (node (lf 57728185999369) (lf 837755301926486044) (lf 57728185999369) (lf 57728185999369)) (node (lf 96718788228421268019740704) (lf 810743600102408238) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608413863) (lf 9372062974519473537064) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1237139) (lf 3490079) (lf 9445624755439914237964) (lf 1237139)) (node (lf 7449600047) (lf 1134999473396146216) (lf 7449600047) (lf 7449600047)) (node (lf 1925315) (lf 7896044216647034552344) (lf 1925315) (lf 1925315)) (node (lf 132507057627309) (lf 1117002671233892410) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1286173) (lf 3178845) (lf 7305757417884556427296) (lf 1286173)) (node (lf 1515687) (lf 1116994971498381370) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 8412526031313100505116) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 846775145632071692) (lf 1728691) (lf 1728691))) (node (node (lf 35736342732825) (lf 107213659177000) (lf 130854501072956) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 131956697292900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161129118) (lf 1080987066475216926) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 2023504) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9740061028098481635332) (lf 141304224555201) (lf 8560289124092278980616) (lf 9740061028098481635332)) (node (lf 7181033517) (lf 1116999920441557020) (lf 7181033517) (lf 7181033517)) (node (lf 9445602264933595545760) (lf 131955623592020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404901) (lf 9150593961442522431532) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1677910035) (lf 3326251) (lf 9445795892225754628108) (lf 1677910035)) (node (lf 1369121227842879528) (lf 1026927928967725100) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 647239) (lf 8486511163792654336024) (lf 647239) (lf 647239)) (node (lf 13503584176538181550126) (lf 1117024661869101120) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88521223397517) (lf 3408231) (lf 999887084515360800) (lf 88521223397517)) (node (lf 3825639449) (lf 131954483134528) (lf 3825639449) (lf 3825639449)) (node (lf 53332555816989) (lf 8486466129995403804700) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549861) (lf 1112519959240359948) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893785) (lf 117657408987222) (lf 15838576720) (lf 106113677893785)) (node (lf 139101174472877) (lf 138554572824700) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321697) (lf 9371720700947792756776) (lf 6510321697) (lf 6510321697)) (node (lf 141304224719085) (lf 15972884590) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7305631306099873546252) (lf 7379454317793767399556)) (node (lf 7315365933) (lf 109964250300446) (lf 7315365933) (lf 7315365933)) (node (lf 127008023060679) (lf 6862891440528599253016) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 9298023799943902789678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214797335) (lf 3522871) (lf 8560136011600552755226) (lf 2214797335)) (node (lf 132503030833321) (lf 1026916381881040942) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 8264852999531353325596) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 1080989269927690336) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14832345229) (lf 3391859) (lf 8707709976285125509168) (lf 14832345229)) (node (lf 16711622825) (lf 136352865214584) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 6641584558137745408030) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121131113) (lf 1044923081459916832) (lf 8121131113) (lf 8121131113))) (node (node (lf 3557138473) (lf 139651064135806) (lf 140753327095916) (lf 3557138473)) (node (lf 8523358271) (lf 1026906486611935260) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652128) (lf 9371756729744811786280) (lf 140752589652128) (lf 140752589652128)) (node (lf 2089087) (lf 999920075568562268) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 141304358985951) (lf 630578719991365640) (lf 548869)) (node (lf 1315079681447624708) (lf 878296495538143256) (lf 1062958370958999622) (lf 1315079681447624708)) (node (lf 8523341871) (lf 783713206245113886) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 1080966176425066536) (lf 15504007331) (lf 15504007331))) (node (node (lf 147337511018500) (lf 3227913) (lf 8781370831999322030092) (lf 147337511018500)) (node (lf 33538393350157) (lf 1035935127282958366) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 8412417942723020161048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 9150593962542034059310) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805780631) (lf 3522875) (lf 122056126218266) (lf 10805780631)) (node (lf 132504104607913) (lf 1116988374428614702) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443482325) (lf 6862945485923151052828) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347177) (lf 1135039062526099552) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214846491) (lf 3449251) (lf 127555160834096) (lf 2214846491)) (node (lf 105016045559963) (lf 1008922877850550356) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 6420241643651337650206) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 11812134960) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 70927023808609) (lf 792708306576998408) (lf 1335443)) (node (lf 2751782921) (lf 1116999920173121560) (lf 8781713149551467921500) (lf 2751782921)) (node (lf 35738222010417) (lf 1116985076229275688) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 1080987067146305576) (lf 1892455) (lf 1892455))) (node (node (lf 88520417976457) (lf 3162395) (lf 9395896332) (lf 88520417976457)) (node (lf 1062952877965025420) (lf 109964250382376) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1486246157188972610) (lf 8264898033328603856920) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792429613) (lf 8486511179185817124916) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404224882845128286226) (lf 3244363) (lf 8560289133987883630618) (lf 10404224882845128286226)) (node (lf 1466515) (lf 1144021519816441908) (lf 1466515) (lf 1466515)) (node (lf 6510272597) (lf 6862972507520915324956) (lf 6510272597) (lf 6510272597)) (node (lf 2007251) (lf 846775145363636232) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8707854091473201627184) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 131956428505155) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 7822257243650597011486) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980599003) (lf 990895284127760444) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 188423) (lf 141304358969585) (lf 891787498379329544) (lf 188423)) (node (lf 101716705222793) (lf 954848892238331932) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744801) (lf 1135002773273673774) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 7084360466799689891884) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12147990681) (lf 3326241) (lf 1152998479011381260) (lf 12147990681)) (node (lf 130853696299174) (lf 878300894926897196) (lf 130853696299174) (lf 130853696299174)) (node (lf 15906611405) (lf 9297996766251510611992) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 8486511182484352008250) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51129237069837) (lf 3162463) (lf 122056528871456) (lf 51129237069837)) (node (lf 1466519) (lf 109964048228416) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 9150422815860589019164) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 891789696731340812) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756967207516225564) (lf 107214061830190) (lf 8560280145480326545468) (lf 10625756967207516225564)) (node (lf 139101174472891) (lf 1135032459752079460) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 9298194927933650157598) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419804) (lf 16577708126) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1188972293469052932) (lf 9482770506747171700960) (lf 8781713103371979554824) (lf 1188972293469052932)) (node (lf 163834346553388) (lf 878294296917508126) (lf 163834346553388) (lf 163834346553388)) (node (lf 581699) (lf 1035953268285292644) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 8264952088618760306734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838725143) (lf 3326257) (lf 6936768489915630878746) (lf 5838725143)) (node (lf 106114751783085) (lf 1135014320024813612) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 9150611964845915668504) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 131956429357152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832345243) (lf 3195245) (lf 8191345248612301635616) (lf 14832345243)) (node (lf 3825541145) (lf 1144019867797536832) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 1080987066340999196) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 16577151002) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677861009) (lf 125357412974692) (lf 129757136912476) (lf 106113677861009)) (node (lf 139100905906333) (lf 1144050657881211000) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510223393) (lf 8486285992607378423848) (lf 6510223393) (lf 6510223393)) (node (lf 141304224522429) (lf 108863664291910) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1161964988953313284) (lf 140204578824415) (lf 6493947543058389352456) (lf 1161964988953313284)) (node (lf 1368103) (lf 878304192119652376) (lf 8560289158177139441734) (lf 1368103)) (node (lf 12953575583) (lf 1008893187614048286) (lf 12953575583) (lf 12953575583)) (node (lf 7315693667) (lf 900825489865179176) (lf 7315693667) (lf 7315693667))) (node (node (lf 95118293082253) (lf 3244301) (lf 792710505600253964) (lf 95118293082253)) (node (lf 7315365933) (lf 1116999920575774750) (lf 7315365933) (lf 7315365933)) (node (lf 128106595147913) (lf 6198817661073102192664) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742819) (lf 1117024660661141550) (lf 7315742819) (lf 7315742819))) (node (node (lf 12416458905) (lf 3375425) (lf 140747824168986) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 878304193998700596) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054855) (lf 8412471988117571960860) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011731837160) (lf 9150621013826612281444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112411) (lf 3219847) (lf 891809488611885104) (lf 4228112411)) (node (lf 9224227824150620029082) (lf 131955624009812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1080958479172468766) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284664) (lf 135801497845808) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 70926889590849) (lf 8781442887394336833544) (lf 1089541)) (node (lf 3288670217) (lf 878288799225069596) (lf 3288670217) (lf 3288670217)) (node (lf 70922862567457) (lf 810742500590780460) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118798886) (lf 9298185926231953539112) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 792721505079361672) (lf 3375389) (lf 129751768203276) (lf 792721505079361672)) (node (lf 3288719399) (lf 1026913083346157608) (lf 3288719399) (lf 3288719399)) (node (lf 1925325) (lf 6862999526919656341528) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 9150620987438333214772) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10404369013426501148690) (lf 3178833) (lf 7305703374689027883040) (lf 10404369013426501148690)) (node (lf 16443220149) (lf 109964250529850) (lf 16443220149) (lf 16443220149)) (node (lf 6510272537) (lf 1080959578549895196) (lf 6510272537) (lf 6510272537)) (node (lf 2023635) (lf 990890333439754248) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 107212585435160) (lf 8781695110963702595632) (lf 1318945)) (node (lf 68723839311925) (lf 1135030260728823904) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 9150422816960100646942) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816699) (lf 13288128563) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11208302727) (lf 141304358904001) (lf 1044909887320621064) (lf 11208302727)) (node (lf 828759099802173576) (lf 1008913529384468508) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197728417) (lf 1026926277821235264) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500755045) (lf 9297996777246626889772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810733705035399300) (lf 3326245) (lf 8781641047976964751372) (lf 810733705035399300)) (node (lf 1450033) (lf 878307491996762156) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 7896161310237346398232) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 9150611983537613340730) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51131384602653) (lf 3318163) (lf 140748226822176) (lf 51131384602653)) (node (lf 1368215) (lf 1008911878976176192) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 9298023790048298139676) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 135799081926668) (lf 8389566517) (lf 8389566517))) (node (node (lf 123705863954589) (lf 107214867136570) (lf 127556637229126) (lf 123705863954589)) (node (lf 103916399599773) (lf 131956831969382) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838175) (lf 6862963506918730334248) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792886373586534460) (lf 16577790056) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110511187435657) (lf 9482770504547611443392) (lf 693631313797922828) (lf 110511187435657)) (node (lf 4094042157) (lf 878297595452440606) (lf 4094042157) (lf 4094042157)) (node (lf 1859779) (lf 136355549151352) (lf 1859779) (lf 1859779)) (node (lf 136905372803301) (lf 8264979110216524578862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671546515) (lf 3506485) (lf 8117360110635189665818) (lf 10671546515)) (node (lf 97318524493969) (lf 878304193596047406) (lf 97318524493969) (lf 97318524493969)) (node (lf 22549241934) (lf 9298275989428408090648) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017742) (lf 1117018065336205412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805813389) (lf 3162479) (lf 9445723845626832846880) (lf 10805813389)) (node (lf 12416622761) (lf 123158725222496) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 9150611967044938924060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974951) (lf 1062947928685772826) (lf 974951) (lf 974951))) (node (node (lf 7084274890716363292816) (lf 16107724944) (lf 129757271130206) (lf 7084274890716363292816)) (node (lf 9298023808194401632412) (lf 711654512695427100) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212065) (lf 6862999535715749363752) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 1153030368271532102) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 693629114774667272) (lf 1335429)) (node (lf 11745435815) (lf 963853892469833752) (lf 1071977664975962192) (lf 11745435815)) (node (lf 17114325179) (lf 1134993977180651550) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132963) (lf 9150449844055423057960) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 7527046280383705464964) (lf 3162383) (lf 8707655913298387664908) (lf 7527046280383705464964)) (node (lf 130304812916909) (lf 878296496611885096) (lf 130304812916909) (lf 130304812916909)) (node (lf 127556839325832) (lf 7895918115857467949080) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 900822192135553076) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 3547567) (lf 8560181047596826542106) (lf 1269787)) (node (lf 8855301943827363070096) (lf 1008913530995081268) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631495) (lf 6641602571436743295004) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731804336) (lf 9298276031209849946212) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 105014166282395) (lf 3441021) (lf 8781541988576371720240) (lf 105014166282395)) (node (lf 35738222026805) (lf 1026938372113596502) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 1080959578684112926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 1044933531652653104) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9463472261) (lf 14167680482238421467200) (lf 108860778528776) (lf 9463472261)) (node (lf 7046766601) (lf 878297595318222876) (lf 7046766601) (lf 7046766601)) (node (lf 96716463925156082222497824) (lf 1026915282704957484) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608643271) (lf 1135039058768003112) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 96767761850504) (lf 3359007) (lf 8117459182130410602508) (lf 96767761850504)) (node (lf 516143) (lf 131954482937896) (lf 516143) (lf 516143)) (node (lf 1925327) (lf 8486313005409049673752) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 1080969476167958586) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8043618172539944263818) (lf 3293521) (lf 8707655924293503942688) (lf 8043618172539944263818)) (node (lf 93696104730989123072213014) (lf 1026922978950807610) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120868889) (lf 7084360458003596869660) (lf 8120868889) (lf 8120868889)) (node (lf 2056371) (lf 806229005090111500) (lf 2056371) (lf 2056371))) (node (node (lf 35736342749209) (lf 86871082819614) (lf 122058407919676) (lf 35736342749209)) (node (lf 33538661785629) (lf 1144037463741677664) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 9298122870339612098590) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072701) (lf 655411) (lf 2072701) (lf 2072701)))) (node (node (node (lf 891803995751907463) (lf 141304224751809) (lf 8707854069482969071624) (lf 891803995751907463)) (node (lf 8560118009301034123400) (lf 1035935127148740636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197630113) (lf 16107765904) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621353597059760168) (lf 1026930677746794540) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 954862087519223940) (lf 3195179) (lf 8707908114877520871436) (lf 954862087519223940)) (node (lf 35737416605737) (lf 1008900880973979692) (lf 35737416605737) (lf 35737416605737)) (node (lf 663631) (lf 9150548914451132366872) (lf 663631) (lf 663631)) (node (lf 13503584176538450182222) (lf 1026930679088971840) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85837127663781805736280076) (lf 3457381) (lf 8707755003485306273824) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 1035933474257133632) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 9150539909450900865052) (lf 16846119067) (lf 16846119067)) (node (lf 16712114405) (lf 1044933529236733964) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910161) (lf 13423370384) (lf 14764703824) (lf 106113677910161)) (node (lf 106115557138589) (lf 136355549110392) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329633) (lf 8412490009113151242280) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180253) (lf 16577822828) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7379454313395251101828) (lf 3227907) (lf 8781343810401557757964) (lf 7379454313395251101828)) (node (lf 368653) (lf 878304192522305566) (lf 368653) (lf 368653)) (node (lf 12027664488512300269574) (lf 6198808653873847435288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 9150422825756193669166) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3424567) (lf 103364428267546) (lf 14429642887)) (node (lf 132503030849681) (lf 963877534318641198) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107586579) (lf 7084261378811794538524) (lf 6107586579) (lf 6107586579)) (node (lf 9372026984762097385646) (lf 9150593983432754987092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506840682637) (lf 3342703) (lf 103365904662576) (lf 121506840682637)) (node (lf 12953526425) (lf 126457260564582) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1117024659453181980) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 10738393120) (lf 2023655) (lf 2023655))) (node (node (lf 8265006124671490523280) (lf 138548129792067) (lf 130857453863016) (lf 8265006124671490523280)) (node (lf 4362592315) (lf 837755302262030364) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095008) (lf 1080962877890134056) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513899808129212) (lf 129754385449040) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597575) (lf 2105473) (lf 87970057289736) (lf 1597575)) (node (lf 11745419399) (lf 1026904287253135384) (lf 1153043558988234832) (lf 11745419399)) (node (lf 1581121) (lf 1008898685172187176) (lf 1581121) (lf 1581121)) (node (lf 129757943210210) (lf 131954818482216) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 148439304486918) (lf 3293455) (lf 8560136003903971360780) (lf 148439304486918)) (node (lf 129754989985965) (lf 837761894164414504) (lf 129754989985965) (lf 129754989985965)) (node (lf 876623) (lf 9150296712871999160344) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 9150422829054728552500) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437539397651) (lf 3260743) (lf 1044919782925271066) (lf 32437539397651)) (node (lf 417811) (lf 131954483036212) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 8412490002516081475612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 111830139851395718072385586) (lf 1144050660901109880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218076311) (lf 3383707) (lf 1062946276331094064) (lf 122606218076311)) (node (lf 33539064504365) (lf 1117010368419266646) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 8486313008707584557086) (lf 140202833862875) (lf 140202833862875)) (node (lf 8255266875) (lf 12617932860) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 73735) (lf 141304359002361) (lf 127552476479496) (lf 73735)) (node (lf 89464347826477860678582280) (lf 878304192388087836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228420168508112928) (lf 864786795630952494) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143526599) (lf 9372080988917983051816) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269907) (lf 3178785) (lf 990868890010124300) (lf 1269907)) (node (lf 131403519221927) (lf 1135014319756378152) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 8264979098121896673304) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8486457139288823463994) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888236557) (lf 3195229) (lf 8781496943784004911136) (lf 18143888236557)) (node (lf 1515671) (lf 1116999922454822970) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8486313007608072929308) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 9395658764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528777241) (lf 94567664803884) (lf 140750105870396) (lf 53328528777241)) (node (lf 95509714830349899516968988) (lf 131956696973379) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 9150593953745941037086) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492541) (lf 14765416540) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1188963496369373188) (lf 141303956250849) (lf 8781650052977196253192) (lf 1188963496369373188)) (node (lf 7181131821) (lf 1134992877333479452) (lf 7181131821) (lf 7181131821)) (node (lf 9445602264933595480224) (lf 131955757809750) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 1080989266438029356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2080579607) (lf 3178801) (lf 6493974574551758274586) (lf 2080579607)) (node (lf 1369129474381430828) (lf 1035935128222482476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862223) (lf 1080987066072563736) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 1135039060378615872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 103914654638235) (lf 3457383) (lf 1044923081460154400) (lf 103914654638235)) (node (lf 8120639541) (lf 1116998270033264704) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 9150548916650155622428) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549845) (lf 1153019920293822476) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938201) (lf 117660831580246) (lf 15972810832) (lf 123705863938201)) (node (lf 139101174472861) (lf 139654084452478) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 6641611585233067819048) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719069) (lf 16577839214) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155211) (lf 3547567) (lf 720652911562194956) (lf 1155211)) (node (lf 7315234829) (lf 963877533244899358) (lf 7315234829) (lf 7315234829)) (node (lf 118210990497927) (lf 900805697581842456) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789159081) (lf 9371810776238875213870) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1677910025) (lf 3359035) (lf 8781496940485470027802) (lf 1677910025)) (node (lf 106114751766673) (lf 1026927929101942830) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 8412426952121298173980) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 9150612004428334268512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832607389) (lf 3252619) (lf 108863462883376) (lf 14832607389)) (node (lf 16711622809) (lf 138551888011388) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 6862945487022662680606) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034793) (lf 1044923082466983968) (lf 8658034793) (lf 8658034793))) (node (node (lf 6778363945) (lf 702645114081869848) (lf 140753461313646) (lf 6778363945)) (node (lf 4228341807) (lf 131951865495580) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 7084387486198430908456) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 1071977669606621276) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 155655) (lf 141304358887647) (lf 8190984947447971807240) (lf 155655)) (node (lf 1315106070263595048) (lf 878297595049787416) (lf 1071965570347958342) (lf 1315106070263595048)) (node (lf 8523341855) (lf 810734804009386014) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 9150422822457658785832) (lf 15772442787) (lf 15772442787))) (node (node (lf 147337511141389) (lf 3326217) (lf 6936768482219049484300) (lf 147337511141389)) (node (lf 59927477755949) (lf 131951999672350) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 8486204919017992585240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 8486529190285791756334) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268893321) (lf 3178813) (lf 127553684439066) (lf 10268893321)) (node (lf 132503030800529) (lf 1116999921649516590) (lf 132503030800529) (lf 132503030800529)) (node (lf 134155184283858) (lf 7084306414808068325404) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856689) (lf 1144046261780856928) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52229017165851) (lf 3473785) (lf 129754184122416) (lf 52229017165851)) (node (lf 138001394393243) (lf 1026937272601968724) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701915) (lf 6862963501421172195358) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956185273) (lf 16577331248) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 70927023808577) (lf 8117360100739585015816) (lf 1597587)) (node (lf 7046766631) (lf 1134990678310223896) (lf 9445795936206219739228) (lf 7046766631)) (node (lf 35738222010401) (lf 1134999474738790440) (lf 35738222010401) (lf 35738222010401)) (node (lf 57731273482311) (lf 9150593959243499175976) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 97316510998665) (lf 3195163) (lf 120955675049996) (lf 97316510998665)) (node (lf 1433647) (lf 954870334661230632) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 8486258962213521129496) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517284) (lf 1080987067951611956) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10404368998033204142098) (lf 3260747) (lf 8781650062872800903194) (lf 10404368998033204142098)) (node (lf 1482805) (lf 864793392365174842) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 7084333436405832597532) (lf 8120885333) (lf 8120885333)) (node (lf 2007219) (lf 12013600776) (lf 2007219) (lf 2007219))) (node (node (lf 999903581619609754) (lf 3277185) (lf 8781641067768174051376) (lf 999903581619609754)) (node (lf 68723570860061) (lf 131956429316192) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025097375) (lf 8264979101420431556638) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980598971) (lf 1112510066856788028) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 319495) (lf 141304358969569) (lf 8117459179931387346952) (lf 319495)) (node (lf 128105521225897) (lf 954870333855924252) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171361) (lf 1026919680751468596) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 9297969755648862617644) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295474329) (lf 3195173) (lf 8191345237617185357836) (lf 14295474329)) (node (lf 130854635831471) (lf 837764098019508268) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832738445) (lf 963880281621315608) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 1080987068354265146) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51131384569883) (lf 3211615) (lf 127554087092256) (lf 51131384569883)) (node (lf 1564839) (lf 109964250579008) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 9297996768450533867548) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 891811141905858572) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756967207516225560) (lf 98965711314996) (lf 13288210502) (lf 10625756967207516225560)) (node (lf 103916399665325) (lf 1135032463510175844) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 9298275992726942973982) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 15570108467) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110510650499207) (lf 9482770506747171700928) (lf 6493947545257412608012) (lf 110510650499207)) (node (lf 163834346553390) (lf 774706006654812190) (lf 163834346553390) (lf 163834346553390)) (node (lf 680003) (lf 131956697333860) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 8486313017503677579310) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893331) (lf 3375413) (lf 96767358402586) (lf 10268893331)) (node (lf 97318524526737) (lf 1144021519279570988) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845519) (lf 9298185917435860516888) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 1117015866312949856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186381) (lf 3260781) (lf 8560280130087163756576) (lf 103914386186381)) (node (lf 8120639529) (lf 1144021520621748288) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 9150593952646429409308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298276040562678857908) (lf 98416626106394) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863905425) (lf 126453502009446) (lf 130856648556636) (lf 123705863905425)) (node (lf 7084401006900703232156) (lf 1144052853146370172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838113) (lf 9150368779262130241576) (lf 8657838113) (lf 8657838113)) (node (lf 139104664527069) (lf 108859637760070) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1106053) (lf 140204578693311) (lf 6936669400828223897608) (lf 1106053)) (node (lf 3154452519) (lf 878307490654584856) (lf 8781650087062056714310) (lf 3154452519)) (node (lf 17114341567) (lf 1026907586123563038) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 7822284270745919422504) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3260685) (lf 8117360102938608271372) (lf 112711552868493)) (node (lf 7315234829) (lf 1134993976845107230) (lf 7315234829) (lf 7315234829)) (node (lf 15570903238) (lf 6420178589958019465240) (lf 15570903238) (lf 15570903238)) (node (lf 8255283307) (lf 1135039059170656302) (lf 8255283307) (lf 8255283307))) (node (node (lf 12416393353) (lf 3408193) (lf 891797393983979546) (lf 12416393353)) (node (lf 8855234388183685070992) (lf 878307492533633076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839052823) (lf 1080956280014962716) (lf 5839052823) (lf 5839052823)) (node (lf 9445818464107210014896) (lf 1117024664285020260) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6375596059) (lf 3375485) (lf 8117459201921619902512) (lf 6375596059)) (node (lf 1126003273486450842) (lf 1117009268907638868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 7895990176750040891422) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 990890336124108848) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 70926889394241) (lf 103363220307976) (lf 872488965)) (node (lf 7046832169) (lf 878294296783290396) (lf 7046832169) (lf 7046832169)) (node (lf 35737953509409) (lf 837764098355052588) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214755541699262988326) (lf 1080990365681238056) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 87970662154376) (lf 3391773) (lf 130851279847436) (lf 87970662154376)) (node (lf 4228259887) (lf 1026927928699289640) (lf 4228259887) (lf 4228259887)) (node (lf 1679499) (lf 7896017195049270280216) (lf 1679499) (lf 1679499)) (node (lf 1639378441399468076) (lf 1117024661063794740) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 120407194820755) (lf 3211601) (lf 792721500716531744) (lf 120407194820755)) (node (lf 1098981675520925874) (lf 963877535123947578) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120885273) (lf 9150368772665060474908) (lf 8120885273) (lf 8120885273)) (node (lf 2023603) (lf 1044933528968298504) (lf 2023603) (lf 2023603))) (node (node (lf 18144022470681) (lf 85771571781660) (lf 108864268189756) (lf 18144022470681)) (node (lf 35738221912093) (lf 1135030259721961539) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579599) (lf 8265006123018195828766) (lf 140202699579599) (lf 140202699579599)) (node (lf 16846250171) (lf 13289021510) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 141304358772929) (lf 1071931485487497224) (lf 13355786375)) (node (lf 1044936280432255142) (lf 1026906486276390940) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 106115288670369) (lf 131954281414720) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 1080969475228434476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 954848893111255172) (lf 3375401) (lf 9445723834631716569100) (lf 954848893111255172)) (node (lf 26941189365801) (lf 109964250415148) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 8265096191712208519192) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 9150620990736868098106) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 51131384569869) (lf 3342687) (lf 891800692518862880) (lf 51131384569869)) (node (lf 2023591) (lf 1008913531800387648) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 1008916278163537948) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 990890333708189708) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357598865) (lf 105562781081664) (lf 129755660517446) (lf 88521357598865)) (node (lf 139100906021037) (lf 1117019164512288870) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338081) (lf 7084324435803647606824) (lf 6510338081) (lf 6510338081)) (node (lf 141304224768237) (lf 15838576691) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 110512261177481) (lf 9482761497348356702400) (lf 8117261023746805940236) (lf 110512261177481)) (node (lf 3288702989) (lf 810734803673841694) (lf 3288702989) (lf 3288702989)) (node (lf 1630279) (lf 138554572406908) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 8412553062806469427246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429642899) (lf 3522869) (lf 8191147086930162090010) (lf 14429642899)) (node (lf 132503030849705) (lf 864786795295408174) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580942) (lf 6420178592157042720796) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 1135032463845720164) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12684894365) (lf 3211631) (lf 8560289137286418513952) (lf 12684894365)) (node (lf 12416622745) (lf 123158725681248) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 9298185919634883772444) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974935) (lf 1112485875721568288) (lf 974935) (lf 974935))) (node (node (lf 8264866511433774596240) (lf 136349106659448) (lf 130856782774366) (lf 8264866511433774596240)) (node (lf 9298010295745849426076) (lf 756690508969213980) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490593) (lf 7084360464600666636328) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131228) (lf 120958292295760) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 9445881521099733975230) (lf 8117261021547782684680) (lf 1597573)) (node (lf 15503532199) (lf 963877532842246168) (lf 1153042459476590672) (lf 15503532199)) (node (lf 12819226783) (lf 783718703803252776) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 9298023796645367906344) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7527046286980976582794) (lf 3211535) (lf 8781442889593360089100) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 878297596123529256) (lf 130304007577741) (lf 130304007577741)) (node (lf 127556839325832) (lf 8264852997332330070040) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 7822257255745224917044) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044376608787) (lf 3162439) (lf 8781541976481743814682) (lf 17044376608787)) (node (lf 1466419) (lf 1026919680415924276) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 6862963500321660567580) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011597586608) (lf 1117024664419237990) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 122606352326811) (lf 3473789) (lf 990888681219424304) (lf 122606352326811)) (node (lf 35738222026797) (lf 1026938375871692886) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 6862999530218191224862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 1071955129416925232) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122437) (lf 14167680482238421270592) (lf 9127460872) (lf 1122437)) (node (lf 57728186064937) (lf 810733704162213916) (lf 57728186064937) (lf 57728186064937)) (node (lf 96718788228421268288241712) (lf 131952939237420) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777095) (lf 1144046258022760488) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 792721505079361672) (lf 3408159) (lf 8560181039900245147660) (lf 792721505079361672)) (node (lf 909359) (lf 1116985074618228776) (lf 909359) (lf 909359)) (node (lf 1695883) (lf 9297969744653746339864) (lf 1695883) (lf 1695883)) (node (lf 132507057823917) (lf 1008916280176803898) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8043618171440365453450) (lf 3342673) (lf 8781442900588476366880) (lf 8043618171440365453450)) (node (lf 1515699) (lf 1035935129162006586) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 7896017197248293535772) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 806232303625043980) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793625) (lf 107212988088350) (lf 127555966140476) (lf 53328528793625)) (node (lf 68723570810925) (lf 1035953267949748324) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 8412724190796216795166) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889607277) (lf 1466448) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1122313) (lf 141304224686305) (lf 8781641045777941495816) (lf 1122313)) (node (lf 1044936280432255112) (lf 131954482839580) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7121298999747529801888) (lf 136352864796792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598311464) (lf 131954818514988) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 954862087519273092) (lf 3260715) (lf 8781695091172493295628) (lf 954862087519273092)) (node (lf 11215908654132681343016) (lf 1008913530458210348) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 9298122867041077215256) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 1080987068756918336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10478164998020239958028) (lf 3539301) (lf 8781541979780278698016) (lf 10478164998020239958028)) (node (lf 4362543157) (lf 1035935129564659776) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 8265105201110486532124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114389) (lf 1062947927746248716) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954577) (lf 116557897359444) (lf 14898937936) (lf 123705863954577)) (node (lf 139101174472885) (lf 136355549569144) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 1080958479843557416) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180221) (lf 15972810803) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7379454317793297612932) (lf 3318163) (lf 6493974566855176880140) (lf 7379454317793297612932)) (node (lf 892973) (lf 864777999202385950) (lf 892973) (lf 892973)) (node (lf 12027736546106338197510) (lf 6420169582758764707864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 8412580084404233699374) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7895918115861830975622) (lf 3473719) (lf 7305757414586021543962) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 1008901983371526190) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 900806797361922076) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8412724221582542372950) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719763613) (lf 3482023) (lf 8117414165925346115632) (lf 121508719763613)) (node (lf 16711688377) (lf 16107765899) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 1135039057962696732) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 16577200160) (lf 2023639) (lf 2023639))) (node (node (lf 15235080355) (lf 138551552508028) (lf 140753058660456) (lf 15235080355)) (node (lf 4362592303) (lf 864776900026302492) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 9150395800859894513704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 130853897093200) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204363) (lf 70927023841401) (lf 720650712538939400) (lf 1204363)) (node (lf 15503581351) (lf 1035935126880305176) (lf 1071986461069115472) (lf 15503581351)) (node (lf 35738356260913) (lf 1026913083681701928) (lf 35738356260913) (lf 35738356260913)) (node (lf 134155989721314) (lf 1135017068535447592) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 148439304617990) (lf 3326223) (lf 8707709956493916209164) (lf 148439304617990)) (node (lf 129754184654988) (lf 878304193193394216) (lf 129754184654988) (lf 129754184654988)) (node (lf 745539) (lf 9297870665461944008728) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 9297996781644673400884) (lf 16846282987) (lf 16846282987))) (node (node (lf 50031738724379) (lf 3342663) (lf 1062934181703188506) (lf 50031738724379)) (node (lf 1482931) (lf 1116991672963498036) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 1080958479038251036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023669) (lf 1144052859924365436) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592731) (lf 3408255) (lf 1071953475720052784) (lf 122608365592731)) (node (lf 33539064504349) (lf 1026943869671735392) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195679) (lf 9150395795362336374814) (lf 123710025195679) (lf 123710025195679)) (node (lf 8255135803) (lf 12617441340) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1543577607) (lf 141304359002353) (lf 129751499767816) (lf 1543577607)) (node (lf 97318121824393) (lf 878307490923020316) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421857) (lf 1008901983707070510) (lf 106115691421857) (lf 106115691421857)) (node (lf 127008828350631) (lf 7084333445201925619756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1728659) (lf 3211553) (lf 999876089399083020) (lf 1728659)) (node (lf 131404458762415) (lf 1144021519011135528) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 8412553050711841521688) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 8265105217603160948794) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 33537319477275) (lf 3277149) (lf 108862389141536) (lf 33537319477275)) (node (lf 2023609) (lf 1135009370007896122) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 9150395794262824747036) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 12013633548) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293661) (lf 94567664214060) (lf 8117459208518689669180) (lf 53330676293661)) (node (lf 106115557187765) (lf 131956697751652) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 9298167906335885885470) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889361469) (lf 16577691740) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1188972292462395396) (lf 141303956250817) (lf 9445732839631948070920) (lf 1188972292462395396)) (node (lf 163831125229612) (lf 1135014318951071772) (lf 163831125229612) (lf 163831125229612)) (node (lf 9445602264933327044768) (lf 1026943870007279712) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 9150611975841031946284) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5838675991) (lf 3211569) (lf 87971265249306) (lf 5838675991)) (node (lf 1369129474381430824) (lf 131952939196460) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 778319) (lf 9150593950447406153752) (lf 778319) (lf 778319)) (node (lf 140203907735783) (lf 1144046259633373248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506840682651) (lf 3539303) (lf 1062937480238071840) (lf 121506840682651)) (node (lf 4362543145) (lf 1116999922857476160) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 9298122869240100470812) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 846775146571595802) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677893777) (lf 123154967126112) (lf 17180917840) (lf 106113677893777)) (node (lf 103915996946589) (lf 1135043454868357240) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332555735073) (lf 6862972514117985091624) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719037) (lf 17181335680) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1269899) (lf 3383707) (lf 8191075021639542636556) (lf 1269899)) (node (lf 4094042157) (lf 1008893187278503966) (lf 4094042157) (lf 4094042157)) (node (lf 127007083520135) (lf 7822122132363240767512) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835670185) (lf 131954818531374) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2214797321) (lf 3391803) (lf 108861986488346) (lf 2214797321)) (node (lf 132504104607917) (lf 1035935128356700206) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 9150296715071022415900) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363561) (lf 9298185957018279116896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 121508719730829) (lf 3375481) (lf 11811815472) (lf 121508719730829)) (node (lf 1531963) (lf 138551888470140) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 8264898036627138740254) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8121032761) (lf 1112492473865175088) (lf 8121032761) (lf 8121032761))) (node (node (lf 6778429481) (lf 878287699444989976) (lf 990900775847329862) (lf 6778429481)) (node (lf 4228341791) (lf 1134992877669023772) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 900822191330246696) (lf 7181492323) (lf 7181492323)) (node (lf 115457138711704186634747966) (lf 1153049059969204328) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))))
set_option maxRecDepth 524288 in
private def p39327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d1e29789daa6834d0498d52d788164b5a9a2c751035a01f49a2933ea67701fc03e933b20ce052c876534590c606b403e80b313d50e0e18d811907054d0e18d8382a6831d440d6807f00fa068c2d193410166276c4e7840d10c206844f780e90a5e26aa9a0c1ad0ea201f498c933f8166273a99ec07f265f0cf419c81a0a63301fc98c4751835a01f4997918b10461d4496a80b313f11d463a8931aa65f20743a8932f035a01fc03e80b326364b540d1858513f21dac3ca933d07f620044d5899b03760d844ce89af121a06041c98436a67b27e43ca876b00fe06b40d1858500fa03a40d083f30826272c99c880106360e6c4d7899f132623fc1c1933b827a0504847533980fe03a40d083f3034616144fc93210ed61e544009337921a4cd64ce899a8ea34cbc20e81ad00fe01f40c183f9266a20740599303036206041c980c5018e271c4eb83570ea20ca495a8436a66b4cbc0d685faa65f06b403e932f266a17ac059918b2606208c41689eb13f227bc3b992830cf2274a99ad32f26674cc498dc1ad00fa4c6a998c07f03160614877532f835a01fc03e92d5034617ac059918b104627e25aec1a716b94cb63b8837b0f154cae2a0818f024d4ca61a4845ea64f078c22e53258f1a0de2991c1df08b94c8603f80e9018a06844e38413081a272c91589cea63f01dc058531d80fa02c298dc0b313654c66206845f067a068291ac67f24694c5e29b89aaa62b03cc989c4f70a3d4c4603e80b2a61f105c160834d03414c3648d897d11314c2e4a2898b12594c2626d8049010e492404e5307922624544cc4cd1835a01fc01180210022006425b9305034616c420d81a119a2277c0e089aaa60b26cc0dc89dea60726cc0da89aaa60301f403780b0a5ff26144754bad933a23f2513cbad0382289a575c3f507ee2baa97ec21505820ce412752fb882e0b0297cc575036326bc0d889b2a5ef0c1c05952f58cce4baa979c5fd0c254bc603f83cb25314bbe3af80d4a5db273c4f7882713f14bae10b86469143228419452e9921e10d2474c2eb058921e643c88e906514b9e30a873ca5834b0419452af8ee24aba972c18f23d54abe1bd92aea5c71dc433a878aa5c31dc49574bb386360ffc08c876906d203745d952df8ee20dec3a9867b0f154b0e20c86f0a50f1d6c9614b4d86e6103c182845886f32d341bc4bb383220cd494388b8969b2d345d952d3949620ac52e48ef882a4b4a43ec87d11dd0ca618c8328a5bb1dcc3d08812836306c44e752ad8aea078c03f807d25594b6e180829e97b326744bf4b5997b220b45ac52d993e620b44e752d788be0cec16052d580fe16a40d152d380fe0c843d68390a5a301f417f829a97672d944188bb2a59f24444c1c98513054b363ad87f2969b20944138b4ca59719bc38b52c98dca0b12963c07f256f0c8495b52c58f421fc2961c6b50fe14b069598980834f069c5d6882d1699069e415883116c1068e0d18349034d4afe1808716a57b1cc43f752a788364a9a95dc75f0fe54ae643e8912a56f10241c452a780fe03cc953495d92ee25724bcc7710eb20dc43c5487f90fe25e438e48a1a566228295ac90f2567264c47452b18f5a205a478c87f11e20cd2468c911130a23424acc99d12b14abe3a9878aa55b0f740c052ab8e6a0d4a954c3d501a5228e486843490f721ec45152a78b6206aa919c32124654a9619087730f5a1cf2561cac303fa07ec58b4ac395b207fc56152a3863e0cba950d1870f76460294fc07d17c709d413b909497bf2f7c5f1882316b948ce3d69232a53b20bc5ef529b8d221aaa163c7a110290b161628347058d1fe62a581328feb1fe439087f49a0f341c6f7839f1bf94a6619087a7071d4a5e3b8875519a94a561908388a5271dc494952538eba1fda669c3f70c4710ec19a9253121918763b88cd288c31874391862288bb118419c845ca5270dec3ab878e9e373b6c78d88231e394a463b08618a51f05b44b0c07d0072024a228c11303360d4a221c45108860d4a43bc87712c14a361a38458a517131c01c817b01254a261bb8790a50f261447a448788d2121a942c771246b0dec3c8437997c62ea44148b5c84af1c84399850681cf0de419280e724690946128833b04ad33561bd878e99a303a407385b7097e00aa667cccf19a233542928cdea5070df43c84cd386fa1e3a667cccd19a6149c6674ccd8a5614c466652818eaa1e2293fc0330502021493ec2db24f7222c4c688dea4f3262c4695277911e24fe4b8893ea4eb086c10c86f0a4e700c411a805ea4e321dc46c526f82160332465c94d119549b62a6873ca4d7263446a52698562027a933c09f2483490446a52658aa2130a464c03311920212931c22d24c3010c02f525f8d260aac130525d8ea61e3292dc37508bd49664c9897a922f262c48b52578d221aa292ac33511ce494e4ce88f0a4a3234c4c58888a49f012404f523988361e8491c524d813e492e24e8260a4932224923c98b112949160848352914b262c4525243914e49064c68896a47f25a44a6889091930824446897d119148f630786a8a477157c3a587c8a4731dcc2d48841102d48de27386f4a46b1dd410b8352a46710541c8438d882a1eb41c652318ee61ba478bc21f0c9138ce78b864f1c6548be17c922d811a0a92123c24704820d4a915c357072a10da914c5fd0c59) (ReplayFast.packedGroup 6 0x27ba53fca77151e20b45454a618bda15fa525c03d14770214445898d11060172511c78d25d926f603f807d20ce09d44de90eb13f313544f5c085139f224c485893709d924ae49584a4937b01f403f803320cd0e2603f838921cd26ae042874589d60f46449890b126d0e260d8807d071241dc0a19128871312bc25f813b00fa273c2c0857f036e004400f85ed0be2462c1e883891efe45e40c7850525b226cc4f781d30f1a0dc40664389836e01fc03e81431e7242441c0818f0e8a0ecc5478389167d1d1603f8a77164e0e26209838887a301f44e784af027612fc2bf85ed036e075c1e881432122063c53b83b3151d0f4625784bf0afe079c0eb85f1231617b42c081b70022007c7bf9179031e03342828a77151e20b454583710f1906de25f84af00fa06dc1e881eb03be15fc3a289bd1356273e4e78147028a421a4e7d08f028645da4d5c07f00fa26aa4dec745258e06dc1e881d503ca077c0f58a4b13fa28ec4de918b139e212429b8a58939f28ac52584bf00fe12dc2dd8a610b1645e41c090ee937b297440e89db26720ddc4d7c40f08b11d160db83d103d6077c0f28011003e1134223918b0e8a4b4c52c899b0eae033a4cdc7710f191d163a281b7089a462c25783d103d612fc0ef857f03aa07944cd85d900fe01f4008801f211e43b406683d304ea2b1c08c8a66933701fc03e8011003e29fc598811920ce03341e9827515a51d160db83d103be07944de43d1836e27cc3a281e303d207641e8899b136523f647e899d115a054a4cdc9af00fe01f4008801f137a272c08c9067019a0f4c4cd49bd8022007c5ec474593e61d148c581b7097e12bc03f8011003e277c511882106ee27e44f588ef081e4b244e58459138633442bf89af0ac643b412c89cf137a074486ec3d3019933461ec825913792f661df80cc96fb1dc491a4a27911a017c442c97d1109288e4f7882b13bd276e9698a588f231dc41bb86790f21275e3b8879093574394833814f21d91d160db844d258e01f44f989cb07a226ac0e58745074a0a6c4de4745936611341e884bf00fe12dc8728745031e27bc8bc88490b7526ae4ef89f3097e12bc2bf89af0ac60e9c8bb4745889a0f444ef92c7139604644d781db262d0f4696389cb00fe078c0ec89af13660e9c08c90e4836f130425b83d126221d144d58863036e0b1420582c1043e1bb20dbc1b1098212dc37981b693574c440d8807f21ba462c98c845d25ae26ac22f8409139f26cc4e189cb023209644d783d9137926ae1e893110e8a0ddc9a589f28e8b23bc96a89ab13650f4603e80b3036201fc86e83d1031e44cc3a288ef135706c403f90dd00fa41dc4e58381023244a44d783d9133709d44de43d1836201fc4d981a326320f443a28807036f270c15b9136836306dc4cd89f3135606c40d683dd13ae11724d5c9ab133606c40d68a23139e275e4eb81b1035a210c3a289da9447275c0db84bf095e4d0452e49d7933606dc4f989ab133606c40d6885b139f4c644d949ab933606c40db81ad0022007c99889cf135606cc99d89f313be17ac2b8845d07ae03524e7d331133606c40db89cf035a1d144f983dd108611724e7c99b036206dc95689f2935726bc4cdc1ad26211d1625f84b70b764d142da41b1836e06b43a281b116fa289a1f9cbd913350de64c68964836333440d681b1267a1d141bc807d016606b403f84bf034612dc2da80f30342104c1f9858513be273c4fc89cb037e07043b5879b135e26ac40089a525724c821bcc81d138e0de23a2c1ad00fa02cc0db89f30e8a06c403f81ad0346168c99e8cd113ae462c4298a1993de4d1c4d549d7903a4bb44e3c77124b91d1666889f9036206b403f80e90342104c4e5879b0ed606dc4f983f30696068c2c28745231620042f5899b267626744d7890d26411d1640e934d25d90f4603f930e836333440db81b107a21d1497c8b608e8b462c0db81ad097e12dc3a293310b7e271c98889f8938f06b441393110eee4c0c4f7934d13e51d160d68a93151e209c5458771269a28621e8c1b12316334425f84b70b764cc453f8a7710522a4a0d8ccd1097e12dc0d885bb13b506c60d6807d267e288c40e81b7035a01fc03e80b313b64c6c0d889f30bd60fe40c083d110a6031c0628393139627bc4eb89c706c61d1491592b5a56a0ca2511c1ad143301f40599302942b28645118a14944f289c5b04cd1836e06b403e8cd125aa02cc4f9884125f12df64f9934916f933460d6807d0166334297cc1ad00fa02cc97c85faa69b0df492e534980fa01b405651ad856e46b2511c52b14454d1603f840d01e6068299cca4b10422982999c757260b19ec9964cd199a2273a3a8c40f109a117a0dbc751035a01f405989df260a4ccc0db89aaa6674d14063933893b706b403f81a3266506de03e81ad016601fc0db931b081a0684079852d13b54d1603e81ad01661d443da84bf095e26bc9a0c57f26754ce63a8807d035a02cc4ef87b5097e12bc2bc89d70abe17948cb53058ea201f40d680b313be273c4178cd1260a07040df89ab267226ba3a8c1ad00fa1d4499f84bf268a06b49a0845f081e0d2c8c587b5095e01f49a4813b2676160428280b30f1a4d2e4f7881f13f14d269a281ad08ba17ec03e817d016626ba9a0d34523160ddc1ba81ad26824cc403e80b313de26ac40f89f90b42)) (q (ReplayFast.packedGroup 6 0x4d3e07f8062a69724f4497496592ca26344974f6f8bbe052c7b7489399a20212032c893121624dc877406380ca0004031528b80fa4a2a98ac77726294d2610a82c287170c841c54a618a8a2982462c90b11894c4e3bb9312a68f1a7c34e873ca68b10a40e2534191ae22a4094531786d6115a471c94d11c64c5a99fd20f240e1374900520f89a61344907533b84e21aaa99cc02709852a1e2f78a86a66313548e34811902216ea992c2a918554c8640386f2a6371e9c1c5531988da1cf298bc2a905b94c3e70483951bf14c0e1ba8456a5f3171c2b552eda4f2258a96cc10b00e54b564858892a5a7050c04348c192e22302958c8df05b9234e469898b11b924f64c6893ca55b1ddc28f52a9925e4a762f284f292cf259c49f856aa46b15144039234a4bb151491ac5eb0b7546b62ee84f2a32f17a427951798eba1fc28bbc14d0ad544a603f80bd0ff143be2f184f2a1cb02f42a881329edf021c668c893121624dc2794be782ea024a5efc02f01092f562798b6585c22d864b4893496bb24bc2794b598eee1dcc2df4b3f8eee1dcc2da4b3b86861ce43224b27895a129c31b87010de11e163c2873c960b00bc02f4af7a552033a454c97111512b4e38186f29527179483c4a8f8bae2a2e2f29142950f201c2dd4a7f8fa61f7c39e4a7785821bda537c22f24fd288e25684a70dfe18dc37649f393e6021250cc7c30522053c355923f010d250635584538b7a2502222c44508a60d4a50ac325064600aa4f9d23f0d5527be2eb85e522c926f62f191e892d325344714913922625a42e585d7244525a648992170b864872489c5cd0bc6176490848eb803e004c2648098902f092c08780768f9b0844914478d8bbe13ca2dec94d12d116e62de84b30b71197637186dd098510f6077851c87131dcc20a92b0865f1dcc40b410d86420f1c1974105836e06c425f84af00fa004400f813b071226f4082832b07d60334477810d021e0df4668933d015a1e342bf918b13de26ca082c1050cba10f44758a8b0f9a217454347cd836e04140d889bd027612fc257807d0f9923ae32e8105137a04ec0db81b1097e12bc03e89ef0f9b15fc66881f103e6042c058443d8cba04144de81b70ef223ac21e8a77023227bc3e68b2691d7197408289bd036e2a3c08c89ef167e1f364778868887b197440e8389072606c41b1843d122624544cc8911130a23ac3bc8105137a06dc3a083290f9a23bc43489ef14de2a4c1e3879514ce1f1c351929e93df06c403e89ef19a2063c2f5913293df17bc2f889ef028a063c8d049ef80fa063c84847cd8cba207408289bd07120e4c09d81b7036201f41f6829f0d461f343e38559028a158c3cb8cd1166229c40c785ef2121197608289bd036e462c32e8a7f02321e344778b27167e20b459d478d97be28545b0881f16c919761c4813b0022007c3b8878d065a069e3ab80d4820b26f41c4813b036e06c403e8a2319a2069c4f9832d020a0d2c4f78a190cba462a50cc9ef071206dc09d807d036226f45118cd1034e27cc082841307da0a7c20d834b065a2c124f7c389036e04ec03e81b1137a288c66881a713e6041420983ed053e106c20b834706960cb435b8a190e0a1bec127878f036e21a40eb89c313de26e44f18653235928660db83890276041403e81b1137a288c66881a713e6106c1a5832d03062b4a50ac827105a2f9a082c389036e04ec03e81b1137a288c66881a713e60cb40c181052316266c7b7465d8f1a2d645ea4105871206dc09d807d036226f45118cd1034e27cc57b83ed053e01fc0d58105069a0b04079832d098212bc25b8b5d142a1afc87286f10c02187c32e8a1910dd439609d807d036226f45118cd1034e01fc0d5810516ba007c00880cf06a2095c40d4a159096211437d8a1496bb0e240db813b00fa06c44de8a2319a2069c4f98af707da0a7c03f81ab020a0d3416080f306a20cb458287050df601f40d88cd10f1e285450cc1d714312c160db84c1095e1afc433886b03ae1e3c33989d295a7462c4cd8ad326492bde0db813b071201f40d889bd144633440d389f3063e01fc1c8801f002206ac0828257019d27ce03f8011003e0fac0668413020a06aa0d3c07d036226f45118cd1071204ec0db807f0336069c3938721065a0e441f541a780fa06c44de8a2319a206640cd81b713e6073c0eb8b5d034e462c437886925924a9c4038a1580fa28545828145211a425c2eb82b715ed2c168d382b7160a14dc57b4b5d8022007c09d80cd063e1dc41a9878d0ee206dc3c7807d016200840088019048601dc33c866910d6088440382c493e701f40d889bd144633440c1813b036e2d743b8878d0bde07d407c810b13e6277c2b1908f204e465c01e802f09aa3dfe04e8ba980ba225644a898b11012d7603e81b1137a288c6688183036e2d745d4918b1edf2b4c0d34ba980fa06dc2f7886f10d24b244038ba9212d2d7603e81b1137a33440db814516ba462c2f7886f10d24b2440391a717530adc4e14b5d836e3dbc0d3cb5d034e4a745d44f6f836e2b4a668d077028a44c2511c13b036e06c425f84af00fa15fc2c0850519a217b42f585a91ede462c0598a2299a312bc25f813b0b0214142bf8183036e01fc0d185f103ae462c66881ab0696106c5114cd1a31606dc1a8878d15a52f6619e833903552b4e53f81d725b2) (q (ReplayFast.packedGroup 6 0x493a068c0d700260342a25c281045a2f7c9b88b04a8934dbca23c26f0109511613a8084a887154c39e5441898a1afc9b6c7e70faa4cfc9b6873ca87f10444a8543da6e22f7aa1dc18f013950e613a8bdf111250de923941ea86b269c4445433a4d6497aa18c24500e150be3ed873ca85b1314a15c7e10d7d50a64448088a84f189423b542590de21b43d0881aa84710543d6881aa5cf185c97354218c021912925d24b274d507e27093aaa83b257447a541b854e0b6aa0cc2a905b5505e34b86fd0d8550560528094a7c313849f054138d2e1be436152458a7615a2088c1112489504628c80f6a7f314ec9fc540f821601c248ec59512962472a06c75d0fe5502e48b88809447201c51140f1900e16d2076c35301da03c40155409a48e0272a03c8a911360272a02c0a3280749041305401918e08229ffc01b00e54ff601e93f2a7f7029494753f98b8615a2932c4e724c94fde027802aa7eb1eec35553f385060aa49f98897013d4fce93593f18d220aa413053ef86de4a8a9f6c881122e11d298dc2a924ce4c6a9f3d3e704c14fae9c18070a7d3098497686a8a7cf236c49553e5806a4f8e0b68090a7c300f493453df82b24eea9eec0ab04920c4a9edc2b704c14f664448086a7af142423c53d58a7e04a29e9c4550e060c4a9e8c4a30ad54e860ac93a0a79f15444be53cd900e21aa9e5c2b712e61b5a9e1c8a50a7e4f0c09353c991e626829e3c76525454f16452853f02564f0e00588f6a78318a423b53bf807a01729dec37f04c94eee05e8132a71b11049c653b9805e020a9b0c10b26c14ede28689a8a76b1a4447b53b389ca4ec631b86f0a75f00f404e53ad89ca12129d5c03d27530adc04f53a7807a027a9d2c69104c14e8e923935ea74302f4067539fa6de4e7601980848c7318e4110539b810a000404f535f8552028298dc69104c70aa413152358d160ac45d9809f0142163c00488f6a4571eb420a838aa4530ac4927520f831e4cac870c0070139333601280cc97671a2c15886d8950f18dc2434245847e09141a949a9809211d24d3d247133b0aa49274993807a2646154809e931b0c849af445181d211424c5c4cf09d926160d78bb2902f00dc40b497d89ce2a1a408c4e710211f363b687cc92f709ac5f149778a6e33324b8c76d245118be3b6862e8c631db4318462d8eda18b23c0c7690f0120063b588008fff1dac3ff447988ca11e2239c46508e511de232847688eb119423a496d87ea48aa4a8c3212635245687084cf241d242e2739234920b245448248f3930a23ca46dc90b11b5233648588cc913f242c44f4921931a2482006c98d0019231e4c688c691672544459495592ee25524a6c99312f525164c9899091ff264c47f48af932622ba45ac99d116924e64a689a892132534484492992e2269a43ac97d10e9246e4be891a91ef262c47b4871931621c2493c98b12d924964c589448a8724e42a144a5924e1292491c9250949248649184a491f324a425248f79242129219ac8f9066923d647b833491e723d419a487391e60cd2006c873001921d643a800c90e321c4006534d82b6024c2558132a49f136c92753018ee24d323c8c85f0f214bd61839300a5d71dd497552e38eea4bd221ec4fd08790b1e3b982c6a5130dec9714b4d909a2d323fcc07f0ff14a0e3b89282a5031dc49404f178ee24a2266ac77119a904d603f8134826301fc098413780fe04da09cc07f0271122e234848a890711a424148138ee6204a1c8c32107210e3e190838e90371dcc40d48158ee62052099c07f0265025e03e8096813301f404c409180fa02423c7c7710f1d1e2e3b8878a8f131dc43c448198ee62062323c7750c8d2cee3ba8f168c931dd432446438eea190a322c7750c8912262348488890b11a4242460988da18220fcc32303f1025603e8094812701f4049451b8eee146a291c7770a4514763bb851c8a431ddc290472f8e5e2cea96fc85125bd4a5e33a9296929725c44a5539989ca130a99fc549267d4e5e122823f032a064c1a953958a1a129423a8923131a24624b9c94d12e54e4e3fe86d8a723183c357538f82e2042c0fa537f82164dfa9c6c44f27054e2e07c818303dd4e0e0259382911726344459389851e02129c3c441057e0c4a9c2c0330111221e0528886a70701341a9537fa6fe033a5f3c07d0152131c5f353818066020a9bfc01b00e1221e03e84c702ea00d4049407b9216221a03cc079001e01ea9bec75b0fe14d763e1856aa4b3010c9ae471d866a1c7492c88f2a6f70dd4066537986da033299fc5470e79438699f84d709b2486a125c24b06a541b6870814920d9438683e814321c14dde93888aa91f70cd448a88fa914f26344535375a6ea051c0a690e0a6eb456409f9118a6e71e0c437537191064dbe4c6888a9f4f3e947d38352a6db11ac261536ba3661eec8de50e580fe43921c6c32107194da65a78b67104a2d7a9b3c7ab065d4d963e186aaa6c749ec1705361806e01c29afd31b0afd4d7607f805ca6b72a5456682d31581259e24e849b0f86259a9acc08d13a1392e1c08e4aa6af1cf49a3846d0985147e3bb846b0a3d4d5621482dca663136c99848e5921623924b3c9670d55235616d88df131a235413048d99156253446c826492f725ec38e53538072058405e80d4a6a30e0480a48bb92a222ea836c13f20d9) (ReplayFast.packedGroup 6 0x578630790aaa41f229492384df241d577e37d9572a67f185499f55dd809255d284fc4bd09661bfc31986f09dcf18f42454ee385020a2c8bd4ee1850609fc84f4ccb8f2a560c3e48cc9928a267a11ec3f705a6083c11e4cc7998e3b84664852b19953b86297852d1dcd331e7708cc70a6e3b8a669c2d3041e334aaedd2472bb3135405055d78c1e386aaeac037007202c2ae9c18f23ad57462e595cf89a213c2ae6c4d509d9572e25e84ab0df61afaa5ec7472979572643e8998ab8f12f425995c58eea1dcc37655c3806253f601e805ea65701442435243897212fc1a2805514293be616e933112d253f277acd0119e20e846794ef3a4864caa667cccf12ee3bc6778852d0a523bd2778cef30a663be24bbc53512ee14bc77855c18d16134c47b4ad3900e2b4aa8ed51d09dd56fe14486aaab7b060c2db55bba1c2049aadcc1450a7e049aadbc4d12b6b56cc49795acab6714ec2688920ab6313549d755af809211da2c1c2b10dad15f62be84ab0b0556b62eb84eaab5749aca6055a985ba237c46e936f248e0214000809aab334dbc9239599010552ce01a94b2ab4f24ec2b555a58ffa165aad1c449062156860889430889f042c01b84410892113c9e39383017650c2acfc4c912c15676087832b019950c60559430ab37224444e80852b33000404e55978d220992acac04308e908f61af823cab271a8c14f5591a69613baa59c4c92965234640c881306721c844cd46c98cfe3352360c6c1095a1b223d2c551026908660158a1504320d4a11ec23d11a210ea3d1c7a30f4a130aac7c4050ffd5636246804f150d562e26381750af55626436886b0ea63352a7dc0330c1e53eaac3c7a110821fbaac2c79b26851d2e3a585650f91560e3ca87feab031d2c1b083ad065155fe8a187bb229155f641f84190dca0b1aabdc8232af30fec21c55778dbe2062abac4d509da547c04f55738d2e1b12ab8c7a1065d4be629d92f8aadf063c2a094e5013955b60548096aad7151427384c2aad300cc9c4556789a613b2ab2d51f249d48de4039236aac7557c9e0556189661bdaaafd507131554160a595052a29557620d881aaab71774274555991ee258c355555784260982209c4132775555625e857aaaa717ac0785551807205ec04c554f8bca00c4aa6c4d509d624c44429470aa9714fca6455498aa2551e0b093baaa8b550c1e89514aa8700bcaa0c14b010554fe26785e509d624c4018888524b154f6a8584eaaa7705d4a3455398a9604da078c4e701e15026a048880a77b49ac348827d124214e49de8136aa6f49ac9b7869104fa2484043811f04c954d62759533925e4dbca225531894a24fc2b3552f82b2065c9dd552d89aa00bca939444aa571dc4341545d8d921b0c3d1945c90eb21d444655298fc217c42bf84bd0d7d549e9b79527125e13aaa93c0431112223448b888500ba14b423a5525aa2a0614a04892caa470614a90c4d52a3213aaa8fc89f126d547647b892caa3702a49475519925a491c9d7551384ee544aa8bc185013954562ef84eaaa271a4430786a904122336466896aaa2324b4274550f806251cca86c98b2a1701ec49b550984ea2322a83c91b126154161e88082aa0725944c555018d220de435454ff8b7a53f649a84eca9f71aa491f8084a9f3262c1e88084a9ef14fc49054f585b60284a79d24711b953c64b482e0a9df18ec1a954ed89c6121aa75d24729a953a62a881a8a9cf1a5c37954e5913e24aaa71c7632545538605d8352a9bf1a8c14e54dd80624fb2a27c4d9289d536e300873ca80350044414063846a018aa62c69104e25312a6cc8fb1311535e12b838aa9ab012426d809c9247246c49154d38c821bdaa68c1a9067a03a49e354cf85525192a66c5cf0316137c024850d0b2a253ca65c89f28fd521e07f9486a9931a4449054c7900e1bb2a62c8f712c61aa2a61c2b101415306348827104c151d609b9475026549a62709268a97f131c0b48092a97b0d743c054bb856e493aa5cc57f0af61d743d1873c882b1eb420a88148827104c09b54b7856e499c9ed54b5928a1f1aa59c0a729630a5c04a54afa7b6490492754ad8a4a11d2a55c185275d521e01e9486a953086c30281f8a94f060c9dd54a581e61482125c2430495528e2a094a189ba23daa4fc26f24bd5276281945ea93714a40e1549989fa4ab2922c5c92489525e0b29495817a04da9f6d2590086135c28693eca927130c09b87af071552463498260a78313649e0548fa45616faa46c53f030a501c09348cf91e2233c11e465b8de6196c37b548b900e17eaa44d241014151ae234946aa90f062c2e7947f290b070ca41c8c1113552060298352a8ff137c0c5809ca8fb012426d8185027a492604e9249010551ee34586a8a8f313143f385050b0151de34b926580fe4992a3ac41312a151ce11a9260a8e303fc9df4a8789ca2a1aa37c03901314936154924ca8db00d40528092a8d71a5c9cc5469899202a414b8096a89b1d64a2654678afe06544a8546589be063c0505463819a1d9406754618be215faa2fc69b28bb1a6439e53c7819a4f1c067545b8e121f84362545988ee0a9c31286f0a8af49ac9ed54558a1a11d2a29c27527b71a4c9ed5451a67e1cf434d84c2a89f1a4c49053b18d2e139437c93b0a877137ca1d544d86e2266a986c4db0c520adc06bc477261a)))) (q (q (ReplayFast.packedGroup 6 0x2d1601c90e489432fe48568b45030604ec8ed803921ca09a4180829312c24a2c8dc84a7095612b4ae691e5125a05349239149094256c481f4b458276476c01c8b4523720a4c872c091015257348a484d521c92d1609d93a92292053409f8b44a75300e409d80a9251e2f9c25591e52776051c8844bf9aca6476a5a2d10922524792031d1db168a45240318bf909aa13b4872c92d248e43925fcd65523b5062602281890139018e5a2914900c6476c2f28c50968b018c8ed8b45215a02a426a8bf923ca57944438be702ea0bfc81f802d03ea07cc01e80f903063dfa5fcd1db00c62d1485680a90bae31425a2c06323b6016c5a28bf8a717172c8f64bf989aa13b4497892d12624dbc923888517f240fc085807897f3135401e802f2772027402e813b27152d168ed8309015640fc26a803d005e13b4497892d12624dbc92388852772027402e813b030603e40f84063a3b6016c2e0806323e61c048fc84f3125e24b49b7924717f22d148a480ab283e40fa5a2d1db23f2134c5a290e5814e40fc62bc03d275e51fc0c181852ca247b4872910897f31704279892d248e47e42698bf9275640fa5fcc5c109e624b4923892f26de47e42698bf923f200ec9d44bf980ea00d45a2d64b21590ebe94591e480c7476c03190ad0b8208eeb3184f2822f15c406a40638b82476c279892d122e018c81f864b00b600d4053807500f2306c01d804f239e13549e0847723f21944381928318ad018e2e091db00b6135401e84f3125e24b49b79247013a018c09d93b9215a594408b4229a15a09e48dc4063807a476c26a85c109e624b4923809d12622214031805b17f2045eb309149007a476c26a85c109e624b4923809d1262221403180dd013e100c497936f059a3f4c7e780a9061242b40178085160a020c114823b10e623c447988af121a22e408b83af0869045e8ed80dd08062d1408b819104f2096cad98152822f045c0065665817a4f7c2a987f91a93518c28380ce97f306d40d78d4906122fe2b31c92f26de592ab30c2351835597e48f889f2975597644e89730db151ce0189472acb7236c4ba5659809e121ab2bc6010c85016e8ed805b2cab42b4b29c03318731354a9984ec80b7016c8a4830705f630e49f2903e80c300c40304c39844600f426a9653187242b2b29c2fb060e088cb298091005a593ab29c05b02da4522b27c4d5007a13b4618d50b00bd016e18282fb060e088c8ed8c31207e1354b2790ad09da24b402d9247005a4ebc0489651830a594202dc03d125a24c49238885275e016c0c281b5035e44240b08bf6ac9f476c1118c31207e135401e8c3989da542c5824c31a3b60c1417d830709aa1794277892f26de229cb2590ad006a024404a813b098e47940bc91b92c9e30c4619842d23f6215c61c839b2c9a59460b09108ac9f05e413991b8ac9b14fc0c28128ac9700cca2256499102491c9d4526180864984a0593c0ac8f0ac493e8086ac8b1efc1dd564382de07d246cc0a5006a582404884a7095612b413484a191b215641c98fd11faa042c22781ed03ea060c2e084a1221214fc1c0812911562294938893b04be4f6c2b58569054e47e43df850123f6033c9e987030176091420d86f28943042c05e84a091b315641c981472212042c05e93df094304dc067819529ad127e24f800b094258fc1c088d8ac8305cc1498090ac7f0e040a3812aac7b131c0b49608ac7706140e288bf117a229c92380a10136126c0038126ac7303040c98132ac6f05cc0485635829a4d12b19c0bb020e034ab18c6250ff61b6aae7c5c52b9d58be22684490e2958b626984d123dd58ae18d83ff11f518be10885fd0c5d58a626984eea67301fc2aa8387267126a626d89a8aa9b1794aa656278d2e1314ab59367098526864d08800a8b30124923891728b2027ab12c69104f60e0447c92712b2d025e2648299012d588e21482e0a9974edc02494cb123d588629f8141024d4d760a685c90a764d72adec4ef12ca1aa24d4c917248e01244d4809d0a1256f2aabd55712e1587e0218476ac3b08b402f561b85120212b0cc7e30d815206028948087a30f444c55617a41e2222b0ac1cf0b6d13c62f184f0808301044784015804a005406956138516021ab08c74501054e662349398ac1f0dd422d560d81d64ab2b05c885126213ca99cd339026d582601a8092aa7b00f426a953d00b928ee01e802f1475581e93c825eac0b11dcb01d50709d9580617e845cabff133cafec5e509d557ee2e984eaabf319f412855f78a1257d626d89a8abe7135427555f1831e4ebaaf4c28b010957962638175012d53b63f687eb0c3150262b8875d0fdd3a4e2d4841b103139362d0884b0bf13466263817f0131345e95694ed0a390ed63b4836901ba23ca1d1c3af076a0e8c7494d159a2e391468a83951a31391668b8399073e3912724c03d2812017a723c31f1c9a579472383a71a29390e31b82c10de1345e68b8e4307563922af2ce4d07420e7c6904e4d86420c7c7268e430772345a84ac321063e57a2770d0952bca3b8284acee304fa09ec8434ee39dc642529b9c7dd26e557be0bb83ec9ca357bc7288e47072a3932af7d5ef1c920e8472255ef87360eb472155ed89aa027a5d4c4d5007a2ea404f55eb82ee1f942be55e982ee11343f283eaabcf08bc71555e585123b8aaf1c92d09d9) (q (ReplayFast.packedGroup 6 0x4c1e08289e319ab01f496d8bba879b1d341944105977620744f1807d0e121bec05982c5035a2bec0828bc1079a335459a930716a25b2e0f581e5173e14dc50e530787fa1a8c9838bc50d725afa983c3630e820e6c3cb8439260e1f1a66acbc113c601fc47792c7252a0e3c94c886906921ccc0f385ef143a14742978b94879b1c2437d82c515f606b438286a3103a0e4c3f1962f178a2d443a0836307ee10e448789450f8e1e5c3ca8b3511de2f22082c7090df60b1457d89e300fa02cc0d687050d46207426084af10be21144288b5117922f1436383f70ed61e54b6483932d9a3354b658aad166a0b4c1e68104ad9b1cfc3ac87c7162e26641ab92b908715b2e18d837f16a206b44f1878f2d1a335430e835507d62ab450e81c919a6037454156c980fa0a6ab63c67b25095b161b596c38ebe4a8ab60c85506ee271ab51c3ad166a5a8c5e256bf84b22b62b5ec3b1072e2f149788b34ad7709d403e96b984ee420ab5bd2ff06515ad603f967ea1b709dc86d56b38f2e4d0ab58c41910315abe41188018f2a2002b56c41107215aae2988537170e032450e56a980fa4a7c14f8ad8ad4f10443794105820a293ab52c199033650c2b51c07f079e4a62b50c1412c755a7e3e4969d928a2602a44c4e129124f6a5f8c4e117e15a6ea8f9464ad3317b40f856978fca15fab4ac07d060202cab49c79b10012bbe3cd858b100128ce57781df14655a463ac968cad1f011402388f2ac7f14fcb1f80071321492e4449247112249c4925568d86e21e3ab45c3710eb24a8ab44c4db28b15a1e26084af00fa0db414d82a325460bec3b1875f0d7d5a161df92c6ad0700cca9a568192ca1aaab3fc411252959f63f686c4acf7002404f567788921fb4af7566188d211acb0655e593c2277c015447d81ea11f498949af86ee21244d7538b8eae18729a5c21f0591315e1ec845c818324f42b5405ba3b6135406090ad00b6461c9a584ed125e24b49b7924705524e6a4bec9a9125903068ed84d512fa4e2c62b903f00b601f444384c7229257942a581692cc2060c0c587f923da009c06080c309ce242c32e87170b7e56349565661a3b613544be8c57207e221c8a4934b00b6461c9af889d248e25a449682a905ba59dcb3084eeabcb315c81f91db09aa25f4443914926964e2c02d91872212061415494f52cf208bc21995e4acf30284a7982dcacef15142638433085247ec8dc87e50bd605fc2bf43d187a2021ab34c92f1315533e5b082dc92fb476c8f2897d215a175c02d918709de4e8e497936f2ca925f68f2805b274625f48fd871723b6315c81f938b2b1a473c2ee84ef125a491c02d899d230d20de3df883692fb476c9c595ad125a59a48a4816d248e315c81f946d12fa060c02d935f230d25f625592472212016c8c3897d299e47b29d1d1e52cd2452462b903f02b651b425593bb2cd245248ed805b230e060c0cb91ed2b9e4e8c4965669a3b64d2c02d91872a2a24bc496936f248e59d4856966926bd59d60a58086acd34d2c8ed85df2a2a24bc9b7893d114e24dc46296692212060c0c5966faa9247b2b34cc57207e016c8c3853f028215a40438501215a00d40c281412c6a58840e191b9017203e40bc80cea697016c8c382a92cd242b41348c57207e00d49a59149014a4f8a9a5cc57207e00d48ed84d504d259bc68c91e52a2a24b49238179014202640c1818509564d2ab37c05b2cde461ab39c5c10b7559be13691b8acd3016c1379186ac6f00d40529636a717476c62b903f00b6461c8fc87110e26134cb34804f091a0ac49c591e52b5a24bc49a892d12e6491cb3791ed09c6121c31286930dad59c616d835f05b959be02d918724d2002434995b2ac6346e414290aca717016c8c38c57207e0ac424684d32cde452444390ad2ce213bc9c588892ca94e2e02d918718ae40fc158804f09a6491c49380a1030658c49c5567198ae40fc44390ad00b6461c497892d26de491c137939aacdf016c8c38c57207e0ac402784d30bca13bc49a892d12e6491c0508183031647b4b18c4e324ba58c4243566d84fe4d52b35c169013159a68ed91f9239e134c024805b230e0ac404f9667a48e598e496898aacc3174c8f6565d80e619f403856558066511aa24c98b289224ba3f5c7eb0e790106ab391f8807f00fc020457b8afe15ec26187eb0fb2140c98c496182c22582b11c27f2c45594692395e2abe3137caf8564589aa2642af2d1f30dfe47eaad8c2a9278b2644a7982daa68f1cf49a3846d2ad54f06154963aa75712ec37b498d931a04da9a5d3bb2211439621596449863010c618898a98af016c8c38bfba3b62fe6018822d2c9d21e6439874f10f12fde36b965b04c12fc6b2e809e97df013c03a4b45925a491ca5d44a180924f0202dd1db09aa13b402d914917f242b4250903f125a491c62b44a180b6452487291b909422fe485691db168a05840bd910923ca14fc3c685df125e24b449e856b0f7e47ec38191f909a60e0434993c4968b2fe485680a700b6452487291b90942476c5a282ff05d22fdc5f9842d23f60adc38191f880b72fe4856816d00b523663df955b00c74d2c2b5405b97f242b405490e523721284031805b17de4ea45fd81fd17e20ba45f988d9207e08d48f98701056e47e246cc88711b24792872cbf9215a43948ed53a98cde1182872c29302f2) (ReplayFast.packedGroup 6 0x4b5e9b79380a58f179494fd3a309e545ee27184c2a1b724bc843d26b04e24fc2726c4eb299224ba66ac4d12bf5332601e947e979314ec2b54bc588d64c625e0d24729552eee3548bb792c649e49ed4afb80622bea5cfc031045a30c25cacbeb0a5e31725c3c7570f112dc6155927e96a34dbc59ac92f2b99222e26984ed111624ba58bc4650a76135c47b4afb846a544a577c5512a5d2bae02184c095b308d4561c0312c9d2ab626a95192a29278e116826b007a00c44f14a838552135427695ab125d293e05e8138943b137c04e49e380be22864409247110649ac92647c98a765282386c18b29111bd60e8960e879f0f3ca1f46ef8dea12d437746eb89920262373c0bd0261130626b9454895f20641c4840f07d9125e37386eb09850b1e3cb87c8847b1d3c19441bd8e86194c1b38780836f105c165410588022bba056c0f3035501ae4f181b700d606f4556406b820a2b6403584c1095e01f411e80ad0d8609d486d40ad820a2b0c11e80ad17820d9c0db82cd15b201ac4f184c1095e0c2417a8b5115f60fdcb5e8437122224344c19335058e2cd447792f117922f1436387412b061e04365864b0e190b1e0db89e305ea2bec08296be847b04140568bc106ce06dc56c806b13c613042578497282e1b0c363830905ea2d4457d8831104e0fdc1078b9f179248e447782c715062cd419c831b072e08f42fd87ed2d862b0a24bc0ad17820d9c0db810515b201ac4f18bbb06120bd45a88afb105a20c441383f7041e2f145cf8bc9247223bc3d08a83166a502418d8397170e08f47268527172908f60568bc1036e0b344f181ad03ce10d450e83b5122102b65dd806b289a06dc08289e3060e02b20dbc10500d6278c26084af00fa004400c81b70d861b1c11e8bc12d8e1d4c98087890cf24c7a11ec23d162e12bc2608105036e1b0c56c806b13c64c44b658b510752125c5cf883123162dc416a92f51559125e0d6835d0e8e01f40eb81e701622a0c50e8057079303744508102847b041426084af036e1b1c56c806b13c601f4a268bc1047a2d4498883c9173e079c0588a1d0a5e14d45b88b95170e01bc2b88aad0be60b542d0918b104e2f221e4c06b289a5aac5e0423d80d651345e08105098212bc0db86c713c60f5cb65845c836f06dc5e0823d16a2041456c806b13c60f24b428b352d964b5cb6743c9836e2f0411e8b5100d6278c1e48afb2d964b5a1e4c07d020a2b64770823d16a2278c1e483dd2622004400f81e501990f2611e8b512d52041456c82cf155a0dcc58b807d1dc20e4c0db8bc100d6278c03f83c9078610241c8845f0f2607ac52743c9820a2b6412c8b34836f08f45a8810515b201ac4f1807d2d820ddca2681b713361c84770849715f60b3c1e4449780fe4b5c20581df07220fba11ec10515b201ac11e8bc12d520b541e4caad2d8e2eea11ec10515b208f44138bbb179223bc96496cf166908f60828ad900d6278c8c582d52dad041608283c900d6041411e8bc1176e2d445758bc5105a462c3a0849713c6130425786a30d7e332457d82d32d99332616292c90d962f241fd87952b0633243e34aeb820a01f414f86b9177508f6082806b0022007ca2696c9047a4c041f280cc847b2edc5a8806b289a2c5c1ab8497020a278c03f807d178a3354b638aad053e08f43c4928313ae1c843ab8a1d2d2a0cec19c8b87035a0e44160958115d62bec95982d325d108f6556807d0022006432586790df20b1405980b115f606b402b8077047a079c4178b9e99ab041426084af00fa1afc14f4bb7820a01ac03e8cd5176e2f041bb899b0eae0a6c008801f07b203525dbccd5162e125c08289e3176e0f6c1e083d9178a2cd43cb8a4f03d64c42527ca4f178a1d1c1ae8b9f132b20ac2b187c92d6e26525dbc06b176e278a66ac06b13c651341e98bc1176f5b2cb004497820a01ac4f18393092e2d44b009323258e07ac0f28a4f166a2e7c50e839f162e5134b6a4497872604140358bb7162e5134b438bc1092e2ab25dbc3952d45125e03e839305422eec35c8bc5073620b459a918b2d6a0b4c57d4105892e278a035c9e3020a3354035449786022eea1e4c07d053d01ae94f8b35020a01fc03e8ad900d64b1c94c96b516a22f1457d83b105a20f24843827d22f50f264f19307253e2cd403f806b071e1c8494a8339254501ae94f8b35020a278c03596d12d764a7c59a83c9149e0e4c40e88ef17924bc45e2879513c6041403582cd08962d441fd96d3155a0d7c21b890f128a1d2c5c38765121a4cd4b5785852b062bec18686d30e162edcb468bc110d21d043e4855916e217d40eb80ab1506125c2c8847b17295b4e0de89e2ad774a7c59a89e3020a01ac983c0ad037b0c1c5dd40ad95862ab2035cad900fa5aa40358aad05aa2d4422680b280d72b64b54807d2d762d441e1844d149e4c1c056806b143a2eec0de8863173d5aee1688bbb15f60b1437f92fca53f4a7c5a8810513c601f4b5d82fd053d5aee94f8b51020a278c03e8ad92d765b4c22580b2adaf2eecb66d6cd15595b4e56c807d1dc25afc1788afaad7701f422a844d1dc14c763ab86c8a60f5aec56c529fa60e2b6408289e3263a2ab416a96d3253d5b5629b8bc0ada7096457d96d185ea2eea98ed30726395b3697a8b70a63b5b3456c89e3263a0bb4b67c25915f55b364f1806f16e1))) (q (ReplayFast.packedGroup 6 0x5f960a2920eafc703549f780ceafc30ce4165505f817a056409b5059a0be41442e89058afbf0e040c297df21c20492befc49d04c95f761248707052a5a32bedc37f2dfd5f660b7844903e94be63df92f8aa4f133ca9357d7852a5862beac4bd0b015f4e49795fc8adf1efc2b757d1817a056406657cf8c3e505abe6c48d09091cb63968506af97060ca7555a589c215040c795a4af93062ca6a574b8c4a5d2abe3c7d110d5516626d84e728b15f0e15e97c2a777058c9dd57c588960c52be1c2bf06a55f064e3899b0eae1602bbec31f2ef95c3eb879496af7f0e04acb57bd84fa27e29dcc4d5125e24b4498936f248e22149dc93af035e4efabddc4550e164f72bdcc55709855ede3da83e8af6b1ef4b9e57b3926a559abd8c7bb2e795ebe0c187a4af5b492c5ef57ab809e1222798cf311e5e0d4abd4d4810a32122a7bfc03d1efd5e9e3b986eeace759ccab357a589aa5734a8f80a0af47133c274430b854e0c2abd0c92f06f25cf2bcfc49d0d555e763b8877310d95e6e03c804f091d5e6613e8bdeac0f0dfc098532b891a4b62342c70b09ca18dc342932b2c0e091abcbd639048d1a163858684af2b510c09c5793810a224493893a4af232264bc7c91b276d2fbe2468bee950f04449f5468589ca18dc54386852656014c3c383532c0f0afc40486ee8ed70e040a1960728511b563b5876d0da95e362a5816b0afd5e162f69784a9371494a4d4bc98b922f22bc5c3812c0d5e2604292a9a6de4aa2bc3c15f2e015e160b8857caf071d6c310527da4fa586abb9c4d32ee55e061cd82dcaeff4e8c4c5577d86d60d4abbdd5c716b15de614e93e2aeef02fc28348118bda1514408577582da0332bb9c68b0dad114e22986aeaa23175ca885771a55a16fab99c5d72e665dbe269951089835744a8384c0a7eb175c9fa976d92ca13a2bb5c111049601c258bcb172b9d16e63bb87730b715da6155869327cd5d9e3148bccaecb1f0c0a3856aaec7172c6305761842a093abafc9650d5d5d762058458ad6f5adc480575b830644a2bacc7610a0d5d5e34584d911ed5d5634584d912415d4e2868b6aaea31434ba7c51b16d55d362078818ae970a9c37753478fa21f749a347af8f5e0e3aba4c3812d515d1e320848aada704fc1c096d2a69f4d3c94e5745853a55429a7c931110a08b49a7533b8d224ceaba1c26d24bd5d0631b848aae7f0a1c3e1973d8d161aaab9dc26d05b952560b09494ae7306f4b9bc95d130d5cd64a6895b0f995cce29f95c0ae6324b4ae8572f8a0e034ab96c8070bd621b2b95d26b27492e565ca8c6cae530c9418f80d2ae4f177c8d0572596c20b6ab91c1790121041e01b81070176033ab90c00108e9160e3128582ae3f0dfc133571da252419ab8dc163026d4d56143935481ef041c05d80f6ae33061cb8857178d2209dc13057158a7e5892a60d2ed29815c4e2e989eea9df123440b94ef090d104620882c28b071a4c2c15711827e4d12b87c37f2b2d5c361439364a4af09c492b570b8a7e5c2a466c6910412233435655598d165562b85c1410ad159ae263966aae1324ec9ae5673ab8224b24b7c68b125e25bcb1486d90ff659ca4a0d35d0f862502b83c37911bd5c1605e8161019d5c0e0b497018a9604d2b7fc551149d5bf62068456adf7058437356f988660b82b43c4c72d0d5bde0a481c4a92f152ca4b56f58bc25bce21681c4ade305240a79158addf293c0c056ed8a7e05142b556eb88d2124c4ea56e988920fc2b73c4ab097a1b12b72c4f70a0d13c626984f0a0bf17142ee905eadc7112422a91bcadc3134c2679156a2e317142ee9170adbf1dd424556dd891e01d2b6dc2952cf951462629450adb3052c92256ab894e5aaab6bc4d10a8223daa50c53b0d265282b6ac53f0a76446ab69c541030e04a2b68c31f06420fbab67c325064204da911c5d30bd2488aa53c163294d510e2aa94428e8b174c2688744ad9b236c49b56cb8e421cc430f552b8eea54aab64c4c50fda05dc53056c5924e24b29c9c4dd27255afe3ad861eaccb1ff46384b17962e24b2a97c49d2a5d145e0778516aadf0564b324cd386be334aa65c4df2add52360a0948ca63709c498d48a184d62282257d2dd095d4e6e26a939aa9130adca444e4589b6532a1d1c3a31c895af62679514aa531314a9454fb851e53eab26c4d32ab556760a0964ca76f136c9db52d385224b4a4bbc0f912ed504601b959ca4870d0c921405180a2504237ac40d0de958ce01b9632ad5f0fecb57564181525902ad7c4db2b5d5a4e20096928c5f193c3174ee789ca3b9aaf5c5f12bd556162009584a79f065c9e747cd8c9e1f32aa8c4c72aa15aee1eb96c4ad6b214c98040eb81d64c4a21ec77708794a263aa9288ad5712d436256a98d260992b51c5c10afd5a5640b899aacfb1314b3e568d8156112418a56878a964e62386c2b70e195a162a5815f0afd57ee21982dcab57102c16455818a761652a97c53b0b8a1b44ae7930ba616165a6a4c501287d145e07585171a915466a318506a8ab1d8c30c543f806e042c9d052c3a5861bb20f9c195088207ca59ad39f16694fc60198b51288d44a60b29128a7af133cb0f53818a9605ac2c0531f82ba0e140ca8130a633065c2a8815d0265173e2e7850d09ae165296cc03725b14c1e31293d70b6d4bd61be899aa5e324bc974c4d52b59) (q (ReplayFast.packedGroup 6 0x19cb2a8114982b2d84afd406794ea04549928341066e0b34033845f1e6e3d7421982cd01663052033c06714ea4c9408a82cd055202cc621406794ea3dac79b81150df63d6426982ab00ce3d3ca8a8a6b925e061e935949080cf3db453a81150df63d6415593251e6e0b34c1885e50e0a3d5437d872f1eb2019c2f580b3187d019e79a8341068a3d4c0d281870e760d146c98a6b14da301431480b700ce1474bd58f46a64b0d0c08a82cd06820b0295acb6109e53e96a7982d69edb29d408a82cd0536045453a8f6b059a0d0c1a080b305824c927b5c26b02293cde53a8f369ec72c74731c39516713026b28899c94eb04546048a751ec535360bc809894eb09ac2b482cd06860d041a28f731f5e0b041549833249e22744b48a751a9a0a640d08d8494eb3dcc1668341066e0c7c22b8f9d08520b5c73181ff14e93d8e6048569022a3dcc7e88faf0d22133c13582a930660124a024f3394ce2672604cf27022a302419b8343059a093411682cd06862fb61a082c117d939de1d58dec9cd350cc4974da387023d8a6c4c2a92ae933be677808d180935360b38ffa99e74904b8b4c17a1b64a7260ac2a91879302608a82cd0169301e1168f3297db0aa460b4a7586420c7c61e8e3f1cd239dc731808d0d7a0e7c6a641818552577208acf831ee6060408a4a73a84e1bba2b4c07d0ad129c613e84a5805e27aa08ac4d5022a60342524a69925e566449644a594d2045495484a5010e04ec7fd4a6984ea0452252d5691ed9045608a8f3f094a058408a8f62894b3fec7b1411589aa129408a8f4f136b5514191c92d0f1904561a08345022a06841914569806a4fda191c07d030a135439a872706460c8418f83250ad2029c01a89b71812301c015803b013a491c496878d2e461fdc4da8fa48ad3061426a803914d23cb42ef81410a7e551445e893b038615a407c972894d3061426a93af14cf491c496929c936b0e8460a44a59e7e1294495c0a72515129619b8345063e0c940bd982a84b7532444b41819ee63e0c1a0834506420c7cc208f6b022a068453a84d5030a24ac0c084c504b60a543f683ef07d204ec20e844b1eba17a40e288bd248e53a212dcf3b070229c20c0c18509aa04541908f4f0bbe050429f89b504b606041c08f3b052a299c5348d888303361c67982950301096e29f818506425fd45f6959d14e622a444d84a504b602825f6c2690a7e05040c28321063e097412c93c32c7624ec20e97b70ad526d619089b5136630245f68181256a0a547a38c0329aa0974a72492b94ea061426a8341068a0d0c08a81a1064202bc79089b518124ebc1c0889f1e760a54601825d04b2301416586970dfa59f47a7853f125529d609e80332552020a538c32114e230246d18a7500cd36260338d88ada305f4b685545a48e22948704f6bb0823dac7b954e98e721c9c05093af29aa0adc7908f471eb25634be74ffb86820d141908325026253a4b674f6b86423daca4b8f629ed7551479f98451e5a3dac03f92b51fd24a74722892d2f963feac22c78d02964b5aaa2d5451e9e00bcaa6554589aa0c8455695451e6a060c0c596ff1ea561067b998411f05610e1c08d86b08352cc14b8f2730662ab4aa88fbcb0670c841928183030a062c7b198331f853fee19083251ed660cc7fd5511a48e5442c1fc52d09d55ca628097289e6f594c79b583d96a255a2b68c7ed2da160ee262946a98c71f0c6315839899e5c52c1bc27b2c4960d60179534a7ef0c8c192846927ed6096923892d2be54ad6234804f304925b61ab8395256a25b2c19c551027135366a683a11a8160c60b59826b05f133ca75c4eb00d353ac496406780ce01a450a582d8e9a0b1ac15c03902260332c14c2990dd5609e2a596ceb04b00dc50a5823819e0dbc06a545d898a51743f386c0a8a3185ca2857a189a65e8291fd23f28f5608600495c0af8f04f487a53738e16146428a86350c764dcab8dc0bd070e5c6a405c86f10d61e1c4058352a6e7110c2f593730e7a2014be3521d8ec61cf290bd2170b924872c0fc5bd126a56b2c0ec03329f1540ea81973ca5af4b5c497581baace24bc9b79568aa0b00cca82533f8c2e4cfac0cc27304c1605e41d892912655ec601c9722af4309ec2ef87c32f4213a2928c4c524a12596b2689652f6152c626494b0ae9309ccba45261806208d4930492392462baa9e4cc711d263042213c4272791605601995332ba1604e2f295bcb023172cb4155bd84ee1a4430795bc8b3313643fe85cd0a1a1662b12c53f093e5892c07c1432c2560362f28033027a5842c05c033301309d4a2d5807926a3352be9c5e31e01516ebe9808497ef1a4c5fb44b5896a129ca2d5805806627aa72ac60f1ca93bae3078eeab0072b140ff8adab00317e478357d3a6de5f4abffc96528f55c8e1499722affb09dc10457fb84f65efa9bbd37702495afe23684a909761b14b5f86c2aff307ec58e57f784e6426abfac2731e755fce22a85f103e91a6e34d8814af8b0a5438497c4a4a31fb4bc647eba4a252423ecc7d90fd5488e2ef9222a557178490847298e524aaabf8c503017e033abf7c7610a0e1cdc30f41298252128c13257ed885a179c0e257df810a22244529247112249c4bef57eba9d204dab10c3df01a543860c290e12c41086610c821d06a55fa618697e186765f82bf3c2792361) (ReplayFast.packedGroup 6 0x4ee2bc7c6e50585252601989aa8b331664bc78948b17b1e2494087530d7d62ee34b84c702d2152c14b86fd11d651d4362552589aa5492191c09d248e0c8ac5cc18b298562de15b8bf0acc75a24b314005817a001211ec39f047962d63d48812a47f48fc04358b389aa061403484ecaaab12b4aaa57bf86ee5f02bdcc747297a52d6a5a8980a0a75ee48d1822d20a55ee61178235204d529630791e2a24b49acbdf50e3a482097a46dc381220d120624091468c07180c0fc45a38b46529239bc7370e62155a356c69111b61ab2785d1b90702438a717c7210e621882303c02903f21cdc39886072f711c8e39b87230a0d38ae0c58185224914862908e2b0c9a38ba290c6530ca23c2a240c60f229103d621e802b090203d4290546f82f251bac58c347067209329fec4df27f962be0c78e4891b7236c4b558ad856e3a0ac55c8db128562a601898a7846a53f24dac4d513695406a80892eb14b13542eb8033051e26aabb7c28b13d55d5eae0976eae1314ecbab9708b023135cc0857ffaffe58a2c51c9a9097a5a22c50c27727b551be264946eb0b75edc0a29616b05b0db4b6146238eda0d7c1088622a8430c7c1b68352a583197ca104f1f908a617a580c747258252f256fd2cf29792ace56f8ab3059e2c0278dd82d1e363c7c76f411386760d340895831a8fe547c66a52638062498a819c22d045e40cac16c7fb30b551862629460ae270e84c16568780fe5a1a8b8c1ad2e253bc62ef917092ef25dc778544f88ca513a5d9c4e11765562e2f6958aa4bf09ac92f57f586ee5fd2615c1731855104e05e8412afaf131cc1855438992550abbdc7092fad20460cd8810a933139cbbd40f7809603da077c0ef29313de60338f789feb30bc7fa4e4389ca390a2bdc17d0af5524e03f9492a97312f4a5c589f9d065ac47835533aa6656b296bc18f0a82172c48e425da5ae13aa095c083010e14fc001892104ba04aac4ec03d056e57b2ac5c5452b15626ec29819702b61544253948f0f49626605e81610aa2060c09958978306551ac4ac9a709d5035e024880709ce1bcc37682a70c4a035ac2ac4d530a9624e26f924711ee0024a3f5891a7fe4f1aa77c04f29dd5d5e232975695a7139c569588f810e62369b792f0b1170a9c91586f2a49b0004926588995de43d2c43c26f13d5438649790e11259269e4d3892cac3b00c4b0e54518c2a5142c42c63d0d31620e45c81908cb70a9c32d55c3845a570ac40c2b12ae961fe276950b277d61f6ab39437a86e24b2a00c031280253f2104c283041161ee96182c0b0f31bb49619366b0ef10cc8de55bf8d1656fac3ac2b114dd61ce448927128a5530e27094c2949700bc13e8a4aacbf597c2505467a252519ca4b58718f8646f29ffc01327fd61be085816f03d961b6a2680ccb0d74dbcb0d58698efa176441958678a7e170c0c7891cb0cb060c9ef5863922e57d2c30d0e7031e460ac2fc6e50832205295ec75b257a1882c2dcf1b1e3e616ac2ec41705913c7e4138f1eb0b7207c76e4f1f905a3c7a175c2eb06e65d72bb0c04921450bbe1779760b0b31324c295857806e55ba7d2c2a91f4a26429afc89726bd5c6e2aa971ab0ab172c2759507276d51863f09460b0a7056ca365851adce15fac27c5512775613627386f70de2201c38b579385120aa4bc9584badde1e928bdc55100fe11a48bd5849a482099ac23c5e52c75610614c8d18abbf5b2c35f546f853251ba870c8a7248e43829e6c5ef2799536e2a6854f097a139c40386fb2bbe1b0c37687db29b560ce234848f13a960c60ba8092b0570de499d554385321f8caef4cd18bbe3344aa1582589a656b2302c02f0111086e10d86050c8d60760c294d4a7a3021c448888f0b7a24fc9e886acaed309acbb4491d89be143448e95f4b01b0ca40a988b311d95fd642f866d0f155cd6331878913ae1c8c19d86449a8319b49404d358eda17f4b9a4d1585020a2c8ba472d8e3e1cb239dc73b0e4e141a1d1cd150746350469983971a6935061d4839d1a811a6634c8608ae575cac44b53158a8a03c498a890aaf9f609493445a58b4a167426157cb898a1f84aef57bd82da02d2bdbc14501055dd601e8185291a000c7bf4a1d807a2872b94c7571335236e46d8264ae47019c7db555faabe4f5a9dec4090f6500169b784d504fa4e24043800502764ef2afdd36f27120014a9b559980665ef4617554580660a3ca7d849d13d5368e01c928b02da5442617cfd100ce594c79f84c9185e3e0c4f193fb1e4d30beaa2832128d20a5c054817302b630bc6d18f9ca7ef08b49fb5545aa8a09ac7c15545a8d205cc1398f9caa231c9c39d831f064a141c06a53a789aa4e9a937c03724dd53a64969491922e56baa19c4e72641509e0b69468a7ef00f445094fca78703e49cdc31f064a00e4bba53258472593a86dcb452acd3db60b980969ed71a5c262956a9eaf0294264928e98570c8418f829318553d4ea88809e9e6f2224a224f35805e27e26c9c087027649ba620c275303930ae22483e6822b497c15588d305b5019e08a82a900cd29d6497892d26de491c9cd406780ce29d408a8c2b04e209bc7ab4c3b89aa436c2774c2b822a0b340338a7501660d0c1a082c1053e30aa033ca75022a0b3418f8f6b264a019c448896901660aa416d8c43185630ec35b81ff188130fe1548c4280cf))))) (q (q (q (ReplayFast.packedGroup 6 0xc8418f8ff704aa3fd4388868b0c96072c20e861b085e06b45f68c1f236242541f58fef107e2144355896315320d5c6108adf9c16381c56f957898430d5c1fa8439122224344c19335297a2adc71d87c92d252a66190831f153237b46fb8dfb0f920d8cabc93372d25307e190831f183e0e6473b4c1f86420c7c68183951a092fb639a872702de46c439781710fed10be0e58f79085246c4217841d04720954388864b1fee094c40e8321063e2fb41f587e510ae21447f785db1be22c04713461b8396107411c8ff706420c7c3da861b23620fac5f6c13b02f2591c7a541cb84720954388825303962fb433c885f1c192fb632591b1103a0c7c5f6881d068a0c8418f8325089a218c7bc8c1f1b9637c41ec8d030366632c6bd4c1f868a0c8419287391bb2389c1ec8d110366632c6c04bed9bde385439cc35d1601072e12987390396285642f88511c2d072e129825504721c4439c83930c961cd43938321063e04146838e171c2a215c3fb8e110aee14c47074105872620741a0833706420c7c426885910c6115c71e8e091bf238e4714839f297a344c4bf81cb266a04146c1473987260d0419b873910be218c22b8321063e28546f68df11bee0e9c681853703b6328250ac3a1077238047038d0503b614dc651473986420c7c6f783a11bf9095611c8ff704a61c1412a8ff08e5f0c8418f930f0c370c8418f839b075a37b212ac2390e0a1cbc393834306820cdc15582c31b92379435b8de30c9a1e3c6f3425384721cd41a088150e261a8c6178ff71f163fe411c834306820aac92f82c31b9237ac93c86b911ba37a441182d8847308e43518c2f17da1bf479a803127ee3e2a11ccff52e46311419b872704721c0c3c58bed1e721ce439a8343015230ac3f882530c3609543078321063e311c6258c3518d631a417f83a11842313212ac31f1ffe3ea43de8c27189207fc635423997da311411c8f951e5e3fc401e84d51e4256c211cc33706862fb462282551e721ce43938a151f0608e47988f210c36307a11ccf3917da311450a8f83066e0d0c12a82390e721c9c30d8c64942b28547918ad91f15285619b834304aa3c8439387390c36575c03e84930c1e11a46ea808b142a00ec7aa8d891e553d56018964f1f6d31963078c1e984320b48de4bed97da3ce46228f551f1231945f68f551fea1ce462283431e7215a43238727066e3e2c7f880a70e061e2c30d860f184131967fa8fc91316183ca804c2198ca30d463482fb0ca230827c4cf551fea15a401a87390e6a1c9c7c48feb1fca029c38180671fda186c44396410c1e3fa43f78fa30f7e31aa5f6cf39188a15a45f680a500ce3f9402484db1fe20aa492bc22f27892fb65f6822f1f912fb616683370686093c5f64f399e72311492b94fb055230bc348979300020984b22d2412bd953ee7f893c3855229ba92bcf4b150630ba79ccf55188a3e0c38192571fea3d2c26a8f38a4af3fd43488c451fea5664a7d8ff09ebb0aa492b970705b53cc61a18341066e0d143078f309eab1a8c37e8c2f1f1530866128c210c9a307a79ccf551eba178cade4f35985e3caa790c22d06860d0419b8345045e3cc2622c7010df2311437f8f211f6e1c0479a86f915063fd279ac0671e4600c49e1987e9e433fd47908f8b1e96364c7954f219e6a3d7479c8f21007a591492393f5925a43ba79ad3f51e6a3c8a9facf271b2700bcbc94c458dfe1be43808c451b253d1e0b9829c988b3fd4622918b1f161354033888727ea3e3a622d58d1fea0d0c1a082c1188a3d1a9fac69127e9311639a872700ce221c3f780a532123fb41548fe90f7631126c9d58d0df23fd438080371b263e2c7a3d9091fc9364e7a38b511b25642e2f1918a9e8f3fd479c8f4732130aa4679899c9b27019c18f83251b2560fe2d8841b01e60cbc3998522a77f100c06e88f0824749aca64800d0246565a23ac03d09aa220c48c892f277e60fc23a45e18bba17848a059078b564d9ac82cec9023236f2c70d13331c244c2c81c27104fa42226bbc46d0976187c3108705320135d66b28d771ae930a640f8c28b20312a43628620b1ff5f54b3e58fd88160bc422f42f388160bcc22f58fb881e0cbac7cc40f1092117a5f1c27117c563de135919cb1eb00d404858f390c61c5ac3fc4d530fd63c613b805ab1df00d468c58ed806a1baac75c309016540068008235212563a68539103027a450ac73c4a909761b1ac72c49118a90e0e1ff83829487162c2038800858f0e9c1634a419482290c01558e380da638a9d5c4b12755638e0f280b6b1c317242e2912eb1bf0fccb4958dd89921afa4f7c5cb13dd636ec6e98db228604fc88158dda36643d40a09138b1b705340a390deb1b30e9cc6a58d7894e12ac2dd476b84f21daaba3c05309ca5d1a6bbc82b1aed635641591bcb1a712aca4a58d186de5b0abeac4ad2fa9633e83691b0b19b1dc43b98864a6d763349b591b8b19b1efc3de91e4b1971034c65577d8ee6103cbbe58cbafd60682719ce3317ad632613d9098b18f042c24c57ebafd604c2719c653156914862908e331e1d63162b285631709630e29389dc85230a443e193d0b18310241c558bf8a4a277223dc47b255958c6b18828705124262c2ec21530b91e6e3cd93350556563ac48c98b30af541cafa53ff8216615a9bcc07927fe4de4c4853b9805e) (ReplayFast.packedGroup 6 0x1a9e25186a69b1309ac6c44895845a00c444a4e0b899200e40b089611bf202d2704c7a322f137f61ff9343032222ec4814dfb88565cea36dc7fd27261b6c25186250b261424bd5432389aa0c8a6fcc2970dd537c6263951a9bdf15440994deb856e09dca57496b851251ec4b1896b248e4b5493480012c3537a62cb82a70ff61bca6f2c04f091a01da6f1c28322e9376e27d85ab0aad3766b3394d49bab212440a4dcf8f2e0e0a6e5c2752d71372625e9479293903d603e803501e9368e0298641090d36261558bf68acf14ec9fc83b30acd225601e94fd112a49a26c1d567124f24bc935925e84ab0ac44b1896b0b7a095449388e5126a2ecc16e88292c5135ee448927124bd345e2eb95bc9a0f1a4413d936498d30a5caa84c39805e30e2632c6970dfa5b6a626c5d73069312e2eb929e98931a5c2fa85fb188f139c37d9320988b0ddc3c54c3586ee2184b944c2d881e4d9a34dc4c51ed61a6c2d240ed882e03b2615c75725e930861f192ba983f210c1eb8458980f13dc68b4bedb16a4b743624bb784e65aa2580c03515bf09245f74801853205fc3f69850812f05fc04b46cd8a1a128c24e85cb1002252c2c986cd2ba2541c2394801926657423cdcfb70f3620047c14abb88aa4f3255bcc2f1f6d2a860c197ec953b15cc2834a998ae2141a50aca99142a3cfa54cd7231f0602ac6d14a15ab323eda4d0c03d04ea50f4939490f84ea5eb2482c62917ed206e13493da820b041440d86a3185e09d41398f4b11a751bc8d8481b820a09dc7fa41cb83965cf2082cfb7020a019c3cd88018152368a3cdd5991e7d1e662e495808e5f207c5b346d592d225cc16e88231765186e92f9271113a48a218bc2b109c24f1211cc81f10423a12082c3171f1608e47fb810504460ac427093c505b6000401e804911be3cac7f2936f0ad202147a5442f8d72207c5b14317820a08e41a18337185e1a8c389824d1fb220740338317014a368a18bcf3f185e0c5c7c1939d112222242de840192d225cc129973c84ab134c3458963124e1b544b588e5248e0ac45d9926901420b74b3883fb3042163cb4787991341094e269868b0daa491c1588bb324d2028416e96710f2a0fecc10858f2d1e2682082cfb71f06041411c8067185e1a8c389825302e2019c11c8c2f0d461c4c0828f8304a6425412a955129be30ba12ac067064a08e461786a30e263e0c0828321063e0a9430d83a310b2391a129c06706860d0419b834504a60954200813b02de3e9cc478f3a880309541298067064a10046034325863e0c949374401985e019c30d842f0f6a5cf44b592d5080259547a7461b845a3c92217c321063e11341f544018b7a24d4c12425580ce05b401c951084a7019c12982552736042c6034255985e3ff47ac86911431094e39a8727185e1a8c1c987f700ce0c8418f825304aa3d3c200813b247e0a940ff8e5103be30b2200c7350e4e0e4c3fb82a51c8d09569cd810b045a3cb2129cc2f0d165c340e5c5bd2f65041611c8321063e094c0e58f971f16019c617810522ea113412a83eb0f6a0cc65db973c84ab45d40b78066820b08e40e58f8b185e1a8c388864b04a61cd43938393066210bc12a8f8f0fee1f0c08242559f1630bc351806702ea0a820e5c2530472072c0338c2f0d461c44325825508020e4c217816d054904163978a15020a385a217c321063e37346e583950742373c50a81048803019c200816f05563eaa200cc2f0d46019c1a18341080205cc161829f1b91100693f806702da3cea12ac64b185e0cc4348825486630c8418f8c1f1a0e217c082833107420e9c681433186420c7c6f683b91a090956325881d06420c7c12a83311bfa37b4682884d10be21644318e0b1c0e382470087950e8e52f42b1969e866309543258c2f00ce207411c861b120a2004217879b066210045808e15109a38ea400c81d0f6a216441f88510d562a8470c8e1512c65614a5e96d731bd1e6e12a823900ce186c482864b185e1a8c40e8321063e10bc40094bd12fe1e6c6e783eb05391e6e40e8239089a21347d5879b053a376a3cdc79b24be0b6646982d89003207411c8e15156e206c71c844d109a263c3cb8fab1c764cd43cd934310020b64a5188dc885f207442f884510ba3864708890f085e263a482c64b103a24044828983133252f4487881b9c2a216440d490f903a217c42e8a151c22175cb89481b903a38546888e3910c65c4c2b18e268c370c7c6f7844d1035095603381ad04720c8418f841d04aa37b430d83eb10373eac1a18341063e0aac1618ddc8c370fd440e8857107e21446f88dfb1bee0d8c21c890d085f4cd42e5969284ab10743258067035a30bc40e835704aa0fd421c8911121a243c97f8983175a4cd44a294bd085e1ed441f88510d562adc71d89632b0a5b5cb49442f985e207411c834306820cdc1a28321063e0fac7d584d3085e3e9cb8998271576344c7af811f2ab110be1e68abb1a2638e4aac885d0ab638a212ac41d0c96019c0d6823906860d0419b834506420c7c6e68d0504aa38241f5861b1f563e9c269842e8c3710741908067035a192c12a8e0906ae30bc351881d0be2380430d88451c16172cb5793372af1186e2f88321063e0fac39a834110d2206c53084c7054910be1908a9d0ac61574a8e425586ae207441f885115bd072e129881d0472)) (q (ReplayFast.packedGroup 6 0x1e84659876d01c6016464281351d32350c7008cbd1d960c6410883b9079a45d447393bf23624ad416e41358eda04d46998d4718f6341418c874710560844328878112fe4efcbc78d24826b14dc64c8cac80b31db474e8cc31c0e3b246d68d451da60c6410880dd0e9a158c1dc83cd22ea239c476887d277e21ec459899905ba040c0ab87cb11be0164c3540e3906a1e843d487ab0612103c4268feb169a4c8c968960103ca0754915845906aa07ac4d780e3026a5d343718ca1098615fc4898baa826b1eac3d08793035a161440681350e261a8c35b86bb0afe22ec672cd111ada07fc69f48bb99ca22ec6de990519be03746fe4ce5874e0e7c75948bba37a46c468985dd023237046cf8dc70e9e08f4ae487ca81c732cc184840f109a2d347f592d108b20cec41a87ab0f521e843c98733264658040f281d5067a07ac672974d117616149158135035a15fc67485af059233ac67e8d37237a45d40718c971056327a071d1b1023237f487e8d1301c65f3a69bc3a7073e32da689d1bd2362177487c4cfd990214ac6414ceb99d614dc67e4d0d81ba58aa67ec52f1aad33ae67589850a6e14bc6d94ceb8422084c29b8de099d316dc2618469255933963d487ab0dc632842618cb5804e005c0664cb38612103c42692d108b20cec41a87310f561ea465f960103ca07ac4d78cb30dc6328467284c299670c24207884d1fd626bc5a693232c0207ac0f281d508b24b44915833b106a1cc43d587a9197e3fb43d0974d0b0a0b2465a8cb319d246f4be991b0996b367465a8df299d332cc8de8ce919b620ac6754ce98a6e339e6dc8e231d023fbc6b14ce5979e2e8c29b8a1e997f1b7cabb864908d2138c653c4c311771aec38948358612103c4268feb169a4c8cb0081e503aa48ac22c835503d606b44d7841d065e617c40a85850f4a1b7c65088351fda329c30586b7250e298445d8cbf1e023ab46b88dc31e32158c659874d0232603265fccbf19ca0e9c1d08d3c99cb46f48dc87bb105643e46dc81191ac532fe6b98dc51d163fbc6754cb3873e0e846b948bb9c4637cc7188cfd19d120d6184840f109a3fac5a6932325a258040f281d52456617c40a8ca1065e11641aa81eb135e20d445d86b7250e4b2c75d8e95192632f463d8c999a1a3312649c5371d6d32166d68da70a6e324a45dc8bb190a365c0ff8da8990b08443b686cb190a3b3474e8cc31cea1f3418c80dd193132166428e990a6e32b2642c2110eda1b2c18c8c8501ba14dc7618e6d0f9a3266201941c990b08443b686cb197e32ac50687cd080619744af85ab11f6039465d48bb9946380429b8e06906b0c24207884d1fd62d3499192d12c0207940ea922b30be205465086cb065e1e942c2845906aa0cf40f581ad135e1dcc3fd8105083a326441a8ce50d721adc6428bc50cba16ac45d4c85865e48ac40a8ca10d721adc0d68c990b0a1d9c36588bb320e339a45dc21119520ffc18d876d1966321406e83351176064408c8d590a5a3582673d46b26253396184829c990b339c6428cd919ca343641583b9237932ce65983ff06361db406e83351176064408c8d019a6e14b469c4ca984221db43e6895f2c56037407281ff195d328604786bb054120d61ff831b0eda09a465088351a0234446f38ca90426037492a823c9a0319346808c750a6e342a680c39f023246f48ba90fb05c21be446f8969237246c41bc893509e613b4415979e9943340c6508df71a02377241ac26919fa46f48ba82e111c234344948d111c4e20d408c85631f5534366748d0b194a3784680c213130933f61cf83a11a264a1c6864ce984d246f48ba882b05c2237c1bc86af23721ae435b8e2c993332646c08d7f0a6e323264ccce319d232646de8dc119fe1adc943839f1b8e158c67e83cc99331d1c64c8cfb1b6e0e7c35b9287237a46e46df83290f7633f647688b302ae02041504c99993233f49438d011dea635264cc39f237a20ac29b8c99250e327a674cd9f1b32366c678928731b23682671c1ff1922367c29b8d98994f205436f832f0f4a1614c2f8fed194e370c64d85371b71329e6718e231c6214dc6534ce3996a33a47868ce31d0e3fbc6b54ce987fe0c6c7338e891ae233a4107839f023208f406e8f6124a9399e7338cdb190e0e7c8de85e32361399e73385371ac5399e4c2820f0a6e3a0265ace671d5a34f465a8fef841e26127f6ccc11d9e14dc7624feb86d60f4c22c4fe98b4263ea7d5c74d077260327d4c66f091d3e9e99796fc9f471bb410f86f29f2f00ccaf4421b8436191c236802a9f2b135487084ee9f1f1a5c37c86ec8a07140c28293569f1752948f24f8985120aa4bc986910002098492089909ef30aa48c24f5fad36573a229c53f028e0a34229856a9eb31fb47ac4dc99b925f527acd67d1b9263fa7aac27511253d3e26898049e7f172c4a44f3b9e063c144168ed69e7317c4b4b4f31a8c21c147984f35889a4f32798d33f2a513cbe37c95729e5b491c34588f7001249a2795c2a924fd120e3bb877509053c963da95be9e471bf4ab94f21867a0ce40d44e85ac42033a73bc5450bd64c542bc4e5184ee2b6a723c7d70d8938f61d68b1c9c771a4413b86a89c731f5c14c98e69c33124c5bc4e178eba141a70ad2f500ed38463e787db1789383e3148b568e5f5a2c915872f16bd1f5e3eb87e91789) (q (ReplayFast.packedGroup 6 0x14cc52243b5841e0c24207884d1fd601641ec808b0a3e1a6cba688150e661c843d483b513fa1c4c35d96c9098616bc64085070a4a31fa1dac40f109a20543d487212e9a083c1848feb00b20f64045851f088e1a6c1da847b803e004406643b58e261aec26185af0a6e14b44cd8d5c847b0c6c38d8d5b05661dbc9df420f8612103c4268feb00b20e4c1ec83db01c604d404581eb0d36083c6418cfb1ad234e43bc8d2b06b60ffc06e831b0b66239c959871b1ac61b7cb9a8d670ed20acc439420f80b2022c22381eb026a038c18d8309081e213434d83db07b20f041c98feb0ee60414068823d192e36646df877906b616cc3cb8d9111ce4acc1fe8bad26865ca4c82852f1b66083c06c83531b62034427b92ad00a6265423d95d5199a0882107c76910e636c410789951afd08f6184840f109a1a6c7f5805907b20344280808b03d606b407183db07260ffc08c83b519c23aac5d780dd047a22c445c890102a606441c184df0a761e74a98423d86b64bfc194823d0e8e3bfc6a08f08876b038c08c8309081e213434d8feb00b20f64068808b03d60e4c6e7890125fe0ed465883cd06ba169466f43b5a5fe038c3cb83ff0612103c4268feb00b20e4c045844703d606b418d80dd1bfa1614c7d95772e9a1c8437285b31d4a399410983b513363aa22d9c35b079916963ab97f5260a33640ff8ca48a3f0c24207884d0d3632d20d9d2550799022e184840f109a1a6c02c83d91fd663ac03e82990116023c38981b30a3e16ca2cec05b238e64248bf451f8b3a30b20d9c84d06120164c758299081e3fac1ec80e3026a022c04787170e261b9436f86cb00fa117c1bb837306aa0cf434d85a50cde147c3c88c2d0aa2161441a8a0d19ca06cc45d8dc0941b14dc2958cfd0366325241ac835141a29446548e21194a14bc7134a519dfa33642978ef6941b36dc6718d7e836704640d990de9177338c6c048359e02339c66d4791881e0c24426869b0b67197401380cc8a3f1b74c83865d2732147a2d2c309109a1c4c03e840f08be0dcc34d85a5320e197400e8077016916964268309081e117c1bb869b198d06965178a3903fe294209ac13503aa103c184884d08be4cf419e869b00b20f647f581a5065e16b441a8cb50cb9069637186dd101a22ec0d24135881e0c24426869b00b20f647f58815196a04d2071c5a501c607542078309109a117c19e869b00b20f042d98791035122ee99c8835811e1aec14f47918612103c42680e30b4a1a6c02c83c10b52203409a8b330a6e28322d9c32f0b5216c42d98cbd0a5632ea2d9c52f0a6e3afa2d2c40f0612213407181d508be0ddc34d80590782330c2d2832f0b5216c4764852d1d81169602c840f0612213407181d508be0ddc1e08b3d067a04d440681a8826b1ea43d581d5081e0c24426845f267a5d342d98ca681c701641ed83d907820e4c184840f109a3fac07181350b4a3a746d68d451da60c641ad81af01ba0f3447388ed10f6040c02b87791cea1c6c76786df0e260a64058477986124b2238dc76d1175169609a8309081e213402c83c11fd60ddc3a881eb0b4a1c6c39f87210eae1d54c2f88150d961de43c88e990a663a5a3c8c30906ee1d440f5805907820e4c3c88835165e239c4ac8971042639b42998e6a965f0d6c1944835909a192c78b479186b60c643b68e6f0652084c64c47798eae369c2998da48e37213438cc377133516961bb884d081e266c3908757102a1b7c76285331d7904d6426805907820c24207869b01c6330c3c88cb881c70c24207884d0d3601641ed83d907820e4c7f580e330be205436586df0b4a07ac38d8cad18f633146558cc1197a0d7441582131972265465181350ca21c6238dc39306d21c6c4ca8c928b4b103c42683090d36038c40a86df30be0cbc02c83db07b20f041c98feb08be0d541b988350e363fa498885a50a5e2cba38dc7690ef237b46cb8d331d3e398474d8e9901ba1d0410784030ca204d4415871b141753643c047798e8e0c643b4832911ce1de47018d7d1bbe22ee10993be8ef31d1c19488e706321da43bc8dab1ce2083c9df47798e8e0ca447383190ed21de46428211277e14dc73648358dbe1b2c6568a0d18f633145058cab1982328c10786510b4a32f409a882b0e331c64a5e97370c59169636e85a5011e02ca34dc1e524b5038e02c83c10612103c4268feb01c60d741b48cac81c701641e08309081e213407181eb262220d450685fb0bf21a6c4068712906b14bc2fd85f90b422034597869b0e2504d629b81351981038e02c83c107b20f6c45d8309081e21347f580e3106a3adc4cac06f2bf120d61c988350f2614dc6568cc50e8e265245dcb310a6e282a071c7a90f561cc43b4805907b60f041c98309081e21347f580e311763b1474c8da7197a32fc18c8747041a087c1948e6d19334efc47348bb8f521eac39885371982331465f882b043e462c1548caa81c71e4c3bc805907b60f641e083930612103c4268feb190a038c09a88358a6e31ea09ac537194632b466286510e8e20ac2b1969f0f01038e3d487ab0ed201641ed83c107260c24207884d1fd63a647008b33197a3b2c18c8211079a14bc4738ebf277e39b4372974d0e2616bc35d84c280b30c24207884d1fd609a420e960108b226bc5a69323035a07ac0f281d506760d5491588350f26) (ReplayFast.packedGroup 6 0x462c02491df0c96263c85895632a8a47f48fd84b109761bf42368017003a11a4b6e92eb05c5266625d84a9052a391a4cac249281d0b8e37882e32d7d263e254928e91fb23f4254928f216126362868b9a91fb23f4480c4690922275247ed1df3066275400b801d08d2474c267810b00e226b433f89f100660a0429b89aa91db2dbc292853311cf2dacb308a10919b14b42958a2491772e145c788b788d611a429b852b142658345c148b58eb61862458c01d002e092c013810b278d22b6209898c90eb28fc59483a716c520d613b88cc8fef0cf499447c7809e5f323d4d629125a491c3cec2b72bb11e4667995ec8ef337ac866474d80fe152cc1d474b8bda4e3a2b7c5dd0add1cce26b804903160274371d48326891b76068977701991aee914951f2acd1ac64be95f28cbb14748bd92ac8b5f0aa48c445ab868e191c961457d81a63a14b45447b85120c5c158800124f910de3d08753107a1fc21fec373060a1d421fcc81f0f2a1d2a071d2cf01c50f363cd8f72876b079498143658f4e1fda163d1310bae44ba125c33906760cdc19f833d2b4108f6584882d160d088606e83f911e107360e680b2841f0b1c0a0843883b70f84c1641518e861e0209ac03726f103de0ed930281c70fdc21b40dfa5121b02045c7552fe901664e78086807f0c24207884d00b20f6434d8135011607ac1078c2d0b5600fc1b2805907b221341078c2d0b56103c3d588150dbe00fc32e83090d363facc2f808b03d6038c18d83db07260ffc06f8c8b18f231dc6438c8108f6084c07281b281bf037c680835b0b66239c11e86bb1a55037e6b4852d1abd00fe184840f109a1a6c7f5805907b203441078c2d0b0a0f6c045844703d606b409a80e3072600fc06f83ff023203740c888b7115e054404080f681bf213461685ab01be36fc2968db481bf103c4268c2d0f56205436f985f0b0a3fac06f857d0d625ca46cf40df8f2e30b42d5831b06b61b742d983fd11ce08846dc8db30eda084c06f88f0844316cc43e899911da22cc3a6856302ae1f2c0409592807f0c24207884d0d363fac02c83d901a2083c3d588150dbe617c61685850b56022c0f581ad026a038c18d83db072609a41da82210496325c5008c8f193e326c2b183fd0eda16bc08e86e3079a239c476803f1166055c017887517bd1b8e1ae8359193a4ccc64645af91fa5aca28fc8b31205092e426820f185a16142d5808b035a038c184840f0d3601641ed839307fe046407b808102a222b45d688b51b9e06440728cd6844304143b9840f00b2022c223820f0966213461685ab0f56205436f85af0aa214e407182210232092c07b43c9899e01247d2424b8532029480d90130a3e4052110c1050ee6103c02c808b088e083c259884d185a16ac3d588150dbe16bc09a83d907b612ac53081eb06121a6c64b8c9f0ac603dc14c80a5208e409cc84905481ef0c24207884d0d3604d41078c2d0b561eac40a86df020a1dcc02c808b088e617c1ec81eb1fd6575405880cd270603dc01283530442265412583c8876b32bc64880e5076915f66cc8eab023203742be46dd9b2214b46c7447b8612103c426869b00b20f647f58c7906ba11ec1ae8359191219ec63a46bb8a5a34a232ec76d0ede356a2d7d48109151696116803d09aa56c228fc4cf08ca5324b34447b9e2e32221e4cf17198d0d9667d8cf90a5a31ca107c309109a01642078feb07b2147c1b2820f01610d9614c87790e25083e184840f109a3fac02c83d90116147c34d820f2c5e1c5c35d847b0cb9083e04580a5081e01642238365041e0c244268feb07b20f6c07181350a3e07ac34d86dd0b5e1ccc4cd8393035a169402b86e302320f242b188fd1b9d0f266768f1506b61d3c1e447338d6e0a7a1e4c733079233b2399c1190ac66032371c3930b4a371c64e87970ac61d341ad832910fa2664ac987ca8b4b192c1ae87470a6e169464f856310560b1cb4e87808b4b1b8c1c187930b491b8e3a3835d2d6d16be207884d0dba16ba358c537192116be1ec844707b6103c4268feb13360a7c35886bb0df215fcba6881504ae333c2d784c3163e14dc50446dd8e42169640a86f9053d0ed664883b5196d15f63cb8dfc876b1e5c1b4c1191bf90d961078309081e21347f5805907260f641ed80e3026a022c28f81eb06361a6c20e83b50dbe1b9436e86e30ef21ccc392873f0e420cbc2db83650afa27f46458c77190e19741fe876d042602c435d984d0c960da4ac68c89255a0d7441580d9141515f639f835b0afa1b7437286df0636613435186bb0cba29745198a2b14a61e5c38d898f0f9617643e3457d86b61b9436f86cb0c960da429b8d711a5e33fc3b682131a1a257c29989711aaa1d846b643698df21de43ab857d0b4a132c32e43658dba1b9436f86cb19e231e46918a371a7a084c32e876d0d76613432583651a1a14dc4af8d3f12e219b469d436586d20d9469f96c71a051cce184840f109a3fac02c839307b20f6c045851f076a1de40f5873331f61e4c3c88309053d1e4636f884d0d461adc35d86f90cba311451b8a5d14a629644ed806b0c9a5ee2399c309081e21347f5805907b204d4045851f076a1de437186df03d61dcc082880d0b6e1ccc27b873d053e1adc35d8699004219723bcc07d011e1972399c309081e21347f5805907b21a6c06845a593fa)))) (q (q (ReplayFast.packedGroup 6 0x320e00b94b1190342ac13c8c7713820ba44e243bd81c20b941de88ed171d0f365b9864d16f50ef600b8469296652c4249830716e6193c55242f784e64262172c2cd01c20d6447683cd08da12ec254802309620bdc17286c328821afc64083bd177e19343278bd7255e2ad21dec2f7059a0f341de91b699030384476846d08d2190c5e643cd88d211b432182e3066e0d043cd83cd1f3a3ebc7e48fd908b610b470742e585c6038447682e52d7d0bde234846d0c863ecc7e697671fb90b96234846d0c86187c35e875518420b9417b8b0318ee31fe5eb8bcd18f3194455a4c77856e47d2172c4bb09521b141728c20975b12ec25492e10f161d5435f48ed81c21bf4234848f16f10d6607082e3097612c41ac8fcd11da3f7437e95c491db11a47d987730ee20d443ba84b90962009c3148bcf17a6207c41387fd17a22d5c7e28449078a0f74c658b5886b30a5407082e3097612a4236801708d20d6408286fd0fae190c363861f0eaa23b41838305012a1bd44848b8f88d226545c786292ca6471a5c7d65323b91bd637a8bd0932b11a48518995215d23b614a84bb09520d6408287d70d8e11b430f876308d2123c476499995c62b743288a94932b5d849864909a3b2594c85548ed959e2a940fd8b10919f2a8c4168ab88deb2f3c4168b568adf2d1c5bd882d16fd0d66166856e81c30b34171870701c20d642b7cc7313310d6625d84a9052a1b143b8877315c20d645ee8bd7104e2d6a1acc2950952005c1ee809904ea3d0a070c70705c612ec25c84b101c20cfc1a587710ee657147ee8bdd17ae1ff441288271f8a2e9c5ad8b5903b2116a070c0e10e0e0b8c1ac8297213215bc37a888b85fa27b237acbdb18422d6cb458e3c8adf03841ac8297213212ec25482cd18e61c1c236802309624db435e83bd85c62efc1de8b5b0ade2f5c4138bdd0f4248ac95d8f628adf5a2c3a98b1d178a1e9c73143bd85ee5aec1ddcab5073b07fc58e4359859a31cc38384bb095211ac36186c525ce1e9c1ac8ae116720e5c1ce8b5b2d762c721acc469213252cc44540e18e0e0b8c1dd80e104ea2b82070d1b108d246bc26784bb095200cc1668c73097211b401184b1004e09a407087b526da2e3c8d980890bba22444479271127e15acb7684a321ea09941bf81390092060c92440e184d211a425d84a90e0e192c35f860b111600cc23491af1f3e3e6c166846300ae012404288c911222224465924710e2082c92794d501c20d6415982b5119d0eee171856f096212a41668c7308da12ec01186f526da178414580330e0e11a457083bb085a23b21ddc085111e230444889090f6a020435e8b8f077a0eec4ca832706fe060c5d645e18bc247542f49142932b11a4b7b88eda27e31dc8a046f58ade02041668c730e0e12ec254846b0d8a1afc30b86f525cd203e61086731c291bd617184b9002e11ac00e84b108d2265412488ed0cb617e461082fd00e25834b0786f5101e16fa610cbdb17ae20b45ad4995815e27b2476c6732d29196e6108ba68adf1c1c25d84a905c6005c00e856f0d7e196c47680ab13292ede0f08bb091db23b45db8c790ce65a2c5968b7f07422c4263cc28b0066308463c87bf17b531e623491d5239231de26789aa976f05c45db4c2197b620ac5eb4bb78052005c00e802708d2124452048ed851600cc25c84a9004e11a409d814f028604dc881910121fe15fc26788b18b8226aa32dc7070cb604ec23488b11115196e32d89091122584a32dc2e30e0e12ec254922b185a0dfc35f828b07761efc32d817114ad196e1458033097612c4044889124e22edc12f865b23cd15be25884a9059a31cc23684bb00464db438384b9004e15bc3d38c77071d15be1458033171e0224447893f1122242463c8a570f6a0b8c00b802708d2308458e8e6307760e0488091030ade1404069810b03ba12444764c218f6a0b8c1938c212d160ef43d08c7b97ba209c5eb4c798972009c63bc15928e931d658a8829164931ce3cd9722985b2f744118bda975f19cc5bc4bad89725bbc51f82f703492e3e25c802702762e3ca3a91b3028a43d25c7c4b9004e04ec0a7814328ea440a598c27315c10b8e23482e323a52cbe26d8f88963f57d4284948e8d6349acbfd42e385c612e4258914d23be133c2f284eb125a491c72294d5303a47c40c1910d0d6244a42fd4a5d96f629662958b6a94a7284429b8b7a94a311ac23489f10a6e14ac4d6960d13b92916254846d08d61f649c04a378ca227c2519d359165228fc43a839f305a2c3a515c0311efd2836506839707362b92506cacd074a2d8a505ca0b159a0e745874a0b872e0e545624a0994122b241db8b4094130e741d08ae4940303144e449fd8eea0d2c1a7877314ed276e2548017012a0f64049499bae721f324c7d6891259222e2488b7885c7222c8c582e3131e42c405289e32085263e445918b08d2474c47ed4352ca9222e23491d323be0b8c25d84b1015202ac8589043005e2b648fb88fd111647ea47ecfe11fbe1c1c4cc91bd16a23e5a171c2e32086263c85896eb1fc211a48e988fd0f36462c25d84b1133647ec3838999237a3e5c4449247283e5a248fe499ba3be0b8c821898f21625bac017846923a623f48c584bb0962222e445828f273a47f444487012d110b8e00b801d11fa462c171899523ed0b8e23491d311fa) (q (ReplayFast.packedGroup 6 0x2a6a16fc21f01c20b8c55e8ab50df20b7c55c881f10562afc555840f102a206474987930f5a16142d08a65153e2aa407282eb06ea14bc50142eb881e1d4422c81ad03c60e4c1b48a2e85bf087c0708ab50df22af41de86a3097612a4331866d06ee2ac43638aaf0bfa1d243098955132e0b7c22c975d135e325454b8abf0da6462216fc37707260f641e08a2f153e1e5c3e585652e522a9a10fc2df043e0d541db841d05d50ede1718c21191a2ad21aac21f05be0ef407091851f923f3417187d7236e10ac175cab506e62d6a10fc3bd01c246147e48fcd05c60bac10f87d70d7246dc5d6842b1599087e175821f31ce321c17183bd01c2461416f835531ce11b42358c8f06da2d345af8b0f159a207c41583b716ce2d3c8db83e907124a942d0876111b52d36219842b105a32248a391b707e221f60f089f086ab2af45b1837b06da10cc2158be1228e46dc4fb8831176e0fc210fc2eb05be0d5410f83bd01c2461435182e30d6e21f41bd836d0dea2d345f08b63178e2c8c3a3842b0bfa0ec25a6c2df05d61adc43e837b05c62d346448b5f193320ac5a74c89905a20bc5d54b4d85c60bac16f86b710fa0dec1b683bd01c246145a6846d08d610ac3df8b5f161e478c40f83b907422d9c51f8b290ae61d9c9524b4d877a03848c291b705323cac85549578dca1c5243ec2df06aa087c1de80e1230a1a8c1718ab1191e2a8c55e8aaf12f210ac2fe874915360ec6309895710fa0ca2175c2df05c60ddc1b98ab905d62af440f8abf076200fc4dd43b185be0dcc1de80e1230a09ac54a42eb8d722eb454a42df843e0ef407091851f923f3417182df0fae46dc21583b10d722eb454a8acd15ba2e3c1758b4d23ea2b043698ae6975b0ef47e48fcd0fae46dc070826d23090ec617183bd01c246147e48fcd0fae46dc21583b116b5236e5a4852716950ec61de91b701c212e40138459081a102409c88db16710b7e1de80e1230a0b8c25d84a905be2eb4362865b18420ec41a3824f19290ec60708017004e117c7f581e319210b7e1de80e123b20ec420e8469239a133c8c280491ef22644a7982de876332241d88c990dca0ef4070918508d247348ec84cf05c601247bc93c5060e09a494498e6993332241d8821f05de4eaa644c3bd01c20b8c55e8c89191e2a8c3c58c990e423c7c64d4c8999120ef407082e30762326c3728abf10422aac0f589ba99373de454b4c9588160aa454b4c89843e0ef4070918505c6451c2198aa30ea20bcc9d58c77152d087e236846925d6191c10f8a97077a03847bc43bd81c211b4234864b077a322464a8c9b0d721ad46508c9d193e194c5ba92eb154932862368469179e2f0c57192eb03fa2ae264fcc8919361ae408283bd0c9603842368469193a194c64f87730fae3284652c6df0c853286254801715622b7412888ed00de025264fc10505c632844138c9f194a2ac465393ab0e29329e1b982ee994b11b423487750c8e1f5c651c33b25193286236846917a64bac55f4c9f88da11a45ab92eb1545327635a810505c611b42348bb90eea190c32386df0fae0cec1a38bcb08b2209c5a94c9b88d2192c23683bd1912325464d8c9d0c861b7c171848f0c5132762348bcf0ca62ee47d48b749937325464483bd0c9603841718c9b179e1bd45e88ab1103e20ac1b98bd317461d440f589e8993711b4234864308da11a497586df15722af440f8abe992b192c2368469192a191c19d89d699332af44118abe992f0eb45e381ff15793256325897919120ef458d8c950d724abc56e81fb1561325632583bd05c62f4464a8bd310463c5c5ab4c95877a2f44644864b097612a464a8b5701161b1c01f89e8992b0b8c2358469105e2e8c9418b87143e2e2c2948b991927168428d45ab897611b425884690b5532460f480cc9913192c1de846d08d22f34323833b175a322263ccc7917ad0ef61de864b097612a4c5e83bd191332245eb4c8d86f62eb2644c77d05c532163b987a1178932065af864d16a52e3e1758b4d27550ef6070864b171e09441de8c81079a01bc4f2864d13e13206b638b8f877a192c2348b8f0c9e123c5b94b8f8c9611a42478aa4877b192c1de8c87146e0ef43258c8708da005c01384690c3e1d8c3b08b8f141a124c03680d2971f0b8c3be8ab8941b19445bd455f8abe29324cac46900de124a476cd15213209fc84443fd93ee27c441689d0877b192c0708251077a4a2435a862505c623b4c19806f16f62dfc416882b168e2dbc0f583fc91db192c25d84b125fa1bda314cb7b16fe207c5c043bd8c960ec6070871486b311a47d986291fb90c1e11e8af085cb11a48c4862922f9038600b80e106b223b41728c8507620c1ca588b8f19010ec664282e5077a1ad435b846901c211b4476864306b20b8c6438995191e32248db8a0d191a0ec4566882d15c90ec6236846b07622d045b183a9104e2c8c6488be8876311b423583b70762207c5878b2916ce32463b192a4991b32345714c89933232243288c8c991f233c55e4c8d97c20ec45af4a37946e26ea4cac6b708d211b43218017061252c46408999191209e44ca4c8988d246bc31491ba990332048db4c8588d2038423688ed0c863212643c46d19071d5430f43bd85ca11a4070846d11da190c1ac8c83077a3216234848f16e9320e8db8c8305ea0c0463b82731581) (ReplayFast.packedGroup 6 0x36435f8357975e308206cc2d903920b8c10f86f906d219b406c882f178e07fca268b2281b3087c16c81c90df20da433c82e308560b4c20e80e101b227dc5d881d706ad036616c81c9043e1be41b4866d0cc60b8c21082d306be0ef4351846b08d2255c57c8ba31742617c3b682110e9217f43c987ad0c262ccc4a9831b12b223c443f862f01b2144c9568b9292af087c16c81c90df20da433c82e308560b4c20e80e11d260d5ea268357058a27121abc2230972005c00e802703c2079c099807706ae48cc1f5436985c610cc21582d3083a11b423483072462617cb5886f50f261eb42c282110762255c644882d145e16844f88b3d151a2e740f080e506d2296a4abcbe113ee2d045d881e103ae079c52f8a91130a28a21d8c82f10622f8216cc2e303920b4c10f841d01c20b641d8830712ae30825b8cc8917c220c45d84b4d897612a42368c830d7d0ec69418979170e0e5e00b802701a50b6617181c905aa087c00b802715da28d44bc8b872506034a168cae516461adc0ff8bc6843f0ef407082e3043e3f347e491850fae10ac8db421f83920384171821f05a20c7c3af82d907622f143d087a7169a0b548ba8397167a209c5a14b4d95da2b8c35c8bd695db209c3308ae687633e1c2158fa085b30c7c20e822309620f843eb877506960d3c3b98f871f1e0b54161935a85a3087c0e480e105c60b641d882d1154e1f5c7c184331ee52a9e7c384331eed0b4655382230d46005c00e810b00e2029455b87d70ee63e1c7dd8f4305a20b542ec8aec87630ec43eb8f87045a3ca2553c7ed1f7a3efc3eb42d98392088c07082e3097612a4236802309620b645538fa106ae45d49b682d308660b548d991390bb2042c00b801d00e202948d8909915db29d42794aa7843e038417184bb095211b401184b105d610ac7c3936d1533460423585d91c2e005c235802708d2034c06a960d03ba2eac45d874f8a4e2e4a33acaef21cd0ec67c1822d1e4d0d5e8ba822d205d0b667c1842b1f39072633a81c9043f1d4c3b884bb095211b400b846b004612c401389c7289a4c0419b936d2e5d072616c86750392087c1de86a305c612ec254846d08d611a454c8aa72afa48c420c86c30d0655c41e781db06ae20c45d385a11736149c40a8b8c86af2f0c5e78b3d164217f41ab83950e9e0ec2553c2e3043e0b6454c8aa715da2ae433e8b7a95db209c55f867d17012a9e25d84a90d8619845eb4a9985b219d417186b518f619d410f86a308d61dcc3d08ab725cd0b6616c821f15462d6c536c67d168d299635c8b5a902b1d7454c467585b2087c17188150ce928d65f2882317c119d616c821f05c6323c55a867915490726070821f03922a5c55a86f90b5d10be5af8b67085e2d6a330c82d104e2fa435c8bdc83930b6410f82e3039219845788a350cea0c1a51ac2e3146a2c2c3b987d7020a2c0a51ac827160619ec583466183920b6410f80e105c612ec2588661146a29943b8867b0fae1bcc7c182ab1fb12996236846905a22d6c5b381050df24b8c3eb8b570da63f7251ac6a30ee628ce55b87d685a328cc4138bd7020a1ae43eb82d115c528ce5ee81050d721f5c57382d185a23e1a330c21f01c219842d74a2f85c6322441688231d262f92501c2e316c62d7c40f882b16ce3a4c5a741c985b2087c17181c9102b19d4610867d0add19d625d84a90cf619d435f45af856e16ba1e4c4b9004e05a409943b7855246020e4c2e301c2087c16c83b7095211b423481c92456254494c98b130a60f241758b5b15e22d9c37c92e30b5e1b4c5ab43c988d245d48d78997227246c421983c8839360b417180e1043e0b641db84a9002e20545018095013207245179175132e44e42198acc945f282c1758b28940760b407086b914063d8c5194a03a2ea0aa4581437b86f6271a40ad82d0972009c09c88150d72280c8ba90f505522bb45368119146a02344e24a03804e12e409c8a330856439c1c08b38902b20544cb8a0b16520ea4586499784d645d240acac11592282c1549174876f0a6c47683b7102a2b34571982d104e2b9c9158ac9141645d4795909891b7462487382b707022bb21fec2eb22ea10cc89c42eb885610b489542df81620ff216cc21f01c20b8c25d84b9095211ac16f837305d60b6422c834b0682103c20487b325ce1afc33e867b0c510b66013821f05be0bac40a83c109720f6409b826901c211a416c917d21ce236c330918909b21a4c02482b7280a2bb408c8a3491b7102c5014661897612a425886f90de2198435f42d991b6087c16f82eb102a0f0414c826906e6107407084bb097212a4235899708be0d0420787b325ce1afc37c82d8932f12ec25484b1087e265c37c86bf0cc21bc4501c2150581265e40a829904d2107416cc2d91e5642ba16cd25f05560b6246dc21f05be0bac40a829901c23e1c7958f42902b12ec25486c50ce2639a175c2df06e6087c070801705d611641ee83db3052205408286f90fae3e1c7ee8b711e8520563f68017102a54443eb48159f0e1f2e1358ae0876f12ec254867b0cea1b0a1aad32701990bae1a0834b0fae03841b98347081e1174205835505d612a412693fb05350bae1758ae086ab11b423486f90d724b8c1aa8add15ce2b0436985ae86ab0dcc175c4a9002e0934a0a88ec85bf0b7c55a86b90d6a2a5455796bb0406))) (q (ReplayFast.packedGroup 6 0x441c8ec898b125a491c4d492e529a90d5600b801d08d25b74b7542c381160b0c0e883bd23ea0384155871516050b0e07082c48117038416186f9058a0d5404582c30df20da407082e30b5e2c24583881f10562c2c57c840f2e9a168457a87190cc2117a38cc3750a5e281a370d37b08bd19b633686e1176a207c5d846e1904a20ac5f4466d97c22f944108baa8cc30b142d78b09160e271441581eb15f1144e2d78af287ff2b8c40f8ae686ab0b0c1b481c90d721ad4289408b858604141b481c90ee2022c1aa86b90fae5a2c1d2435585860da40458771020a038425d84a9002e009c3638355178a1d5c3ac83ff18ae03521ffc36906ee072416181050ee20d545e2875901161be407083ff2eba19821ffc2c306aa0da404584bb09521b1c33c86f9097212c41ec843f2f7e37541ff81d503d616ec309c91316dd0ffe161867913a90d561618369011612ec25486c70df2038425c835507821ecc01f82c50b5e2712161c369097612a41ff86bf0c2e1c64161435586ee12ec25c89af277a1162161c4bb09520ffc35f861706d20744070846b0c260d3c1aa82c325cd0d56171865b0cda117495181e906a90d3e3518ab6858712ec258834b069e57147ee82c305562c0a336c4bb09521b141e083d907a60b8c32d84b9002e009c3d9840f1922117a309c4bb09521b141b480e1002e009c1ba836b06aa0f64066435585c6196c00b802706a90ffe1ff86128c9302640ef80948c270da4b5d81c9085f5fe457043ff86d25b04070836907b6328c0e482230d7a11b425884690d060ffc32494e708163fac58e81ff177d0ffe0e482230d7a54ac1b483db01c212ec254846d002e008c2588027081e1e847f58459066e0dd49b6940d01a50da606c8b5b039203641b48b5f06ce1da4171866d085e1b841de80e10d461ae435b86f916c62d4c501882b0e8229e45a7872f0792617cb588b570f5a168410885fd16522d2c309831b07fd1cbe2d78af086d31b8406c83690cf22d1a1b4c77106d21a8c51980d90dc20b8c25d84a9043e1afa370c3690cda03640e483bd05c63f347e487d70dc22c3c0ff8b530d6e2d3461046e181b20ef47e483691f9a1f5c5b1866d03920744116903d053242ac11182e30972005c00e802708d225e41e383df16be2ca451f81371056441c5a78119027a29e48a381d72db919b60e880d904d62b321b4c1d101b203841b48acd04da265a1b4c0e106d20a6a1ffc3ff12aa039447a43c988da11a43708b3a86d303645ad80d903920f241b48b0e884346c41c0910087931adc0ff8b5286d3036435c8b630d6e2d4c3a481c9077a0b8c234968b0e5e2d7c2178b2910560c6c3cb8b4f06d2106c2d48a03307e55dc36586f916962d5c69a91cd0a2247aa1b4cb290972009c53c813926b221d451f82d9823243d20e8c0d903920ef407082e3097612a48c281d106d2639c35f82690df246248bf82d916c62d4c0ff8201161e10848ba968b0f7e280c8c0866d21121cbc1e4887f165119b623494f922f910861348f871f0612e40138e3908420f1c1ef9089225619b451f42d981c20ef48c284bb03a212a41b486bf22fe1be48c498e704d23e1c7c181c904460b8c25c802705b238e421083d307b20f04844912b034a19b609b813d21cd0b6607083bd230a12ec0e884a906d21afc37c84b9004e45d4336840b081a102416c466d83a20da4c7380e1077a461425d84a90d7e072437c8feb08b20cec16186618b5e2bf40ff8ae886d3074406c81c906d229945a981fd15990da60e881c906d21ae4289d6bb074b600c0fd81fd16310da60708f831f0e1f5c22e84b1095211b425d802326da0b8c1d28459081e10241b443a586ee0dac54c4369a2ea12ec25c84b1004e1164bae840d0de60b6609c88da83a303847c38f8303a21f5c35a86bd166245d20e8c0e1077a461430b80d905c611b4235821f03a22dfc16c866d0d6e18a456792a5165a0e9413a917528de422216cc2e301b20ef40709185043e2de40e8c0e1077a4614235861705c612ec25c84a908da005c01386730cde1b145eb8bdb103e2f7420792a51fd62ce458e83a122ea0a641ec908914ae04dc873813d0232033489581d11511087e5a383690ce6308206cc3bd01c20b8c20e821f01b2461416c835786d20d5a16cc0d901c20b8c16c821f31ce09a425d84a90d7e0ef48c286f9231245fc21091750392088c25c8027192e144c3f5968b101e2f845d886611d2648ac5a0813910ff0e04873480f85c620b41cd8a3524562cf23f5c2e31646208c1cd8b2524562c32289c82f07625a2c591442188d245f426c8f871f0638e484489490bba17448c096c923050b6607080d91f0e11a48be8f83077a461410f82e3097612a4175912b22ea0b64c7386bf1c7209a437c9089231245fc01984d90bd226aa16cc2e301c203641de9185043e107416c83698cde19b42b742d9877a038406c9185043e10741ab82e281b3087c20e81c904460384171846d002e11ac00e82d3085610cc16a82d901b244e4553842106d2185c952822d203a203c00b801d0cde1adc03b83e9018a0fb21b4cf73097612a435f8e390df241e41b4914a884310cc7b9842b227230b457686f9146a452c3368e3920f20da63f5965481b30b640e482d5043e0b8c06c8c2d15da28d433c8b7f10462e0206cc2d9043e107417184bb0952) (q (ReplayFast.packedGroup 6 0x297c2c0882d14b630acc36403f827200fc0f180d90952005c0f580930116072415189c0807f076406c803f01160b8c3fa936b17b5076609c8171007e27b406c8139007e022c17184b9002e009c0ea81e527be0334a31831f256e2e9c52b8b39151204648848f6521ea2f143de8bdb0f4251345ee882517ad036609c803f03d204e40ec8449007e022c06c41e987a60f641ed82e3002e009c06680d503d230ac32d4139807e022c09c822911162b842548017060735340d34229827200fc04584a9002e08a457083691606072404a8303156a10bc1b5845b0812096459c4369807e04e417889ec845304e401f888a83f74df434141d1a81203520d3c27706d104e601f8017004e117409c8c5707a61b8425d84b10816103c37983bc8273117401f808b0952005c6a680d992f62b8201fc4a9002e04e411481d1034e0c2422e803f013234641ee83d501b20dcc2fd82e30bc22b5c55581fb1629036618487f705c612e423584b108d21d4422f866d081a5dc42fb403f827207440d383090fee117411480d901160b8c25c846b096211a41ed803f0cda1c4c1ba845f081a5dc42fc437587b600fc18484bb09620cec19c82c10dee19943144305804e12e409b8a5b167a2a345128119035e437a179c6e50e25074609c808b04520bcc22e82e303a2315c1e983db01660dd20e8c1d101662702179c05b05fe0c2418242298116016c11482f305fe0c12179c1390452069c1bb82f301b2198c045805b31f24eacc8185af053e2b02114c13906ee0bcc06c86630cf20c24c7c93ab0a25069e254801713b6025417f845c82730364045813906ee198c0d382ff04520f5c4ed89af2eba4eac38943d781b204e433c81a705fe198c1bb808b097612e425484b103be07540f5803f0b761c4c37b975d07b615fc3094229834e022c17f829e834f036409c8679011607640d381c9159d069e0ec844903a22b3a09cc08b00b6041417181a703b208a409c844903a20f5c0f589c087af10fc223844901160b8c236801708d6009c5718ad7104a20ac5738ae50ee61e8460f87d90fde0f063ae80d48453069c0ec808b03922b8c4e081e503d6281429b8ad683b312a400b8648834f0bfc045829d035a022c02d82e307a60f641e083db034e07ac0ec89f1136227dc4e689c9136e1eec1ae81191f55069e1ed82ff0cda00fc4ed829e81b3022c11481a701b2112438b413988920f641ee81e332062b8c572882b15ad036604581a701b208a409c83d900b60c1613b89c08273022c0d3805b1e2e036411489db07ae0bfc1828461027209dc5718a950ca62b6a1ebc08b034e016c78b80d90452276c17183d7320627021ebc3d307b60dd600b802713e227dc40f89fb019a0dd43a84139827247ca1e1c5a907110da613a90ac8453069c11484a901b2005c17f8095011607244e0435588da11a465242298116069c02d80d90e1e0d54372975d06ee0da411491b7230a0a1c15089c08453022c06c81a70e1e0d54372975d06ee0da4114846d08d2328c32382a1039226621b4c45d05c612a400b80932fae4c9c3fa866c86ab11b42348ca30c8e069c045870f0452036425d84b10dee26bc1aa8a3713d10d5604581a70452005c06c801d097612c4387846d08d2328c32386f7081e11641ba8071230a40f411689ba845311b423492eb171e0c1438741a793da0366045846901b2069cb00822906aa029470c435581b2069c17e808b054108a617e8716834f022c0d383090e2d069e06c808b034e11a457081c9014e38620e4c22904fa63220d3c0d9011612a400b932315c2026477040d9811603640e481a707b20f741e183d506aa0da41b9845f31fa1c5c1eb4369811611841b4871705850da602d9187045e2ad21aac30305e211841d28a95153e096454b42c395c22efc3528bda834f03640458017004e0b0c184830308c20b444bc81a718890b467198bbe85870b0c0e480d905a20d541b4845f31fa0f5e2d583bd8b5e2c0a1b4c46d08d20cec1b9864718fd0d56045871685a325e41bb92e107de102422f42c381160bf401383db07a6005c95f8bdb019a0b8c941869b17ae103c40f8bdc839311240ef81e503d6022c0e441d1b206016a0e4c01705c6009c06683d712f21c5c32d40d9811612ec25c84a9002e008c258802723e63f347e480d90892077c0ea81e503d646140999107039202648558289146205142bd91e28393005c01390dc81b311a48e6808b23e6451c06c81c905fa64248c241c98952005c04c8139a156038413e8a3081c3451c7e48fcd027a052c88391e32e3629142828bc481b31074171813b07b20f0c2f3808b23e647643488469239a12e42318017004e133c277892f126e248446281c5030604e488395370a7e42ac68c91e281170b8c25d84a901c20ef40e481d106d2022c7e68fc90586036420583550d3647642d087d70cc2117c1bb836b196a0f6436286e504d60ffc16846619f923f343eb84b90952005c01381df03aa07acc14857f026642ac8f191070bba051452645a181c20da406c840b06aa1a6c00b80272eba4c8c1b580cc86ab022c0e4822306a9036604583bd01c203647bc89c481b30da407085a108ba0ef4045914701b20b8c8ec85e9228e005c0598f793052059c09d963b220d16861de8469011647341b481c9044612e4258802706aa077c0ea81eb0266) (ReplayFast.packedGroup 6 0x11a406a80cd0eba03ac1b4857106ee20c41ab8ba706f71dcc3d0810517890dde5a5852b169d0da606c82d98276005c01380d50eba11ac28341e587320b620eec0d9027600fc1718017004e2d7c0ee81e5045315c406a82e301b200fc5af81dd0ae2022c09d8017004e08a406742eb8ebe1e9c1e587f084530dbc3af813b2546080e2548017040507962358e1701161fd406c813b0952005c0f2820387c2026410141e58276005c01380d483bb04ec00b802706ae2eac3b987a106ee04145e2875d25dd07262369454834b12442b74139905a27da06cc13901b207240d2817d2d1506960e481a50272036401f808b05c6077441682291842079402d827715c908a6171857507c60baa0eec1c9034a04e406c808b05c608a40ee857505d71d7c9628356845305fc1ef8203834e2b8a0eec2e3011600fc610805b01b227c4175827715c507260d2813901b200fc04582e3039207741148c2100b6080c5f08b210d4a2b8c0be81ff06f6323a101c1dd0392182c11480d902720b8c0d28b710ae61d9c01f8c21011611b4235882d104e2c8c5f492a504060da41f4439d85f60a7a101c1ff04062af41bd8ae4845307740d2813901b20b8c2ba822906fb2e9c1bbc83117ad08a617181a503ba036409c857506ae1dcc2bb81c9011611b423581050fb20ddc4188b2103fe080c1148ae306f70bec152817507f90dde5c28bab0a6a149c50d966117250d5e1ab8bb5104e2eaa1abc83110522f92114caab10622ae20eec1a50272036404582e303ba15d43a9822906ae10dc1bb9305155620a455f437786f62ad21abc771027211b423587d9066e271a114c1dd0ea6036409c85750392182c0d2808b05c608a439a87f107ca0e92114c77108da11ac3ec843703fe31d20eec1dd16fe07f45ed41dd839207741ce808b00b6072435280d903fa2b3c17589d483bb0ddcb6381fd154907260d2813901b2022c17181c903b9087e6108c8f043e2f1c4168bc2843f19c423041c988da15d40e49783174220c45e141c988da11ac3b88229174220a45df81c9179507760d282e303ba2f1c4168bbf17862dcc0fec4690cf2123a0eec2e30116118401f8356834b00fc04582e308da069431084610eb6087a0d2c13901b200fc5a981a507622d8c2ba8577169e2d240fe8aa325be07720fec03f16a60ec45b1808b034a016c06c837d07ca07f41d2437d807e0ec45b180d9027215d45a7837d007e022c171875f2d161fc45af87a1104a2d9a1d8c08b034a016c09c80d9007e0b8c3528acd07622d7c4158b4f0ae62d241de8aa303fe2c3c0628535141d0ef609c80d901160bec1de817f053d0ef606c803f011648bc4e843b1807e069409c80d907625b1c55143b182fa5a2c1bec1ff161d07f61f183df16c61a9456641dd8a622d7a09cc0d9027200fc0ee8b6301161fd41f28acd07c62c3c95e820316a5077601f808b05c607742308b531f161eec02d8b5a83bb0b8c045936b007e0df41148b5307622a8c0ff81fd03b90ec633f8b4686fb0b8c045936b0f6a00fc6108a6d007e0b8c04587b51842016c467837d043e2d4a1bec6a503fe077656683df161d069601f8b5a82730364171808b02724dac0d283df03ba0694171808b105a1ed401f8c2106fa4a8418089f086fb0b8c045882d191210cc43e957e83bb022c11481dd177e2c740ff8377956a2df45bc41e988d611a464941dd811608a4171805b0f765b1c0ee8f8b0cf22c440ff8aa483bb2abc0ee867916e507760458017003a4afc8f19283046a01c481c41a585c6022c0ee822906ee069402d867b0f76529472841a584522b845df81e90d4a069458e4377811608a41bb8ab515c207f45df4377811608a402d837703d21a941d28aae86ef022c1148a95289a0e920eec2e3105a1ed401f808b184263c4571413981b204e41bb837d01161fd41f282e30762069c5718831104e2b5c5738ae12b0e1d745688535140a077497b89c08763022c0bc87f486fb0ddc06c808b0fea0f941f192bd03b307641d28a9b04062aba1bbc13901b20b8c04583b1176212a400b836915ca069c04a81e10bf50dd63b1862085e70ba4179436985c600fc610808b13ee0bae04692da83cb0ec45d88c2107be079417581e113ed0796219842d03ca45d2175d13905d6079618089f6827304e40f2836906fa275c5bf867917b50da6235836906e71d5c2834369802e009c2be422988da08a20f2c13915ca0364045846d03d20794114c7550c4107a60f4968a83cb04e45e38ae504062c8a09cc0d901161fd43a983e50272079456d81e982f2069a0f2c3e307ca1d4c09c81e5163a4b7c1d28a9a83cb0f8c1f287530272080c57092df03b30e9454a41a580b6080c570413988da188206cc0d914b604e4a268a388273005c0138327019a036452d928325ea1d5452b867b0349036606c803f147e022c171882d1062209c52f8a4d14c6561c3ae8a470a6a27fc2fd8a4d03ce26c206cc03f147e0b8c25c846d08d6009c06c813914b620c44138a4d14c6295c2b8877324721e840828a47026628b43ec8bc5071a1d7c51e8a39072a43d429a818513fe26c40f39138827300fc51f80d901160b8c236846b0ee204e4526882914ae298c0e4c1050fb210da09cc03f147e0364b5a89ff0ae2291c25c84a908d611a4be0833d255a14a452440d985c612e42548017004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1424743e987d20cf44808029004e005c00e95e500e2598429589dc87d30cf400b801d120201c4b30803f00ea27b423488631f52123c32583e913a200fc4fb8367067a005c00e890100e227b44ee89e507f207fc50089b087f30ecc40e87410f0226044a2884b13f60fe429789d9135a1ce406489c885cb0b948c243ff9572193455743fd88d61d9428343ef897612a4a7186be87d30cf44dd43e387b212ec25486c508c10f765ed8b1d075a2d6a1edc755002e007403a80710ce618721ebc4bb002e008c00e84b1004e11a47d1821b0dd90dd6236837487ab11b4235831f24390f3656683ad15890f0e8dc827f1dc50f063b8877310cd0efe5eb8bcd0c9a2efa19ec33d13d9085e10b866b0c8d0ef65bd852f16d50bd645d82f50a6a14cc5d542f594360bd45124373877a285c1b98a12877b0ef41b9852d17090ef65c9853317050ec642f884d074a0dde1d88377172614dc5ce43b1943628942958a16874b12e423584b108d2146c95680f30b750e765048ac4871b11ac23480f30a450dde297852d17550dce294852514350cf619e983286d30f345ba43578da6563a197c029002e0074013832e867b19f44ea432f94a257920a8cbe102a22f1a196c46d0e7e1d243a0862117850c6e9158866860f0c9422741dd868a0772182c4192f1d0bd629888b685e705dc79c42ed8e062aea16fc2f525910b6618498e2847b2084521422980725c12110c2ed30b9087e2728da284075e7440540d789b6035a0f2c4ab29b5077619e97a883a712b4a5c41d18bd64c520e4c4652ea906960a696f482af14bc5104153831e437a09cc40906d60efc22c410390f6040a08fcb1d177e07fc55a411783fe2c52070c22111450366235857306e5022e236846916ea4b8c552403f811600fc06c813b002e009c06a8c2b0199022ea26803f81b200fc04582e3023e04e408b815301c207746108be100b6055c0e48bc30d4a2b8c95f89f082af2dc459e8399004e04ec25c813708d20fac0f291af0b4616a45ce850d236903861bb815305c620b408b811f007e11a461083550dea03843268bc71f5215ba070c15301b204e45a08399023e0b8c01f8c2116e20744013813b097204dc88390ab236e04640708a9103ae27da0a9c117004e036409d84b9027204dc08f803f01160b8c236846916be2ca43b4831b02ae30845b1887500b60d543a087b70f7620ac37a8b4f02a629e4501841b307e16a436586e516960cbc1838721042618645a98c810bfa25c48e691eb12b614444a64157807e0ddc5af4117807e0b8c0d28b5f16ce207c5b181d306d200fc0d281d316be0b8c5b3881f16c6055c06c813b002e009c08b41d385c600fc0d28b5f16ce207c1d28b6283a3036409d808b0952005c04c92bf0125069617180d90272047c1d881a5104e2d0c5ee8399020a07440e9877d236d074e236846b0fb253b43ba8fcd179619345e941d1874a0da20d2c2e3076200fc0ab80d90276022c0d281d104060b620e8c0d90276005c0138228834b036409d808b002e009c11487f48273036409d803f01160b8c00b80270272055c0e881a507610746171803f0272055c06c813b0116005c0138b5f16ce207c5b181a58f4e0bac0e8415786ae4da209cc03f05c611b423592a50272055c5b88b5f19322d8a0abc0d90276022c00b802705d60f0209cc0d902760ef4919411f81b204ec01f82e303ba04e45af8b63103e20ac5b38b4f077a48cc06c813b007e04e417181dd16c62d7c4158b4f103e2d9c1de808b1842016c3dd87b70f7a11a4594815314f2280cc1f86df16962d5c08f815707d9047e231846921ea46bc8d8811f08e239320abc0d9027600fc0ee813916c60b8c5af881f16ce022c610805b0f7a1edc3dd882b169e0ef40a98a79140616a406c813b011612a400b85f903ae024c16f4153965204ec25c84a902320e0c87a910312060fac2c088b302a606bc0648a0e82730b8c01f81dd1842036409d84a9002e2dc41d883bd0272026404983012466055c5b881e503ae0ff20abc2e303ba0ec406c813b16e20ef409c84a9002e0264919803f1842024c180808b0e261b9436f86f50d9602043258393034a1e4c406815703ae17e20abc23d0426308402d81d308660b4c10f897112b622bc47f81570f762d041c18a9083a7118c23490e7230645f434880492995069606c813b007e0fac1718c210ee604141968bc48273036409d82e303ba2dc41d883bd246604e40ee80d9027600fc1f581d28273036409d82e303ba2dc41d883bd007e3084045838d03a60fb416f8e9305e630841d8838d05be04ec00b8469047a16bc1ce830102720324182937f03490c16254813b09721604c7489f70aca276209cc1ed02720c1216fc701053d074e06c813b05c607745b883b1077a00fc6108017003a0794749870107fa074c0eb965d05bd07961e1882d167a079454643c396820794548438d88da11ac1c6832d25490ef625c8027026e0f0c09943b1946a20b44138be883bb07741bbc377074b022c06c813b007e0b8c254801707621fd41f083a50132069c4138acc87630c7c3af8c85004e04ec254801707622d9c4128b4f0ae2033c9f783e1159a02640d343b1863e1d7c64280270276005c41383570ae2033c1b792a3074b0c7c3af8c850952005c1f08099034e2b9a1bbc0d9027600fc1718017004e) (ReplayFast.packedGroup 6 0x1a41de430986120e3601f91d90e1645fa184c6cb0779061e0148625022e08f42bb807500d200fc184884d06b21bfc1c681870b0e45fc36983bd94d60da20c3c41d030e47741b4893512d216bc16e4187883a1b4c16e818711bd0e3657383d3089d0da6234956709da133c8e84359807e213403a8309083a1a8c25d84b108d2473438891d9230a1bdc26782a7299e13b21aac739163908f62ba802880d309a4034822104ee08f2181c28d1bc508f613484a9002e09cc18191b8822f189401483bf022e15dc1ff4221807e12ec25486a30d8e1b0c55b86fb0e0a38441ac8fcc80d309a4014803f097612a4034822100d209cc0fe422187f21b12034c23d00d20dd4bfc406980d2088411ed3a9005108860148075156a19dc4ca406980d209a4014803f097612a40e086c5156a19dc7e48fcd1c2107f601f87e31f3a3e8470841c180520fe401f406984d200a401f806907f2022e32596be80d3192c230402996f200fc1c6806910be00a2034cb7908da11a40fe92e300d2192c1b4808b0d6a162a045c1fd16f2088c034864b08da11a4971836916f60e345c0808b007e20745bf87950382218c1108b4683fb08f4034864b16f200fc40e8469154a2dec506865316ea2dcc1e483552cae2bcc5c086cb0df610142c58b7f0f2a07f4ac1423d96f200fc42f823d0053217401441e78a765d5a062d4a1214d01a60f3864f0cb601a423584690a3603141de846b08d2146c5b58b79007e1c2c37f891509da24b4323850d22f903160348b79007e17945b7885710ba212c062464796f200fc382805b103a118c323885710ba212c4318b7f16f62e045a387410b1a0fec21495c11995196e0f3846b08d2475cba891c68c9f079c03481ad0ab2196c8eb85c90c9d196e2ac81ad0bbe193e2fa8b6e8c9b16bc927464985a62d7a062c86301890fceb629772818b00fc40e80c4871b2de41c6803e83cf2de401f81e7071b211442581c083cf16145bc803f103a0e3442b885d10c603165c08b7f16f62d1c3a083f280d301a40f3803f0bde2de403a84b908d612c423480c5071918a626789a92bc5031642280c52c1a585230ec5af2ee50ef6ba991cc83cf01a45bc803f00ea1874284862910ba079c1de8a108c5318a430e46478b962dba314c50916f200fc5b78a5d10be08f4014461d88d211acba74619807e1c2c38191f48b7700fc88386ff2215161e01f91850dfe4622034d1470b0e060c234913f00d211a489f8b79007e1bfc8a584d909da45022c3cb79007e1c1402d86ff22961a2c8a0870b225611a489f84d90972118c2588049056249a45f88897248e1fec490892d09de17042c385bb22890cf619e8b028c271f445e2415782ae2f5a2fec03f08d612c4234851b255a03cc402925c8b6b201495683451789104617384108b57133cbd1950708ed0fce1b1878107e65aba1fec4bb08da0f4cc8040cb819615fc1fe456188c207622afc55f1722297c2b08bb08abf63142af8a468b5301d425d84a906120bf43624591802e009c0698591262d16865a292e88b23005c0138af688bf11b423483bf25d60b4217ac46b08d2117c45d82f517561494b068b9c8b1711b445a458196ae0e6459b42cfa6b60b3c55a457d88da19cc30c457386421e9c2b94117822e194c3278bce87531d6c1d4457780ea19f44ca43a988da0ea2167c2d5059e2bc22bac07508d2123c248806f0d0515ce3b8875317890cbe5058b29065e2c322b8c46d2f050f9603a83e5245915be00b80270a560332298c469092114ae03a84690a4701b42484513897212c440285b48a234dd48d8447182ce60a222cc86307610df61c08ac885c70df443682e2889f2f2c59281ff157d0eb61d68a810b1229f21d6c58b0b222e4a1c6c4b909620e942da437b88da11ac1bd435f88d65d621abc74106c652d43c040e38e820d8c071878085bf0b7c03a423d908a00fa0e0c1c116dd00a65a38b6f170200a40e0cb7b14a62dbc234853116d203ac52c40c594a62dba014c82905c600a400b801d004e21445bf81c107660eb45208b11018a2844065853316d1070641482e310a22dfc11e89a52572267c4a287950052005c00e802724762da41ab957b037e070452080c714210d5e1af8361154a284433d938a847b5abc11e85850b1229ec1c68b6a844307f41ab822115e507f601f881d0e8211b4235899f128a07f45b487610a0e4a442ac86a30f8908861fd8795007e207403a846b08d25abc3ff85850d96146c1108b6b0b2229ea217c46b0ec22a720fec5270a6a239a03ac9ed03fa01d422789d480eb10bc03a444f93da11a42478017003a1244b2e9661089d0ea635a866f0c31085e2368469042d0dee18f875f0e790cbe1d48ac880eb27b41bd82e300ea2144197444f93e2630c4ec437b889e0dec4e8845913c10df61be8b5a86f701d43a9837b13c1117e17a88bb2cc214c43a7445b8e8619343c0437b889e274403a882913da0dec4fd4459906227c222bc33f0696115a227c075007e21644f6442f80ea0fa6235881487b72c840ff8bc287af11b423483d70c8507f60fe89d4867b2f743698bcc822f2f0c3288bb880eb00fc19e8017003a2404038807513da59841f4885d07b619e4b48842f317e2aac08b8ba0885f0cf400b801d120201c403a89ed07d219e49c589d887d30fa44f8440988d2199424743f988d2)) (q (ReplayFast.packedGroup 6 0x6be23491c7007e01d425d80a5014e45048bf95af1c8a247c8eb889f01ae48a48ee4157863e00fc115886e81970dd4014807508d215d4248877500da070404680a50082032c2e081af099e055a0d7c469227e2f5c5108a570a5e06bc5cd85a31511070613484690382428c06584d50b8225220e0c4cf005201d40368041019617040abc4eb125a245c08bc15708e5032e18f84b909520bd40a880ca81c709a4020802900ea11a48e791db099e1244036808b215a038c23984770a120004458837681c74e7c48c408b88d2473c01f8075097602940539149230e17940248e452f9e47b406b91f880d3117c8f94041805201d425d84b108d2189407181c10116016c8e7811723e6476c03483750d0601bc17c836d207e461c12680432c3a085444286f112620102034c0690116038c02d8ae08117076c0e08029097612a4236808b04421b1433787630c3d022e045803f04021bec384870523ea0b946c191d88403022c0ed81c1007e12ec254846d08d61afc3b1820107aa1e4c19983ef06d6219c9528bdb16b62ce41cd832c8667070425484bb03b61afc10083d50f26022c1c983d3065b076c071803f103a2f5c5ed835716b5080625484bb0d7e1d8c01f833f07820ff41f741db83820c7c01f81db0fc6384419f96c283b7070407180690c4a016c08b91f315c20dd40ed86828383038c034803f00ea11b42358305065a07047e88fd5066629fc04681612372442494c837c83830cb410083050c4a00fc03a84bb09621f843ed87e30382083c7088c852b8a3f74bce8355067908060148017004e0fa4100435583be0bc422b432d860a04ec034803f00ea11a4196808d0666022c1aa870523b247341e890aa86ab01d4182832d011a0ccc0148017004e080425484bb0d7e10bc03a808d007e21bc2d483d905350cce182813b01c601a4312802900ea005c013805b1fa23f5408b90ad23e60ccc3418355207e01b40698761085e0d7c5e285fd06ed0d5631280e3022e47cc02d8069060a04ec199868308d2473c2368017004e010c0178605111a221402e80f901a61d84310433388d2473c0148075044601bc81f8043005e289c302432d81c601a401f881d15c62b145728747065a045ca5e8739130e0e4c1e6839d12aa0ccc9798ada866738bcc60432d805200fc03a84bb0952005c013846904421b14337849300da35dc3b080d2822f192c23081168117045c03486250052022c2bb86b71331022e325802900ea022c63c82f9061301bc12843058ade00a2171c4bb09521d743b086be847b11a4247802881c700a423480e31f52038c3518069007e20745eb8ae106ea2c7411e8c790ae21ce45ed8b1d00ea0e4c1ee83b905fa48b452b423d805219dc23042018a56034a071c23d005211a4248803f060a1bfc171811708d2038c8be838d06d2072e49692470c99038e014807500da0c1401f86ff05c60804034846926620c24345832d0b5e038c1ac86d90ff621a41998b63039610a48a08355014a2864852435988d225d44b9889f126a559c91491c686671f0c234802900ea4cc4036833308520ecc1aa836900b224b49238359245244fa1acc03f00ea02942f890a686ab00fc8ea85f122810cce2348b5f141e3be416e852f238e618c46e40e3807e0c1437f830900d2038c40e8f9b23620da4129c1cb126a24b44b4897304a50cb622c803e861300a403a806d060a00fc37f857723ba0da44969247065a1164184432d88d2493c8e8430585c600a42bb81170d4601a43128469239a46141ac91d90e224cc436584ed06125592171c02900ea045c23482e30926029c4844201822e01a43da8201059a08f41c681cb0c310b8e0348625007e01d43858ae105f21a0a100c0e3022e189401f84bb096208041718f9d236e46ec37f86ed100e210464291b5174e1f748d885c523650b8e10087b501c6045c0348625005200fc40e846905c608f42bb883f10b2161c18493311df213b4212841f125e24d41bc89690d561abc16d868f0f9a25644ae897f1346116c3ff8be485c700fc25d84b123b23eec8ee86ff0dda200c421922b06f63d8c5ad42018f6a038c08b86a300d200a401f80750d1608f42bb885903960e348d8829d15b62a545668201045a10a44f9903722820294852423d8c4a08f2115c75f190a0b8a0c3c029132a01d20a8c03f08d61d74309850681c7045c0718151030d083e39d82f483cf12ec25895c51fb9061e01f839300d220745eb8ae107c20d520a8c03f0fca12e4236846308d612c4082885714fe3f347dd8b3f1f7e1bfc7e28fdd0b8a079a071c1170c4a00a401f881d047a15dc0c380e30c32161c184820f065a045c30c80290aee1a8c034803f103a0d8c0a8897f12b24cd41158aaf157a2a5c4b8820d06660c14ac18abe845708443e6862d0d1a4fa2107c625022e08f407186190b0e061c0148577072601a401f881d0972009c5e18ab916be2f8457186110f9a08ac1ed895b12be0f7c1e389452572296c09b8b3d0b760fd41074309822e0c243248ab8861300fc40e8309065b2d4c4cd8aa28613084c01f881d05a60d8c557845b2e6e25c2071c1870052189408b823d0aee0e4c034803f103a0c24153832d15c62b34572935b01c50cb63658075060216ba0a8c03f103a054419687808613189408b823d0d4601a418483bd08d20b342ce43bd8d96) (q (ReplayFast.packedGroup 6 0x22ea8f98b880eb005c0b2854b017a51d420991292516131c01c94930afe169c0eb94d080d31b9c9ef85553181010600b84151ed60e2201fcca32b5500a608c81550a3e0e0a013c4cf2c09008e232853b2729007611682352351005e00e8029007e12ec254846b08d2010400b885d091e19cc35f80270b0a146c011898d239d008e013803f003a005c42e84bb108e12c40148469091e19a437685c108c6008c28691d1238e2f742c69756804f00fc00e801710ba00a4234848f0f062184295846b1442009c06c85070bd617c48a28b5b0376295a013c027007e007400b885d005214ac51085291719009e01f801d002e217425d8847096200a4234848f0cd21bb425480410ce61afc29885c10046473c8f691f923b613642f585ef011613ac8f29149215a24bc496814b26de245cb908082804700fc00e801710ba12ec42384b1005211a403a848f0cd21bb43c1867300821dc425c846b0586008c2d1851b255a49742f78345069a2f143d98411067a47448a591dd23ce615c3c64023803a005c01f885d1735005e011801d005200fc11e86730cf21e0c0138069018e005c5cd8ba70a5a149451080c91719031e0118469063e3ebc7e1850d01ed01a6013801d0ee200fc28980691789009e00e8771007e11ac234851b0b6a0e92011c01d005201d4234806f0cfe125200bc03f003a1dc43c18017005219cc25484bb00821afc25c846b004612c401381d901ee032c28380c7019a05ec2bd82a281ef2c4c5cb81ff1551032e1dd8ba10a4a2e22063c041097212a42358507018e15fa034c01d00520c7c19b8727020a1e3c3648673023d010600e8029007e01d425d84b1107a2154428875300821b2403486690dda032c18f834106863f6419e81d905ce0b22065c01d005200fc429883d074a1dc403a846902a2148c1b94069807e0074429883d074a1d4c3b880690f1e0dcc19b815080d300a403a806d0931010600e87530ae61dc4014803f0afa1f3c0fe86bd06f60cba00ec029097612a423480690196007402086bf0cbe123a020c01d00d200fc23684690df61c14321401d819600740348029007e01041fc886e808301a4014803f07f20104014852b143e2f3c00e80cb007e219c0f4852f1731032e00e8069008207f40658b5701ee0c7c1908b1b072a2cda07bc041019603dc5d18069007e1f6c25c84b11c2232143bb8b3f17a62e642c48fc481ef01040658bcf00d200fc35183e9156e2e2c70887770a4e2e62065c069007e1a8c3ba8ab71c210076034803f003a216c3f080cb0eea03da065c03f003a210c03487e110b6216403a80cb05e20cf410781e71c21032e01f801d108601045e980690fc61f8442d80cb01ef083c70840cb80ea12e42588777167e115c7e281d5075900760348029007e01d425d84a90b52032c42686bf022e055c0c3801d061231fa00ec0cb095212ec034803f109a1afc08b8157081e1dcc2d4846d002e008c00e802708d2190c10d880306862f14171830501ee01d20c3c0cb095212ec034803f109a1afc08b8157081e213c3b985a900ea12e423684691f92061c3218803178a0b8c2bc91e30abe03de0ef83e301ee16420c3c069007e032c4268117081e16a4020807508da11ac5e88b1b030e0e4c1dc83a1076a295459b81df254a0b8c2c8418780822f3c01f881d00d2032c4268117163652f44c092b306ba2f443a0832882af01a43518041005200fc40e846d08d6192c30b865f254a2f3c5e88b1b166e1e5c1d097b8819700a42958069007e032c08b87050479045e1b584bb09521b141e983ee819701a401f84bb0952005c0138397047a1c1435f8865085e0332034c02900d210240348075008211a4c788add0602032c8be917f099e53a427640cb8082032c5e88069005201d401f84b9095211a408b88631746055c52a857f0ac647248ea955f207201b41d84157807e218c03a98f115ba00a404682d90761045e02080cb00d263c4014857715622d5c1698aff05be01045ab8bd1179e00a42bb8ab106ce00fc40e846917a621a41fd852b143e045c0dd83b3087224447d48983037a2ee208bc0290a56287c03a8add060211a452a808d03c2073454281b5228244fc1e89078819701d4034804131e22b741808bcf005215dc5588367007e20741d4883f10b2215c5dc8bd3174606f44c492b901960f9452a40cb96ae0fec01f881d037e55e421d858105a60f3c57f4069808200a40348217179901a60348041005206bc06581170586061c0ab87cb230d055e01f844b02ad061e0658117058601a4341803f08da11a44339231059e0c348c34117819601a4a95803f08da11ac08b8fd114fe055e59891b8822f032c034952b007e11b42358117063e1d7cb5d8a7f2546055c1b783e904ee2814568853515c5045e06581d880d3032c01f846d08d2061c23082d100d2045c7e685610586190c1eb880306f5045e0208bcc81c7113443740cb805211a424880e304d201d423480cb011a070485184cf2c06038c03a80cb011a11a413480290382428c267806d0082045a0e0c13b005201d40368469010e22249b78917125e559c0e091d109e600fc03a84690bca172c2eb913f239647240ef972c838301042678473119a13aa065c02900ea01b40658cb4835f197c5e640cb8196038e234802901c612448e38041035e4294ab494911111) (ReplayFast.packedGroup 6 0x1ccc8f083b5220660740c286e287af26d487343d5a95200aa1e9c92709dd0f46497926b23ce497c8c043cfa3520ed487840c1845263449a94005800a0304b29907a879b00ccc4343cb851e48f21e4c6fd015e31521e0c4e7099e02144d588890b82628a1dfc4a7095a263c97443bd900e17ec4d443bb8b3e16b443643b98bae252200bc0171c1103b600b80ec8433005c10c40f5802e03d21dac01728ed0ec600b8f6a875b005ca2843a9802e589a1d2c0170f450e7600b956a872f005ca494395802e49921c6c017098500ae00b802a86f735ecb2a43778d225c5c976923c86ab201c2fa4005899e0d541bb96692bf6001486f4357a24a225a1aad14906f60ddc1aa838d22961bf434b96db0d2e0124267835709d624b4923968929aa12cc273818327764514a1d90de86af450c2f085c506ad0e361c1889729750e0e935945286fb3bc48b6437b86ee133c895826f131627ac497892d24d6491c9264377818241e21bad567125e0dce935949e86df0a9c3b5436d84e64f6a1b4c6fd06cf1a5ca2c435f809207321aec14f06b32d44b094357a28a0c748a64355818244e413984cf300a41e21a2d4a90de10d0693c891704c25d2cad7433f89aa0adc48243379de650ea0f4c2a906510306163928b058e0304bd882c703d203048a19139006a52c417191488667262c307975e85c713540d442c7858e029c0f4c1e920390b1e89580c1016a00d41639841066d0b1e060818105c644ec199801704da0aa403e8f6b22a60ca4163433d8ba237ec5b084ee86530e04871946485c7060419442c7821a437a060c0c105c644b4a37913522620b1c86f8691099e11944c595b5125a44cc9238551294e5352163d46f226a44c426784650a7e532449782c72f450b8e060946f05c50c862eb8c3a85c70b8c19942e5831e3632171c31f06410306172913122ea030419e913505c644b219ec017099244b4024833d0d2e51dcc70982f2f4616ac0c1892d0c4a491c92796fb2a8e0a9c9159560867b44b4267833d058e13aa19ed137168a44b2172c2e5066f2a0c26a8c0922a90cce541915485cb03041728017099251dc0c0913b22a64544ae7892f125a49ac9238161017a0aa413695d90306581c12f42e585ca0c7c194d1572276559c497926b2e850c7e4ce8309a48e24b497442e5adc20b948a840c1a1be0c2418f80c1225a119489a9131307245d2060c31f21be0ccc29f8329227645540a387c309aa0302199c321063f437c18f912d226245d429f8147065a462c18e98e1226657cc197d20f12590c7e86f832f03020c7c89d432f8302454218ec69706390cb63df85dd00c657ca194c4cf009209ac9f982a9133a3c2c8714321950645a218fc4d509da24bc49688a7248e58fa18ec6fb01ad0306276892f0bae0302184d6e121be0c240c091572276454434982ab04da14fc24f93e686135b8489691372262119434994bb0a7e5392182c2a921c6267217ad40727a90b968b5965124510b8e26781a885bf1ec41c742d98a7617142b541e983d20b467ba8f7101b9086e10d82c98062010c232892d02a208f64968213122e1db49eb422b8eea5e9a0fec2931a3107a689f823d05b207a411e81fd227e54b4267908128e649844409085122e1a5c37e95952d12139c286907e83d308f4018913f03d208ac84141e9859207f489f870705a21a5cb6d82df0d2e44e47cb888903d212dcb4442df847a41e2164c23d227e0b2416c81fd227e0b7c34b86fd15b21b2c2678f7d1ef6459c10984eb2b9e17748b780d722e50b7e89f82df24c250e484042dfaa5a4212164c23d227e0b2416cd083006208aa164c1fd227e0b4434b86cb0e0e192c2678f751ee2450c10995cf09d645142f082c885a308f48a5943920f108f611e914918d207f2167c27303990ae6ad6824d8062133c232892f125a491c48b924f29aa4f5caca8c3105721b3c15d80e5046224843e4824c847b452411e807d006207f489f84cf052e13241688f230d2e1bf48a182c309d6573c2ee82ce85a344fc8a59261228d084e0188043099e1194497892d1262491c48b8885249e53549eb959500be084c20180e5046223cc47d88b912be18b42ff89212b6614fc0c8423da27e08f40fe42cfa28a0b2606b914c8587005c021892d12625a2411088850966139c24b87a100be088c161423d8062262c618892d047a1c04923822322920a5c2648f2f0d2e493c1109689054e1e8427382c3861a210cc7d424d91e614fcc41423d931624b492394bb229508aea938dcb17bd08860219247122e57b4ba593d68437133cad642178a8a554a107c0b5251507f60fe912a840310ac17041fd973e44fa0f4c017122e3dac575914483cf09a40e641dbaa16573a0ecc7c30d56259cbb640dd807a1354018964f30fe13b4aba8225046224bc496837924d6491c04e80dd080621cc13b86912b2e1aac35487970e9218344a68467001a13d4a6441cd856e59149ed41c1816a306a0dfc7250aad06f68d6842b16c906be3e7942e835313b40c3c92f06f2341a0abc1590dcd055649488e082a30c74438412d87c25b0a08fc0492a49045e2a0818f0b36251c4a788a7113e04b4003943a821b05ecaa8854b01b103de3e1845281d317d463040d9817a00e4a4a8133082606a479080e928c6043406640cbaa720f2cbc640c78092136ca46800328f9)))) (q (q (ReplayFast.packedGroup 6 0x5b422f946901525ec48dc8049059d117e040846f0c96047c22f816d014a11a416294bb056e225c9238bf3289e24b42ad97a288bf116c0e4845e88d3116c040846f0c96047c23493fb09921aec8d2446988b607241af905488c70d449fd903888bf0d7c82a84632055116e0f3808108de192c08f90db0392133c23291e7007205b4054951b09565ec4820846902164e84a4a841329ad079e02485af2ae90726040846f0c96047c0b6803908b6079c0e480a92f620244134845f047a479a234d1bb2e2a442a11ec0a92f623f5c0d684cf08ca46ec11e97152b9e442c57791ee88bf0204237864b023e02a402b950308be11a44b2987088d3540c233d36b23d1117e38598e48393192c0f381c9173e46220e4c465010211bc08f845f2e66559c4969247125e2e7ca6a81c90306439c29c93de88bf559c496924727c246020f3c45b08be010c040846f0c96047c0b680390d76461c05481e70121117e22d91f886bf00e4040846f0c96047c0b68df90dd609a422d835f08bd118e02485d72f9d117e816831f20ad116e01c808108de192c08f816d0dd609a46fc81ad08b6010c0e6445b9fae278c8d3823d25d1116602188a124c5115e381923688a7106ca73444f8a9e1a7c1c6443ba1e655248d54439a0d21a4ca7b442f8f861a9c1f44425899247ca1a8c4c923c9047e08f800d000a179426784eb084a24b21a5c351069606845ac4425a48e6074a6a975b20d10f8e3fd86ee87a318946c44221859e4262061d12920e9003608f800507a2003406184c71c8a4a74a9f903b125a491cc0e910502d20f941f140c3801a001403385e51c8a47ac8f680c3207600d4a599841230646d4214810d220a04fc9e040c38df21a5c7228fc500fa133c01880ff24b23dfc4408183030a0884b449105096605a4b80813300821eb406192e728590036002800d098e01f41ce86890b0a1b2c2ac84cf08ca4a74497892d06f249ac4909247122e6074afa95af0a1609dcacb879f0a862574aab86a8801b131c03e839d0d120ec4006903f081e24ac8c3440f881e2672006c00500fa0ec426780310092119407f92591efe220c0068183030a02e488481691bdd107e453926b025110262738545167e131c03e839d0d3e05ec281955487ff1a5ca1543e5814e58221f1d90923050f4608f90db000a54fc8208035253a24b4923981d249e442ca5f80a70b5d0ef61f1918b085a45d21abc82318e10d063598dc88613596c9c941cbac16587208fc0050396047c1e883bd07ca0c2472290a886130124a92835707fe15442738309054e10244038ad30d121c0c13b8340881317ec4be92e886130c2492743ffa0e61c0472292e920e224b42739247122e5a2492795af097a0a9c31289a929161bba1abc0b3009254942ef829f17c60ffc61992e90bea17ec1ab832287ff642483343e5800a0f441de81cb023e0124a9283e507fe4ba413b8691064624bc0c1926b2fb609921ffcdeb0d22102486943fd8f765a04a8a43e59bd641d21dec1cb023e00141f28e45253a431c49684e7248e245cc0e94d52bea41bc0c185090aa20ef42df43e58396047c3bc83d18396047c8564357925a201c0c184e70aa2245cafb85be824709dc091411f87a20d5c1f284cf000a0ffc08f910707fa46141fc8187236d0ffe1e8800506ae0f94267841f084a10bc0c383fe882310442558960885f059c1fc82770d2210248c192e9125e24b493592472b2e53541bf97ae87ff1a4420491b50aa21a4420491b522ea37ac8dd870104ee0ffa212c0050092549426790e7084a061c87a4425814e00140249525052637ac13b910b0e0230da0c3c1872a29107e1fe80048823058405e947517fd0fe605383f8881f09ac154940287a300141e8835687f30a4c0b398f487a3012472289b50646060c1fc435787ca00148f183d115060124c1891e12302029c6f582770d22479c3808c3705260d5c2a883ff89ce133c1ff84ec86af46cc881835730390f460249831244257fc4969247303a0f44a6a43e5800a0f94a9f840f207d0d0697483411259103e00280492a4a4044348840920761544c4b83228813133c232853b29ca5f221ffc92d077a0d021fec5df18750fe6b37910887eb1a841c643e98f8645da1cbc161017a104c1cb43e5800a54fc94e8049125a491ca3f981d29aa4144c4c901687a3626489142c38d2a24820e5c1cb07a20b0ca5990ab2966001438383e50d2e4ba41fa892c87cb52cc2d090ae8587072c1e882c3000a54fc80142c3800a0f941f484c9052e505c37e95730eb6019c34b807d000a18541e782c31c8a40ea1f4d53f20790f96002953f07ca4102161c4c90dfa0a5cab9869700fa5af401882c287cb133c5a2951487a3072c00283e929664324383804907a20f9486643e9800a54fc81c43d18d2e0fa4c18892d218e5e8c18e85e9219d0f3e27383a507b9072e00281cb07a20f3c2679515125a1a5c85586f907eb3914b4484e721510f3e00283f9000a13241fa8e45136a0f3a1fac3f500090fe634b84cf0df2545449683f51c8a5a24273918287eb133c4d3951487b726d488243d18396429c00285e509924604a3791b307b63914c6d83b523c1072e00283d1000a133c0e5951487a30f4494e43ef8c661a621f4c04930625a2427390c687cb17945a297a287c710a4c3b43dd89ce5714936838c87b7) (q (ReplayFast.packedGroup 6 0x133c23784b1230211d42eb9183064613aa258c00d211200cc267846f0952460c2589809000912c600690893036461c01996c911da27e2254c00d3022422224bc17128c112562d7809e88ef5dfc0d9800d1b0642ba23ac6cd099e175c275892d08ca1f221e0c0332a6506ce0d983c1006651248c243c183660c7e00690aa836706cc006847308ea23f48c3985500661a5c37c9183063e0f0223ad83d08e700340c0908888db152c0af946088d7151427385ed0c510c7e134967d11d906ce18f81b288b317a4449431f863e11642379855230600cc9748323925e4dbcbdb95410646439a234c14f25f1119e34b8c4688c70a04019845f8bba224a22cc00d2112003418f90a687c724644a384790b2618941f1444f8512016221dc8e31139109629d85c500c6573a204c69104ee48f21dfc60f207d0d8e0b99828865f0cbcae74337845a43c2013c049066d00362378027001a032c00291290306133c2f294ea819744a405e854b02f64a2c2638039039e075c066857f019651d2191caef000900361b1800d08de0204a87811e801b0c8c006840930aa0efa204c79b0072009c5f3955104d205ec26385ed14c210243da950323110efe1918039004e2f9c00683631f263e4406e400d86c60034013955104d200e4267846f077e001421281fd23724424a55842f912e229c9358128884b00341919186877f0c8c006802700722f9c8c34363804e4a2c1df80a708de0d8c00283231bb2061487343bf86c611bc00298b320210ede20f889686c70c8c0138039110e2f9c810433f84d2565a191cb9f06450cce4b4980686472a0c013955104d202041548323066504a60c28381027e04a2199c049099e11bc92b811e864700340138887207d0bfe2f68408801b009c006818106320bfca8782c6863305ec01c8df923090bfe013817b007237e4c20917500ea5544134807d010211bc4438005023e439c19f981d2312225c1d888a72da6460a163c17b007237e4810400d804e05ec01c984100ea37e403e808108de192c0068887040e010c16390e722ea0b3c96b91890762460a163c02702f600e46fc846f0102192c006888708b2081e0c0902082471f84c668f3081cb552c87a4027840e0b1c072802700920bfcab1812308c23e2c8f3950f2072029cbd88c6723661c0c146846706650bfe163802723c90b2611a9400858f0394013803908de13241038df9296252cca8d8161058e133c81c91030062061411ec2351c91086e1179622840f009c0d9c18123010396013812323c5009e11e821b0592048c01381b31bb2060c01384cf08de118410380e50009081e053816d021663d430781ed05fe319a0d9c23d0092086cab182c908de016c8fc8fd5036605b40b0800503df26d488441b3814e133c2379609094e12b4b44892d2a2a57cc00285c102160c1c0fa40e58bbe56f2013c0492ac611bc191898b1bb26244aee8027125e24d40c180e508061dbc15386250c5624f41bc88c712d221dc0f780050bbe60c4307842f04ee183c35786a90d1206cc8c4984d230506ce11782e1040e19641b18319036507be230816d021602940f781ed31e6183c63343238302461a11ec23d04360b24024812308de0edc0029831064626d4a9f81832076552480843b788de02a4249846118a6183c56c903e847b048c128821b047a543c810423d84360b24091846f045e2b64249903f08c2575a10dc123010211bc08f823d076e05b4052810b007211bcb20821a847b0204237811f02da0b24091803908765904a8d80a9084a02448db903d092609a43e18c5906621fd411e8703077d10ee09183b783024612164c2c9076e0124164956328de1324267846f29664fec00285df2a2a60c419189b5126a24b40c18939248e245c92795af054e18944ce917508761a5c8c184e7063a1bdc1de918b0ff620da1dbc4c9007211bc1db8df92962546c0b082c7136a54fc80843b783022b6481042c98992048c01c808108de047c0b693fb2a361bac134918500920edc16489e3039a41821dbc4cf0bba6252164c9e3133a418c923831d125a573c82d421b891e04d20e4c0391bf202d4acf4123810211bc325811f089e0204237864b023e048c10d81c90e02546c256816d28d21b2c0d6903f1fa63f3c1a882132be6573c2ee91ed01ae47ea10dc1c9010211bc325811f02da06b401c83b704361be4a3786eb04d20b24810902f133a0aa444b924724d624b412f95cf070240ec577901085931b2c16495cf2be6177422f89e32305117e34b84e7063a5a248c5888124c5086e1db812304360c7c815421b83920204237864b023e06b4365864b04350ede091808108de192c08f8463076e22049319180876f491c1db924e88b7139c1af83cf0fe618cca634123810211bc325811f0246113e9fd84ad094e02940b681c90072133caf1810b248e245cb4494d5249e56bcb2e8183054e189400d804b009a07b437b977d01990efe1df951a82470204237864b023e0724091951b094e12b438096628247048c541808108de192c08f84cf08ca1a442278b172305113e3488aef21ce53dc978412382462a0c813412380920204237864b023e133c2328a8330aa468457790ed0062048c23a435f89ce113a0e4c08108de192c08f845b08be07249fd84c923f1072622f845b03920d7c832445f88b60204237864b023e) (ReplayFast.packedGroup 6 0x4340068e4520f914962a584db098a0034c29815f28c2431428685cd04d6267420782a9112e226c251926b1296165412f818306fe5e1a217c697098a06cc217852500fa0e7400685270a63278c82545278862149a295c5270a5309ac0f44527801a4402292c00d13c64012217c1b3001a148c4438035308246c4217815329aa226c4a5826d081e0aa425183290b9e437a217c00d0366148c01a984123621a5c262807d073a221c88d915b04fe10bc1574523801a429228fc2992cf9054e0c58152836723f40d94431809210c228dc29b2f95144e024800d0a1f4504a3f91d68a1702f40ac93c687bb0d7c1ee45078b8e4312218d79128750f26019947c80f701ec11ec00d23a90726bdb954121bd031e018823c80f70034237807b0392031c24991d90dfa1a5c00683c9206e00bca39800d110622049b7843108775edc8804431a48e5a24a6a84b330c90f2604083c8818f072403d86fd0d2e003406380ab006609d40428889248e493c15384b12362053c444924729aa0034b448bfd09ce0564156d5d32201031e0069141018e44040a586fd00921a5c15691b108622224923968928fe139c8eb443184f259d2156c6fd052a058c13a8d1e839301ec00681c9284e42920e4c2ad0092136c00690a5228251bc0e48e0b0276440418ec18508420bd2157c049001a51fcc0e911a855b01ec00694b3214908060b9946880f701ec0d9c00d22fd01ee006807b0402484a03dc00d23b20b34006807b08763ee47da8281045e5954448888912d221dc49c9247122e493ca6a95f52b5e4edc15382af055a060c284850b0a1e189431391d703660c743fd91df0efa61a417086590e921ee4218871c80f7012400684c9045e51bc8d8827f02aa477c18e91d730ce39149db91012282247cc29807b24e640da27fc42b08050ece1409655045e477c8a083b3112113d6154826b27891366b6584b6899f155c30384ff005513060c18156896f1cdc2ab87250c3d02fe05f80bd0aad11ce03f80bd005511ae420957088770034860908d040309ac21d415588561efc2ec877d0402055441d443b845e012426d95b0880710ec4c843ffb0f61bc21fdc08d1a1506fe1d281bf0fe50ece4b496f8863f40cc8ba42c385860c7c82643679c1a387c1d98d0886471e243be8e5a863f0b0c1179024858708b411a919a857708b480042b984d64222126c5f303e104ae453936f028a04aa057c449015d081ec468082836b060c0c2912922110606085832282a3053c0a29889236903a634b86fb0dd901b626286fb07fd010e29f9764801b010ca8784cf02a206042eb84eb125a491c48b82070572093434b86fd30aa535492795f52b5e5a2415384030ede143c28584a709ce189437e86ef008618ac31386970bae1564325846f001a001462480e91dca01bc0368e2519ba19440da8f031dae2124c5e400d801a31047a886fd0086133c2eb84eb125e156423280ab18c217cc42382bb18da1dfc3bd871c857714f416142078302133c2eb84eb125a0544620800d040e168480586970dfa6154a2c90068573310423941e782de50420c0c15103ce31040068181211e436c86686fd0d2e0124620800d0982431c18e84e7219e5a249fa41e783ce093437e846f0086192c0248c41001a130424790a916ee0ec2126cc4100860034b2f90ae83cf0124620800d08de13040f3824d000a3ccc84881b10761093602484c1188200340c0846b212108861c08ac6842709ac46a41b389ce16fc25e86f682a305440068c4121590546021898b023f183c08dc92f06f238ea06bc0ab096d017e37d96188087010c620831e80870d9c06b846f1882047c0d6804300be046c00684cf1e823cf485390af04260c7427585dd2161046e02b800d08de17b408d8491215e42c41d885e316d9046e18e90ae80bf035c620800d00bb3d0479e80dd2159010e1b380d708de310408f81ad00ba010c00684cf1e823cf415c90a68087010c00696c9044101761b380d70062010c2378c41023e06b40d982cd001a133c232811b2a1a017402f823101fa559c49a892d12e624e4923891702a2493ca6a961f2b2a0aec367876d0da61c6c297852d049a24341fd90cb219e20cc41c87bd0869046e1b380d7006211bc620811f0bda015c00684cf08ca11bc85684912ace59ccc3f892d248e245c577817129aa5654834852d0236353a25dc8311d410fee3b681ad059a207438584550bde3b5c0a8862319a60fec36c436798821362091c1710245035e25d846f1882047c0d9800d06ce402486a80ab01ae43249749855125a434492394bb06d2435a06bc00d18820124237811f036613d42f696c9213a0b3c86b86fd0d2e035c1d890d90bc6277a27ac00d30aa43421b3cc41001a400c0d98c4108de047c25d84f509b2003423790ad2ec2429c38397dd25d2426449682cf06ce42ba27ac1b308de310408f80ab09760034856976109b21c1cbee85ed21320b3c85786970762035c4ef85e32161136600684c3b0aa42a225dcc41001a42ac620800d20061a8c2378c41023e06cc00684bb214e4ba4497892d06f2491c92782a72f7642c43dd81a7253512ee0069855215217b42a28deb215e139c31444b9a8224e0a25bc171060e1d2a258c2952b4511de98386f088eb17c4bb14323842e242c0b897f103324ab20d9c4770366462400690890066))) (q (ReplayFast.packedGroup 6 0x4d84125823f278e007c01280bb00f505760ae8037021655bcbe8943f017a518c0ca819306561cb4b72974706a5041e08382070d4630bc00882ed09aa072417042edab1a139434b86fd01560a54258968d2b8a042415e8111048a014417b4207820e0bb4103430586de119a103c1c92366440c0198f9702862224907820685db041c00882ed11da135418e82e1879a4602103c4d5040e5dbc8d9420782a2081a083c107002256341709089215642c4877822f04790b8617081070022563403890892156429c15690a885c3041c008958d05c20c1484490ab214e23b484c90b106d308bc0aa43058d2e1bec84490ab214e23b484c906909aa08bc0a3832f2b5a42a449a943312d2506a170caef211242ac85388ed213242a4ae8822f0b8a24bc49a893d12d20b846a4856685ef017c17b405189ca1a5cae281dd0332146431e86e900a216fc00f84ab2dce1fa41ee42f7815617ccbec42ed809e0a6a083c01109aa0bb427286970dfa571414a968d0d4630bc0558109048a088c853958d2156175c02f90b1250a1df4aad8f03126a17cc43b81dd0c4a195a02fc29500be5fbc0b7810685db0bdc85385d72132135437e84e5009e1a5c18290a915de41a429f814711b242c4a1982ed054e1ed4bc595a6860b175c84c84d50dfa1a5c29d829b20d2051c0c7838127aa22ac4539271128e37a412f429b806e042c125850a8023000c8e3830500060044851917d006659549b7892f053657448e5429b898a1a5c1ca90ff05521dacb6491ae84430a6c94a8220860b000c8e380030022428c8e48c4b22f9004600182cd18e60c141b491c701561bf434b84c50022135485182751e7e472a1b4c003238e0c1400190a3015609d4019808526de24bc001848f13a657441d891ca863b13541dc43058006471c85182f5806609d4042936f125e4ba48e442afa786480a156c22f2b9e08f649a896903cb09aca0c41c989aa0f020afc147065d042615f8441062103b6136814721ca5e2c48340e780661dac88040cb8d2e139c0f2838c80f7042c01b86fd060e07b40768453286101c637d87e31e69009e15386f6802309249c384e7073a571400c80110042092c038810902225f0c31c40038196000c14b80272aa201ea013c0030992032c14b8f2300fa1bf4a0b875b059a31cc34b8615079e52cc006815f0196509c001c00d214a000c01380e72c962224923891701961a5c37e96db09b60124a6a924f03060a9c624851309ce154423b40e78196000c01386970dfa0a540198aef01ce1f8cb5596891e6d039e024815d01961a5c37e96db00f65f740068465006640dc13a80851112492c9238871054e535405c8183263e04cc259936729cd009e06586970dfa000cb6d8295004e039a0afd141206e53748eb40e780f6032c1668c730dfa1a5c26d804901ce00cc0e48889248e245ca6a924f02be060c15384e729323124378862508f214242db84bf09561534217415fa9aa054c00682af22b5039e006915907924462013c0cb0d2e1bf400196db00f60034bee91d5004e039c4449037005e10ea013c00d2c96222492382ad29a9000e2918027001a46c4001815f2de2012426d80cb0dfa00cc1459613249208f44448183248e493c15381b2847b4e1444492470a2506ce273855129ce48ac527415f95de003406591b103661bf4bf3815e8367053c8ea415f801a4e14444936f248e493c153804909b6475c8ea853b0b8614341f14027804e148a020c5d52de5009e013800d236201040a49140808300348d8828b0092009c26280030d2e01fc1ce800d270a2224923850e804f000c0138889001a3e5c8d840278092152c0af946100fe1a5c262838d099a032c37e9247122e53549278183054e5e1c0208a72800700348808027000606cc2914003801a46c400190bf217a135c0c78381028e012417a4003801a46c4bf38002804f1a5c2628027073a139c06586fd2b8a00348d881b3070209cc11e906d20fa06141db981c847b11bc06b881109224a5459541b3801a46c40a197e7270a2224073c3690195009e0069101001a46c401382790005009e0068431217d000e006814323ae009c90780032851032e006917f019606cc288823d00f611bc18280e7001a1a5c264839528de0c72073c4c90d2e01f4273838d0a9a1be4ae2835f28de00e40b6924325ce637422d875f0eba1d4c24880d101aa1a0434398b101cd0c160d98511060a382c0d9946f0a22149a182c00d019606cca3791b10992144403d86f908de1a5c947826d0a4e14ac1bf83048a5702f40b680392df652540e784b30aaa154cae392430a16518c19d873d0c660ffa293c00d236214ac2984511819601ec37c869703661324a3793fb0a2205841da8ffb31da03642aa85532b8e4b9cc6e8e170181144606581b309924feca37823d001a0c76288800d0a4e440402484db001a0c72293c00d228114962e181531b1506ce0d98522885f0d7c9739412819713140d9800d0d2e10bc846807d073a46642928527204a00c49f680cb225d1496006842f0d2e13140d9908d00fa0e748cc804921d650ec44b8899114e246c2928aeb204914964438035225e6104b6991b0885f13140d9800d085e0ed42928531001a14d429ec0cb021914d68028031045a2baca0594fc8a4b13141da800d0a4a42fc293c8870219149626283b50a4a) (q (ReplayFast.packedGroup 6 0xcc13a959b011249c44449247114a576409482a9236e31948c241c9839231949e181b085af014401380f100ca13543a683cd05ae31948c190e730c2335409e8a6885af1d340e4d2a900663e5cbe3808281e30144ac690ab00a2009c07880650e9a1354834818503924264632908905720886117807a8393061409f82730702107c44b88bf2bb25fb41538467216103c6028802700ca03c402880272b1a319411040f18e9a41a485480ed2131019626a81c901e20144013874d0022437c01983cd05ae01940a1913880cb020c032830485af004416b43058e9a437c8a6830522710bdeb0b980e839303c402880270e9a004486f84d5079a07240a1913905af319489541c98066020c444920f228903c6008907881cf00dc239402781ce1354013980b214d009e073984501ce014401380f109ca013c34b92e9136a24b48349247309e060caec82a70552422401b84730dfa0d12078c0f123c2174c11d90a681e31394c2284d5009e42a4974818b136a24b483489250f32142401b84732952122a013c0e709aa009c8d990a705160bda013c0e7308a004402880e703921354272804f21324ba40a6892d126e438492388c520d2154416b80f102ba0ed434b831d030616c401395d8863b1544c6b922b309503c607885b7154242c216bc4d501ce014497490e120d2139402780110bf603a640380e902bb00dc0ae41c98392039c26a9171214e01c48d941c981ce1354a8280e709aa4ba4497892d126e24f449288c5213242a40a6818b00be49120b2d7c5252e219a0aed4a908e5039e00891430022072483c407180660a2c4d5405180a2000c8e340518022057401a94b3099201f43518c2f00a21be4001869700e20a64aa182611a32504c79785fb22fa185c30a83cf034647248e5826b0a4901c6008800502ba52cc03e816501ce0ec4038831d05ae46d218ec07d07620014001831d253a24bc453926b025201d4889431d800a0b5e0c582a914ce5762038c15d296601c2073c4c9000645f400291af23922a3c1548429029a58ec87f83b501ce472a157cc152ab50576001801100a21be434b815d05ae000c18e8005055e13143f690a300660214444924722fa116415491d32bb239dc0c591ca855f0c7415742d7adb60abc13a90a2855f00148e48f6f2145039e0c5963529065762028c0110006039c02882d7231a480c8a782a906d2443c15790b3006a550cc20920923fe10cc2f396a0855f000c1574369845e000c1308f2b21650bb62f284f3030a0aa4aed892c85af0b5c008800500a2039c00182ed017644540c282a92bb2225c9b7965528de42da176c005000606c487482ed030a0ec40d1946f0166123c60542d780220144073800304c20b5c18ec27504d6422a16bc4d504c2001400182d7216e0bde019945a85af001405d807084c300d423840bb845e179405d4071800645f2028c0e70022000c0b2805123624634901914f085208bc15482d711be23749b788a724d6491c094825f04c24934887837f093a511c05090b303065bea028c00301ce05940288011000a0574038919323824454214813f0552611a038c07d05ee0ec42f2831d045e13cc49a89692c4601c218ed175232203b487442f785da08bc17b91bf136a43da17bc4d52c46237c4b488a724d624d4a8a812922210bb68c789b521d10576001815c82cb09cc4cb405180a20044073869709920e540028003091e01d40b085f522e2353c0b2920b029a47020b2d17109e624d44b48071029a4722038d175045e0792028c00300a201c2073c011000652cc073816518ca471c00282ed022309d408842eda0d626d485a416581ce52cc008800300a2059485991b1221e453cc67829b80665f7a0b2c003296605760288011000a428c088c0332f1103b609f920f2e61039ea5980110006039c0b191c7052a31940018005091e428c13a8d1b02964722073d4b3000601448e38071800602f426a90a300660bd44d584c50a9605942e088ac80bf526c3cc405184ea5fda008cf57002100968d8842122fe477c8ea9101055203b200fc4cf0aae13ecba34011804a0044ac68051003e3194852807123b1007e00880510e9a0094ac6801f0a3646c485291d92202477c8bf88ed0066050c215822f26c6022200fc01100a20b34639801e80a3039c01280112b1a42948ec805f00a201c69e1917e80a356348ec91df0efa47542ec8fb71f761bf4055829509625a3408482bd250a0914088827500a217cc72d405f804a42940198fb723aa3eec07380112b1a01c48eb805f22fe0a04042888902ba5f94880405f8df602ac14a968d00be042412240e7804a0044ac680e7053646c48ec917f23aa23b41b491de8537013c85291b123aa477c0a785d90f7e584c447893f2dda0a6c88040e78022013c01291b105da42948bf91d52caa053c444888f127e0bdc880920f23ae119c15380e685ef4f3c8eb8d4927f10bb685291b123aa00cc0a7961311120a6c880920f0ed6475c11ec2a708cd041e26883cc804b0044083958d004a594c11e42e185525e9211ecc652d92088685490ab2112081e2e5822f017708f427940258022041c012874d2b1a02ec4768b34817723b4855909920d2422411780bb21520ec44088220817713540c7807b855253d2012c0110d4630bc083801f89ca1a5c37e95c50156013c01b810b02e2) (ReplayFast.packedGroup 6 0x58481d9039065e4042057c0190d4630bc06d813b015d036e03e84e50d2e1bf4ae284c9052e51acb7383a50d861d6c3f980cb28d237e4475800f01b6155c25b84fb2e81036e3ad84e52b8a510c3008ee725862544bf580f3026102be01886a3185e006403e84e50d2e1bf4ae284c9052e51acb7383a50d861d6c3f980cb0f6a02bc2ab84fb09f2045c9d886370d0a0a9c15f8f8f0ce611ac06d4117803201f4264946b0d4630bc27286970dfa571414b96e7074a1b0c3ad87f301961ed405784d881b725dc5d440af8d2e57143518c2f0aa6510c97386010de20a9c26a803d013e225c44c893d110a49cc8f582d923c502161c9803d006209d45ef88911112223492588cb10e2221415382b505660214111830f015e0c32042c27500625424102806106b6036c43c40198032000c8e3808500324292042c085003200449d882a7121e40da087cf2b2335021600c90a50032004481b8275003247640198085111a2214c5340e78006004481a40a383160524020409b885617445ea401980320044013d6532005008600380a2803330e400c80032145006661c80270d4630bc008869709ca1d34073864b27621be431b8f8f25861fec0788019004223bc2458509254e043c632809b213242a483484d10702045a087c2a70062000c34b86cb01620ffc4f389b31396083410a876d0c6226e44af82311a1a2ea2073c0e7004e30e4268874d006242ac11a98af20d1039e61c80270022039c12880b1057626e41d889e32121039e63286fd0d4630bc85590a9213208d407382730c165002078c6970df25714262838d07524cfc03640ed84ea1292073c3b10042006427286972b8a131435f87e70faa621439e851509324eb204dc4e50d2e1bf4ae293b10c6e0afc7c781dd0916203412397c30a2a4b9c34183ef0f09009e00880e72072026cc0a802681d3134498584ea804f026c073802715b2478401e944b2302139407491e30c6e3e3c40389bc81d31bf426a80332be626ac4968931277209a41459247110a4e9ca7e82a704464ec4186916708924712073c5d70476026e04d90a681a75c94279409b804e039c04d8ad9007a03a407686f901a503b684990d90bba072a074c6fb01a5039e01386fd0136034e34b84d5007a2b6485593b301730a9c7a9409b8022400a032c4d5248e24946f495d880bf1efc212405183b6570a013c0032146000c17a4015831e1714a90401180a200543a6801100fa0ec40138035308246c4a59917f23ae14a48804011804e0144ac6805f0022476202fc0ed00a200543a68027220204f4852401180a2005402f83b101da5634008806518ca02cc0d8822f13720aa497e89c280cb014400a80ed0e9a009c8d89101214a09d414d405f80a200543a6802700be319488090a523ae45fc907828127b1017e02880150e9a009c8d89101214a0bdc8eb401581da009c028958d0d2e005403e84c929664e648bf91d923aa14e4117805f2202234c0a0958d23b208bc13f842900ca475c2ed81552c7608f48ef40658282061426f85c900ca5c6202fd4b322fe132413083b52362475c0a6827f0852062c2e481c529e2230a00ac02700a256348ec80ed004e01440088015214a44048ea8185006e052cac680332a822224447805f248e2294460893f23ae56e405c80070136176c15396ed2e16070c0e2846718921ed428080f9083a477c06983b32d2245fc37e8f3a802b01442728027214a4754076804f00665504448896900be475c00a917f050208bcb7c80e923bd0056013805123aa03b485280110bb6563437e8015052a09d4073860b2ef61b048ef85fb0fd20c8a073c0270d2e0144272827501da47540a5804f01ce058c93a86031a39005637e80270d2e014427291d501da4294019954100be475c2ed888f11822244465814b1f763edc02791b1051603c40739275002a182c193968b040a088ca54852081e3009c34b805109ca42948d8828b0dfa475407680332a82017c8eb85db111e230444888cb02963eec7db804f01ce49d41058327002b005439181f8802b1bf400a963301f2043c0e197c3030606ca02fc88f127e230444489250296062c26f805f2db103b601380112281019645f88bd114e491cadd402780a2009c03e80352966563400880650e9a61041d880f101da461488391b723d638ac09f85d3241e22f4b8840ed80fa0ec401a98410e9a03b4176910506660722076c07d076200d4c20874d2966460c8ba80ed21cd03c626a9147225644e48a2822f04fe054c03d4065804e0144ac6801101e201948f185df02523e5488341298bbe5634a599185099209841da91eb236e062c0a69345118224cc3c64065804e51bc0088051004e03c434b84c900fa4e6429c94b30252636c26a929d125e24d449688a712d2491c09781c9030a019409341c9843643d2097c3d7230104a601394b30022014407884c90d2e01f49cc803509ca013c26483b50bea45c42798935125a25a49238925025246d410d91828253135429c807d0d2e062caec8597054e1feca7386fb0dee0ef422e8daf025e0f52078d58d228e51bca5980f1228644ac89c827f045e4ba449a896905b605541538467229903c607890df2286636c197914481e31324a5983b5228644ac156914480cb001ca8b402789aa0144013874d2b1a019407882d7076207248838185027a))))) (q (q (q (ReplayFast.packedGroup 6 0x64a3780150022006400e801f0586094434b968700fa0ec4264946b2362009480a904b204a063c16f93511afa0aa46ef92fb082e02b4ba34025802a004400c801d003e1a5cb43807d099251ac16f91b10586094424c812913c643aa00fc2cd18e606fa00ec01928de006400e8025003e1be427286970c6e4b0c03e84c928d61544060805f8686390a012c0152362006403e84c928d6139400e86f90d2e57149d882a7059a0a5ca0b8c7301ce185c30a94432202475c1398328803b0064a378019002a00741a7805f00d206cc0124069803201f4264946b00be004400e8039002a0b0c12884e509b201a40b6812f2b960092034d1d7034602d40a98c0080bf0d3c00e805f0032056c03e84c928d615542a880152362004416182510d2e00e406580bf12c204c437d86b900d213944fe8551039e0654a31850b26ce510c19d863d14ed01a60ab806907160d9c19c98c70a15017e0088e0b0031007600c946f00320b34639807d0992139414b8f23074a505ca35805302be12da00ac697002a006400e86f90a3e017c03e83b10022000c0369031209201ec811827f013607a4809409b802a006403e83b10a7901ee03e83b120921a5c37c851f099254ecc5d8297015e3c8a036c0150032017c0018c6913c645f200ec01928de017c0088003206a00440018019002a017c634825100fa0ec4018807b013608d4096806d003904b626a9191315e43a204dd1c1241a4454294919280f7006403a801480db000c8d7849304fe026c70e86fb23a5017e00c807d002a0ec43518c2f09921a5c272946b0a8e01ec37c805f2b8a0eb4036407b803251bc0ed801900fa1324a358697002a5a1c00886a3185e06fc0e582df04a20ec403d827f02aa08bc09686fb045e09fc81d809b2085076e00c801500220b1c0e5c1cb003201f434b80152d0e1a8c61781bf0762278c11a803130c2135472441cb803200544f18318837f01f4264946b09ca0ec434b86fd052e3c8cae297cb26da18f4c3c40c18182007a098c0bd0aa615540b6803909ca03ccb7d81cf2a3208a200ac01928de0052073c4c90d2e01f4273838d0a9a1be4ae2842e80bf139434b86f90c6e61e200ac01500be039a057c1a302a6404c81882732532610a02fc0150d4630bc00c8003015e014c0e580190d4630bc057805309921a5c03e84e7071a153429c835f076a0054001805f0df2571497398dd08b61f6c0df89e3026243a20dfc9e322e9017e00c86a3185e02bc02984c900fa0d7c1da80150022000c01881bf04a2124c02f917d045a09fc6e8405f84d20e3c4f1805e837f4704992917480a7132434b807d09ce0e341af86fd052e571402940af802a000c05781cb000606fc028917c8397278c8c7401d89aa464400e803d09e906fe4f19190815f000c00a91c90032132414b8f230f6a000c00a91af02be02bca8d8004815f13540a685df015e548c88941bd807a60c20afc019052e045a057d5911791017e8c790e90702051c1289193046a341460c808d1b99005600880af003213240af83b5003e005481784c9076a01f4a3585390d4630bc81c902100be06ce37d81b280bf09fc02f822f037a410a02fd01900be418a0afc011015e00640e5801f04a2005403e84c928d6139416f807b02be09fc0aa822f025a1bec82c81bf0be638046e98e29183a0e9c1fd412d9846375c702808d1a1e0e7c1cc83a71bea384c71a836b0259057e813900d02be40a203dd1b522ea403c18f84d5031e09ac03d401f80fa1324a3584e50d2e4ec437c801e839702bc00c86a3185e072c060c07d099251ac2a9855509ca1a5c37c86372b8a61e497380c131b9072e00a80af002240bc008902104fe006424c9039039641642f990431ca61efc77486b91dc9072e2728483043e01f4264946b0d4630bc34b86fb07fe18f4a2187db2b965fbc3b19352839317d44f78c5082ab416c0f4901881e748acb53838a81831f6c0799442802b004400c807d099251ac29c80af0182005437d86f902aa2b0a094c3811bfd032e01c84c90dd65ef404a4053819604a200ac0af0182005400c807d099251ac29c84e50d4630bc00886970366014c128849902aa38720d9c4e50d2e571403e84c928d615341af8467100e1bb47d1863d05821cf420587db10ce1d54c6e4155845a414c11a8337063e04c68c5805f828e0cb200ac0c1015e004400a86fb0df22b0c8298235066e0c7c0a3805e802b0304057801900fa1324a3584e500221a5c01c8015016a05b409798dd00a61362097c3a5037e155c05f87db09f25f8a00ac07d099251ac2728697002a014e9d8801f8c6e04bc10e83fe802b01f4264946b09ca1a5c12884d931ba0e9400f805307fe11fc60d9053046a0cdc00a801c803f139400f405f845a414c00e831f00be462a097c4e50c6e3e3c24587ab1bb504a636192cd2dcd030606086f90df60064057811704d22b648fb91b7230a135401e84fe822f00e40b086ea81b70d3428e97468183139434b95c5003201f4264946b0aa602bc3518c2f0182045c31e80da822f13941ff834d0cba5d1a060c01909ca1a5cae2807d099251ac05786a3185e637407980c1288503ce272863d0c1207dc1ff40c18eba030206dd4430ec61d849a940af8032004405786a3185e036c09d807d09ca1a5c37e95c509920a5ca3596e7074a1b0c3ad87f30196) (ReplayFast.packedGroup 6 0x740a9824d0ffa02042e8881d000601c489580b303b6028e0c593c880e313442e8801d0006097403884ef125a24dc49288c50ffa2074ad280a321ea525c20a980080e31344038913884bb1ff426285d1003a2074001829517da6002126c5d1000613448a58fdd09de60c40c58a690002052444991bb04d205f211cc5f924a1078e14a817c82a7174400e881d000617dc0f187fd1e0e2064a1188130ba21ff4783841b1b761dcc0338153043b1cc439080bd2f29078e00e800309a2452c8f395cf0316052c53441e186ea47ba04dc00d22f900fe0a88f07083a4b744688f3a803b026c8eb809b003a078410e81e30ffa0adc40e800328de46c421582392d6200fc76f42399d225d3473c421d83c2026c00e8003233e000c26f84c928de46c4215827f27f6413c01e822d1f4907860f087fd09ba07ac0f141ff9f2e49ec6fd41eb856202fe34980bf24bd078e00e809b22fd078604d801d0006467c861800302ab59544449247112249c414084df0552097ca3280a106fe1304890409b82aa000c04d8d8323dd077e1628c4282ab00748c1809b82aa077c00e809b02aa51bc0e5c1cb22e9077e26885d107a5072e34982b706120db20dbc36d22e9055604d801d02aa000c44381b7110e1344820803d045a13d20dbc5d1205a54840c1818f225243ca0aac09b003a000c8c484d123ce573c496924702aa46ec2d7833c82ab3db405289932081026e00e8003013605548c1826b1cd213c20aad1ab21a604a62f1929e8137007400185d109a204a41e9809a82a33c1cba68ed68137000c00e809b025213140a887fd09a2174440e84ef125a2494ad2906702aa5c7474981d718e1055678392dd2d090546001801d02521ff4268810e825317448c4929f215d0306493964c81370074001809b2c5a13bc497936f0182460cb2a90a88183026c001801d015e58b4277893512e6007400185af0d264e4a057d189215e118c8f3401da84e04a48528129000600740578f43018205440558249021605c4183936127ba07b410e81b682a342bc0579099200604be01e82ce818342a485787fd098a207485580c10efa3c74b45928525023ac471b81ff1e2504a609791d7000604a48ee412f80060074057812f006617447aa412fa36a47bc1458f97112249c49ed40c1b16a204c96e95de815f20743f696db02ee0a5422496e9316a513478d4069a0822b648fa401d80d200740608003217e430c3fe80ae803b030400e91d682531ff426e810f8d260adca2980bfacb61b62057c0ab015e31c200ec0c123aa007405f91b0818301a400180c1015e42a40559665215d03060348003003a02bc06091ef09a6026c8f0815104b903060559665018102be055881d2e9a204c96e96b127ba1c84057932d062503068f391bb017f3e5c93b8468803b01a440e97dd003901b62708693056e09cc9f3406980da000c034406d800658b404d84ef125a491c0369003313a42ba036c003013658b4b414069a14a40dca1c91dc803b0074034844900064b7414d406988920a5400e800305750076a378003003a0304057974d025d007606082bf00060b1400e974d03d602fc04d82ad056e3a3c11c8e90803b000c15f80691e36206420d8813068e0ce439896cb0c8a093c36081cb0a420074085824c803b07841ef8f3b00da026c00e81ff021d030678b8003057e077c06085f302590306162809b055a0adc747882f02a901a615f80030162094406080af2e9a04a40348bfd20a631bc0f1856518b5030612880b10006077c16080c118de078c6118c5b07b2414c2b28bfc858302c43608755188a030215fc003052a112436096cb10264a0478d4015802a0afc41888291e390afe00a8edf104a3b6a15dd2af2fd24b82156d2150b8e486a14dc9130be600520f1cc6f18e2207c4108c6d186a31820efc81910260ce4390878a8253077c0f1812880f71ebc03d423d859a0c0a118c277066105f6b68817c845309dc1bb41dd89c6077210dc4c706a1085626e86da841b134c4b7420584e23d720bec17d1eb107e6001984c83ef20749b541e984ee1ab202cc4d500b1076e0598c60839f426c87b8145237d072e7888ed9105a3c3a0dfc5cb2305055e04381432219055673d88211cf90046008815502ae4aac8ad41b382a645140c29104817f3c0c05f8f0482bf3b5c72c82d51c490046008921722c5055e2ea85c722b105562f48ef10ba24592098d8e10ba65c9a094c12918c104be6368c71103e31ba096cf071e0a208c76b412998e2208463740f1874646c2073c86f06aa219a060cc4f06ae31ba05fc81f1e0d02be6378c6d105a313a056ceb51d420e8476e409b8bba17448f0407ba4565a9c94a406d9d5e12ec7534069984e30a4612405f8eee5b7a029c42b1dad00967d182c10de5007e20d84170de5007685e8507217d006640385ef10d900567838f03104e3b5a008d22306f9000e00c946f0006007400a801100a64632008c0152362000c00e8273003201f400883b124021324a9d82971e4662ec0a99299221e068cc214011803251bc001801d002a00448228025003d014e00e8015000600444f19044804b006414b8117003a0054001910f236209cc1c08fe50032132414b8f2300a6509c94c92010346054c6c3401f93c6463200ec01900fa1a5c272801d003e009437c86371f1e4b0c02f80f0804b)) (q (ReplayFast.packedGroup 6 0xfac064837103e21e3c0d5909f069a4bea0c7c18f221907ae0a880b1016e014411e829d0b9608820a8c0b100a201c426381e10a9605441799043050616920a8c0b103c202dc2688151208646f401e8287040d0546028821d00e102c6028807103c202dc8ef903704ba4404af881eb113101c60f08151016201c483c934f200501c60f080b100e10a6e5d29756816305440f08051016e02c426884751f1242c2110cc371cb217c40eb82e5221901062d7804083c307841104299800a46bc09f90fe8503068c0d98c10844302dc140914103160a0c14c82212b1a52248ee4221850645040c584df0442476214cd909238d0a0605b84df00a2221c7c490a484f34e8c66a424d8ba60932131c29f24660fb212fc5cb1cb10976263854b05e6087212cc4d7124508760ba84c70be2152ca33420793264c6c2018897073660aa0a9c5f1271e054c9b041a588c20a9472e418f831e0872028c0b7034a476c8f2820700a240fa103d1db001a473c8f285c5040e47ccac691f909e624b4923926900125282126c08b09e5069605b81db03490196344806484131394ba041a5834a40dc9fe80b68377068c60141a5841202dc14181a5228206ecc8491c72b1a1c348ee41bba3aa45042e491d908c2183c2fa8efa834b475405281a5009e4cac29d91d908c2183c5de84df0375069614191d50a76471c23284d7034908e62e1853b006a042c48e9867030655bc88041bb8376476207ac48d0f8e5964a5480f4843b421c9af4215801a428a108c4fb09fa04da104c1e102a3054405b4205838e47620a8c151214907ae44295c283c721b4a12841b03e1078605b81db8b9630ea02ac22f0c1e0822015c0550055038e2f887e501c5072e6eb8e4105a6393a0e3c60f2bcd06ee30794c481e30f9c07841a58d220aa49f34153809a012c222415189be3e22096c60f23d5043e0c2971081bf13547c440b7816e460a061c10b1bc902de8f68a8323ad02ce158977280e30a2403840ad85121a2c15884e112d611ec9348bb32452530cb3886d7042218bc02284072839028e02194ad0ad901c605b829f186d014e938896905121a4401f82a92f02098a020c2c51c8100fe99d82a929810056117860f0409004640e801d007e0054029807122b6466421980110082117403a80032436446c8da82ab0702028a008d15b002202b2038c0b3002a207400e805300e217a406140718166014c00a801d103a17dc2f4881d00e1028e75a967f1cf1014e00a803f003a000c029921b22b642fc8cc8433055609bc1b992b080a700fc00a8003215207848c14015802a31a401f91d7002a00fc00e881d00a602cc11c91b5085a17a48549197126e231406f4053807e00748a28053236a10b42f490a9232e24dc46281b32ded014e01f8015052a3f140be4015807e007440e8003002217dc00a82970166014c90881172966412c001921b2daa446c0a0946f236a1efc2b5893b09c22f02029c297022e52cca378039236a52c421680531dae0bc4c564053a24e548c82e4015807e475c059801d103a17dc008803f002a46d42168ed72152318417e82791cb10056001803f003a207400885f7014602cc8f7829500a6043c0b18d65218e1fec40e85f7002239645d284d3232e3184496801505e23a0c368825911ee3b1c2ae83c51e09043e00e881d002217dc14a82751cb1005640e8ed7025a00540dd930119b902ce00e803f2289028e00e803f228a475c1ed91e080832074051403f8166010401f801d000620742fc810e81bf5d6cb7b40b3903a00742fc803f008220742ea80b3000647743fe80df236210b40a840df9f76078a059c041007e02cc8d8842d003a20742fb85d50006037c8ee40b3807e010400e881d0bee02cc001810f8baa20748bf91dd0866037e3fe81508167007440e85f70082175401f8003052a014c3fe91dc80a720740a88f07083a4b74b588f3b01be0c32020c03f003a000c8b087fd09ba0104897800303d64582020c01d007e000c8b087fd008252cc80f803d0006458434998b68083000c8b087fd09ba41f4001810f22c100fe01f805300820b342e8801d103a02cc061c5f9049a0692059c03f00a6010416685d1003a2074056c5f700e351bc0d2405380a61ff400e803f0ba2207400185f900e1025e49a892d12e6249410a4071903a0ac4c4f4053803a010401f8003059a174440e80530146117489e842b059a0b141548e7880a7000c166881d0bee51bc22e80532279010600e803f059a174440e85f903b500fe00e807102a6010404b803e814717e412640978146131440e800304ba025c3fe917508ba0ef476f8819284662d496e83390d7e538c05640a3800644dc04b81ca807f207400190970ffa00fc83b80b3014501060a98c6902a601c400e881d000601043fe85f9007d02b621680ac807f174440e803e808313442e8908509de60c40c58937007a2314805821d214210b402081c7027604fc07c80c320ea00dc79080bd278d025e04b817f053263b405a425da26e174440e818b2a4240b401a984122ea11741de810d02f6068c879813f19e909362628800843b3d6c0f1415380e2007440e80030bee054a0d2c45d077a3b5a0a9c5d100ce20740a987fd1e0e1dcc40c94231026106c6dd821d0365054e26890af23ce452c8c4818b296641049d7889b11820694a3791ba80e3) (q (ReplayFast.packedGroup 6 0x514227406580a60164011815501c642b42f7844d2f3a055c085816f03e2066c192819909c653bc03287e5279a47ccc3a91f880cb17bcbce810b03e2066c192818301ea0064032922481c7037c2f7844d2f3a042c0b781f1042a066c192819909c653bc0278037214e1f94af580e3279a21ac28292930f1e16c403b833b09164b040e390aa82ab008c02c805302aa156408585ef02de11340f8819b2f3a0c9401b8157009e138c07a886f10da1f7c2d886dd090a0f8403785d702bd055e00691ce82ab15642658023021617bc02c816f089a07c40cd81992f3a0c9401b805302aa085402784e301ea21bc436801907761f4c3ef85b10dba1214245832b07c201bc9a58353156618fc1fa41558ab2008c08585ef00b205bc22681f103365e7419280370512055402784e301ea21bc43680190fbe16c436e848509160f84037934b0395055602980230bde01640b7800d15de43fc0a285d71ac9016602c91fb00a6016400691bd050e05540c090ba82ab01648de828700a6008c5778b5102ad016602c80230bde050e0858beb18c214dc296853318aa31b462e8c5b263a11f49b0405980a6016454191b880b3014c0118155215a2bbc1429109028601620aac02300a60a1c0aa815903030a9472b848d2bc206920acc15916a24b4a0acc28715de0a9472b806f091a441c23081c682ab0a1c0298155001a008c99881811e8a42d42768159125e24d449690b906f210020c0c02300a62bbc00690ff2662050c227415580a6008c2f782a503020f0c0aa4181850605562eb8e58820f17bc052810b02da07d4226810680a7014c7ab91df004617bc02980a5010e014c083c0a5006a5de2029c05322fd03a624687c701d25962029c053214903d62718037021607c40cc94ef2d2203443ab86dc81d7151424b40e98a32145431a863b088a06bc101405380a602de001837b23b902b600191dc80a7014c8bf40a38f86119429f94f711ee246449d80a280a7014c8524087889a0432029d1df00a6021c1bd921e810f008c029808723ba25ac23d860b044600dc0858de50409021e05b80e92362113414485ef010e04ec05687e510d61fec0859699030603d42708bb312e6566a056d215020e47fa043c44d051217bc04380ad020e4c2490a81830a8a02c4af581772d3203ac2db40e981d2050c577910081d30a2404380299112491c01440ad9112491c448897312d202b205bc0b7089a17bc074814515de4484083910e81d317bc1448087089a03a407a4029a3ba00a48e340ada40e3f8c7f380ac816f46c40a78289016e021a029d1db02aa008c029844d279a1f948ea4053a362008c9e7805311224b4c880405380a646c20acc037030105560118155089a4f343da803f23b5055601193cf09ce46c41428155223e0a8403d8e4a82ab46c43e1803e821b042cb21410785621a2c024922917e2225c3fd83791e4a21aa05bc0b701eb487c597920681d322444b985bd2b7e1ed443587fb176502de4449247112216f4b9f92292409008e0118f57016e422405b8023000603a485890af215203162e584f305625f3c4968009248e5194834846d018903a685280b7804602dc07a84c5020e462c2f887e12d0a000c0df962d23064624c3090e709d65e942a0892f174a248436880e881eb02dc08380f5230646047c3800d22fa00dc0858de5048600cc086985b21cd04360858037021903d60839183020e462c05b8023000646048c49825125a5f9401b810b01ea439a083c0230006041c1bd91ee820f041c05b410da7fe5f440ca8193284103d69ff8159287e02f4be894632d225b945ca81d503ae078a05bc02322fe0dec00181552435019615897a4805348a48bf4023804600a48c340518b961344ade402380ca00a48c080b700a2008c8bf912b021a439c2a084d119aa60c449780092991019605b8029004603d42ac85f50a7645fc2e2912b05364624272818b0b8a14ec9749831125a002403295b682a3026c8bf40f58a76026c89794cd2319032626f85c90a764d74064893b0d16624a064c18b0a764d740a6893b1286491c4929893118a51fc0c480a10b2e1a3c0e280472b1e10142134023816e00a4028917f004603248c081bf20421344275892d248e57c450e975b21cd032681095cf125e24b4935924702da00e4af88a1d21ce060caa396fb09560dfc19f8098804702dc014805122fe134444380c902e651b4253802301ea05448d185cb2b79054626885c5029356f48c24023a30213448be86910092008a064c09b110e46048ba80c90292123409a41498f864614307975f2b9d04d6052816d021604d2064c0a504d24f92028c029211202dc028802922fd02c625384b305e5014613e8f4e805302dc028802923f602c40a4914923b600348e784d1019209ac0c582a9291253d48fc8071845e01c20a4c88717f640fa064d34f207d02c68ed80b1229209e485640b181621f942f88177089a21ac13191db2252060c17040b1a3b642b48dc9631016245240a48745010d02c62f8963123b60a8412f4071ab1a47ca014c05103c201c410780b1016e1344028807102a207ac0c7839302ea06b426380810ab242542f882f32bd61f9422680e30a92151cc66886b0eae1cf406485af058a5574a118e8f1a5a39cc6ca879700510326af58757098e0bcc2a4844d0fca17c40ba88090722) (ReplayFast.packedGroup 6 0x461c012806f2b1a46248bf981b211101be0118150804b008c012917f2112461401a888709aa460403683631a2e461a036c023004a42244439181014a00d48ba803f00061324c2c9189012a439c134853f093e01b201fc02322fe0094844888723021354c0f91751a0e461a012c0232ca645fa011c023110e007403780250572221c154803f21565634857869300e6084a01fc2a9045e08a408a805b000642ba012c01d004600fc03b85af09aa0094038870504de0dec53a91fd09de07fc2e891bb2d9247ba038c37b14de47d2012c01d00de008c443803f00ee1c4414f871300e2009203bc00301be016a01fc06f007e3cac039c223005101c62f8848d02ee02c4af5844d0fca1f1cb2c84f72bde0fc433186350eca4a94434406f8046221c037801d00e2003426a8f8906f6016c00191d080e323f48e3406f842a429201fd3c323b100962468029004a199c0314025891a013c01b810b02e2205c01493c70cce10f4bd54023804a3d5c0128023014a00d400e803f091a2fbc33380712cb100fe01f8024804700947ab801d0046016c00683212391013600691c8808b00348e54025804a429c026837b23cd0096011800d003a011485184d5009a42bc158806f004a1c1424690b10bba556c49a809712e642a427185832cb1009600e8023008a013403790af09aa009406292e9215262044978009215e2bbc21c406fa15e0ac426a800d214642b4388848d00ca42a427196590bae18941f984ee80cb1354ae7853b1e5a24b2026c023008a000c54190ac807705bc01d404b8ba201ba01dc10b006e013c01d4045a7e2008a01dc029091a199cb2c97ab09c6145c21e8c07019d008e0118f570046007402291db1f76029401a8105021605b4b2e80910076013c026804b04d2471c26d807300ca61bc34882a903065012039c16d006a042c052965d0036033c12b94632dca013c8e391db23aa46c409a823924a61f0c33c91d715de44040a38d5f191614bc6bc4071894e51b47a38094808b008c01fc01d0e2200940528035251e042c0b684a7095612b4048829d008a1134043986f021a2f64425803f091e013c9b082ef29a6093a01fc07300f201341274023a14a02dc8ea8023007e476a031c4e32cb100a601b80c2804b1c5c0018714804700748ef80230dfe47741bd90a4804747649e190a4803b00a401280030046007403185ed22fe0b1403b4063804a3d5c01490890052008c40e8025003a018cc8580032312460426980332c22051433a4063a2fe00a60128003004600740148063058a01c203bc5af0bc63a0a038c5ed0bc60aa47414063804a3d5c0118029004a000c05781290182429a014c0251eae00a4011802500c601c400e84e3091a596431284e11b1101c685282b114de4762031c0ad004900a6014809b22fe00a60128003005202941628c3e805300a400693f1214500a6031802500064294014965480c73d5c012405383b2259c251806309d1010e3be860f1e1d00960389187008624bc011802500a601c444391ad2301010e011802500a601c444391810bba4a841bc80432c6e09a494d4043927a46048ba80e3008619d2038c023004a020c029888723ca029426a800d2ab6473c49a807712d201c40f240e3903a244c2f980e281070094041802281c720740fb87f51e09020e2f18c3a80ef16bc0ef405380a6461c0128053307a4222029c053004a008c09490ac80a7008c01280770bc63cf414180530106428cac684d5215e13bc15882552e7a1b5449a4083801a0092029c81d21561184af0805280ef037c012406f812e13ba023c5e30efa605c8774025a2fe00948ed4045afa20f1ca4a4025804a221c8ea8023007f1eec01f4025a3b64294011803f0f761ed41448047103a00dc085816f23aa0114880837b05523e2459791dd099a137c8e391d72b1a17b4bc28a61102247645c384ad004a1df46ba8e8d101a3c0cb56882f1da20464ad440538efa071c9428f0e808f008c8d887bd007d011640e8aef292e5f441c4944d05d604e478d40418fea5c6c3f740238046010402980a5110e462c94784c923d20c848fd402380823d5c01181070083010402290b10006462c1bd91fc808b011402980410006008c84485ef008e5b242a2946122ea04ec1ac4047a312134c57795cd125e46042eb90e7174a04aa022c02300a601043518c2f000601dc07180830bde06b40858aef215e42ac83480eb1e7a3d0402b90a72ace62042eb892d008e01146308ee519ba491c03794c31c4a063411b81030669038e02784e300be17bc0744083a7e2014a03bc053001a428c029800d004617bc02086a3185e000c0858aef00ee0164158956731025e944978a750002060c9b782850b72020c09d8f3101c607c203bc023021600dc02985ef0006123cae6892d248e016493482b1007639fc03b88e926921064ac440e3889a073a02cc00d23a1010601180592316014c0718041021617bc0b7844d03e2060c8c087e5279a16bcbd240418ab2042c2f7816f089a07c40cd979d1f0600dc04d80f510de00643ef86dd07c225ec02040e380b2461c011805900a642248ba8aef09aa439c4e792d280cb111c21f835280b30164029802300ca021c0718a83244e17b40a140e380a6008c02c8065010e47ec0438aef01c5021e2f7808680cb014c0328a8323f5038e85884d5221a)))) (q (q (ReplayFast.packedGroup 6 0x5c02381d0804f1a44016400b804e002c81040278016030c0134047898e01f41ce869d09ca05d4ac585ed14c2074c00b8515042d009e005987d2311002e023800b018e000c81f903d08121354a7f400b808e009c005903918e6031c001800d013e40d2063c047001640e40139041018e0b1c81f40c79be240742f29629125e49acc504027808e009a058c185291102862f280c481370adc34584d52ace55d4497892d24d6491cc1082670242028203bc09b2b99011e00580470162000c03b8157007201340fe8be7000a003403a91af09aa00f407090fe80ef02c40018047001631cc03b821b23ca135407191f32a3645240da80c680ef002c02380b100ee03a4263951b2a9e037a074c04718e6002c058807701c7000c04fc6370e02131c272807d251600e40bd955103fa0be417393b304561bbc25e869f0a065f54aaa8437108207ea03bc07722861354afe892d248e4ebca558cc90306440caa491e080ef00f426a951b00ee09a456c91e3164e0a9cb95809e81c3545c358889681bf2bec8a340b1808e002c05880df007205ec0fe8df9237204bc8fc40df8436479414b84d528de546c08b98db22862a3c88180ff019f0614a4294aa8163037c263951b007a553c015c02b229501de01c80a927c5017614697fe808f30e402e804680d3069c4d54047819e011c03b802f0161011e02380e100d1011e00580df019e0384639804723f21c1c26a802f01c647f42f8812281c7178ca9a40e1a872033a06fd87d23cd037654984f2819f61f485740c98e1617ac22182028183508c25787e307d9002e00580c12041031608f84f2805b14fc13d802c8183002c06080c38006461c7c28f8101b9030600584d5007a4ba44969247092902e62a884e7072d012e0a6804b019102de935836c80e3491c03840af851a4e42038c18b00e2004a056d7e10431026e1c1892e812f1a2c15b827727ce0024a02409382c602f40394087ab9e24b492382b72cf6528203cd6cd06d901c6a9795d880df09dc56a406d819e608c089845080971eec212404789aa29c2016c0ad07d1003e3df842d008d002e037800f0096002c2698071202200b481f820100da40ba038c2b701521b2c0ad9469207e08c411487b50f761f0c81e9043205e5b8c385829307da0c4418a838504820b2a005d01d09a61a4c038853f030a05043ce8897114e53dc005812680e34074038903f1c164042039c2b70d2615446f7813703060dfcc24879c80e30adc34985df2c525e844da892f125a40bc808926b248e004c0b3879d2076060cb8f87a480db14fc349974904e649c424f88f8809701e4007402b84ee0732007c06f001e410400184d5207e012c0159011005b020cc1b902e805731cc037800f2082012c001903f00fa056c016902f0f8601b41df903d0e0200e4a8d80bd094e12ac2569639026e48ac3768fa30c6e52a4015406d83d20dfcc69951a805b02a4001903f1e521124b208293013600b481e95130452088c185404b800640fc26a901d0096061c817404b801a40d4001903f09aa0a4c348827707fa410c381804b0c6e1e34497892d24d6004cb8b806d2075012e81e8461077e3972009c53b3125003e0378087001e01c426a80132216020cc1b91ba802702a40ad801323761f0c01c951b15de02f425591ef269a51d429d8183016d004e0ad80a92c820a4c009956d263212ac13b91ef026626fc29d81832992225c50e400f80de021c054803118e6000c007805b001a473c27280730096442404191b900f6051c1c0816d17e9012e001809323da4ba42e2892d2a7a491c07c803900962872039c00300e5003e037808718e6135400680af001e02e404b803d2a362c9c153879081731c0401e84d50152112414980b90621003e006800f0e0200f426a80a90d2209dc01c951b017a4d3425384ab095a060ca4a988b2809003e0ad96410526026c007956d1f66129c02f409382b61c0405484e7032e15445ac8def0f4a026c009922b012616fc25686ed0c6e03ba057cad9015d02de50e89f504b502be7e58fc701b9026e0ad870101521124149956d062a04242559796810f00c403780af0162000c04d8086816355348a540afaa9e0b42056c3813155026e0019149013607ba04ed22b0dd9026e2a898971559025e8d7808db06e43fa043d1ed037a4522041c0a92f6101c6a1391f880df01bc801807900de400c857805d80060172037c07100de40bc0a79613112249c4041836d2081020e0a79613111e24fc44892710b7a00cc1458003207e1f0c16c903b08be003482190350d225c5c1e582a7207a18dc22b406f80de01c4041800306ba46ea041d8a506ba46e2038c07101064104042c03330e65112041c003314a40fa038c06f00e101e6a1b982480ef134c076407395b247ca038ccd100e2000c14a8fdb1fae452c22489a123ea1c1c01e84d50726021413a8acb17be492c1fb8889111a0a9c1599247110a0c3404e822300c20d840704071834e62345ef406f89a63132036c2a708ad014e0a680528097060cab7403f9c7e349c0468c3c8077138c2469659009e0572012c14d0b92062c37198b880470a9c31281f8803b0094011917f007e01b4006917d091a0074382918b0006462426a803b2d92460c2d7804a807f009400e803f00de12340388035014a05cc5f796090cce129cb2c40718046) (q (ReplayFast.packedGroup 6 0x2c8c380a70046452402d802b136a44241fc91b9029a05845fe402b8012002c8c380a7075d008e004800b006a461c053802315be055a011c0090016008c8c3804f00b63f54617802b23f2139401a824b2c82029ca8d810b02da4d84256830703da4f1c11f801f29c100ae004800b230e00d4b2091b9110e479403c9824804700248c380b30015004e4048244801360f402280510096002401185d31876008c66a892d00264602011c00b003a0014ac68023229601948a1402380160074895400980960114028800d0012174c0c58cd5125a491caec800b0b5e563461d917c8013002c022801d00a20014ac6914b00160144022801d000a563404a802331de09a402584d500160074895802b001202fa011c05100460254022804d0095014e0c5879c809b0c0c005804d2b1a135402985d309de002cac6818b125a491c2d795d880a71354005801d225603d48a5404d89aa002c00e8035000a174c0c5811f09de0034029893722fa01344629719268a43fc09d854b01b259aa025c023008a0254028804b09aa002c00e8fc123064514141800d2396563424691ef04aa0ac4033973d0c4a1ed4b2c84a70966026c8f082af04a6545204dc17f2d4630ea025c023008a46d4005801d23064514181809a808b025402880230016029c01a8adf09aa011405081ad031600347d68fb10d2209dc05791c9009646bc14983f9037502be00681ad0016029c01a81fd2c7a0a6406440a18016029c01a8adf000a002c01a9641110e029c56f9855239206a48d740458016029c01a8adf0089025602880232152025483c85d3001608540c5958d0f5242ba04ac00b003a0924c2a802921450176bcd936080b3013c9b04051804601640284055918e015202cc1db00160b3400e9145014247aa028c02300160164028805d015e00740988094815f017405785f50016029c4f784d508c2317c7c58481025a002c05384ef125e24f49ae810c815f002c02e8035009e092c00580352c82135405791b723c60a34b128107220d02be26a95bd0bae172c8f0405d80ba06fc04ac4d502910176263800b110e00d4053963d012a11840d181b3181e12042f28c0d0bf20a0417482fb0e0621746028c0118ee194c6094051804642a402890aa80b3008c02c80af00ba002c053848f0392002c05780b3806a123cb208134815f460c254917c80bb24ac00540598986428a029c5df00a5008e02e8059004602bc2eb8c3b0016175c006917d009e138cac6848d090e46243129629126a25cc30e40af801600748c08a8b001a472402784e32b1a123424391e70c4a58a4b6280b28047017402c80230bae0314541918480a71f0c0294023801600748f1914323023e2c141822f15164a74bff892f126a479c1bc896910ee008c070408d814e00d40cb811301de4d3202ec05d015e03e400580a7006a2b7c00680e5000a0234bd891ae811b003400584d5014e0e4c3e1814d08220232072c2e30bae13cc00580352c82029c56f91af08ca1354497892d122e57d428480e5022700d4b20989a81f3002c02e80a7006a02bc56f8059009902be02e805901f2044c00580a7015e043608697b1236d02be2eb800b014e0e4c3e180af228e13540a698370822441a057cb5d0f860de40574113801600d4b2080f908c2029c17191b70bae183c62f85ef0fea46f43dd8c6a81f33e2c26a811b09d90176006800b00b2429c85184d509c6175c02e958d091a42bcb2c868b2c52189407c405d80b2429c2eb84d500b9041638f872b0c4254aa04fc2cd142a00dc0894059822a016404f800d09aa2a0c005917d22565634c099184813f002c495809e819300348d7810521fd027e02c811500160854ac684d515260176ade90aa80b3045402c809f00b9026e15493550136237204fc09f2296305c8c4409f80165d14c7782690a8a16bc6c1800d22fa138c9ed948924d6027a033c4d3056202cc4ba897311ca227c49a82dd298606e427740598016016402e803503f90176857811500ba0854271800b091a59643128a932c5224d44b982b72ee5017608a8a932bc2069cbff4059801624ac8578059022a002c02784e300be019c549909900ba58a4146848d0f8e24bcb2c851906f218ecb9e97b50f6a0324858405d9526578402e9098813749e49d2405980160164053821480b3002c10a963d0136016208fc00d235d026e006809b21fd046608c801c822b002c00e81150233013c271805f01ad0456005801d110e00347a480d6803309249c384552f7617bcbce8019057a1e1c54340138d22004a089c0ab089261bc0b7810b03365a9400d84b8821b047c97441078216142a082c4d5000d040e05592d881f34f2c49a40f5aba224d44968973248e48d2011c65505b61a2401140ed8ebe0d92070c2832479002e0058a8301da038481f40eb845e03aa076c0e10006002c6c1904081d709ac08a40e984fe44e2071c01b087a4eb41048498817f0aacbb480bf0b1e5222070cbf90015030614a80c10fc61c240b2977a800f0e040c2841f112e545c003937704c902462a284e7069617ac10b890b0e06201c28c851503424d1c04840df925e49ac40d9550818f131c03e85450187011c1c6408f811e348204fc18304190246206886a808f05ec1a09550805b00e40b08961012212ac06c4017898e05d4530958b0bda151403e84e7167e) (ReplayFast.packedGroup 6 0x34cc0c88d724e222a444e807500aa21fc0c2813f00410146495804d89c2030c1418d8932121894a4480a103161234031809e809703bc0d6804b04a2038424c81c0809703bc07880353082131c03e81ad0d96034c025805300a2036413f82b100f201340238075001e01cc16281a31c5604fc00440798c36014a025c035308203ac06984c700fa3e0c06080b7112e2464250804b008e01d40078055056e519403c40f181de002c0618001015d03be634892b0932118401c928b2aa205ec0fe830101a601d40058d5301de04fc03440ef89323baa074c27709323952072c693000d004615b92673141001e09f8006800308bc141801100020c5a008c22f05620a0c008402180420492014c0312c9251c2006c02b012a0034014803b017e2254263951b0185001600280f081c3001416140df800a108206ec00531ed03660028ff081af00147b440d3800a46c2064c0052409031e0029218818b00148ce40c3800a45fa060c0051f1902fe0029036817700147da40b3800a3ee2057c00523b5028600291c6813f00148eb409b800a477a04ac0052281024e0028fb6811700147dd4087800a477203cc005233101de002912e80e7001488e4071800a4402034c005223d019e0028f6680cb001488d405b800a443a02ac00521d5014e002919a80a300147f9404d800a480a025c005231901160029024807700148524029803a09240148005003a02ac12488871e963d3485981710216035c0a9830703da42fc86281830b3100ae00291d4801b00148ea8005001a41f48ae928b2aa209a4015901f016a0a5c8af860f059100ae002817b098e0f94075912e801b00340028887098e546c015919b112a4132015c887098e546caa88269005600f4939945711050036002800d211a007444a9004801b001427090c1001a401401e964924e50036055800c80570014075902480230b6c02a88de801f138c2a2838c801b001494590a4801700148ec400999de3612002d6530022003c015800d0022003c00284d50012000c00591e7215e26d4a8a8035221624d42388969237616bcb36400daca61354002800f0022003401580090006002c85791ef006a61040c591bb085209fc2d79678801b00ec9f8800c80770044007802b8012000c8c4400d800a003c008802b0a8a002c006804f09c6017c00484c50d4630bc0018051215d003600684d50012000c00590b9006a61042f284e9238624dc03a88c5021e445a015c5450012131400686a3185e000c8ca81b1212e3e6427180c2802301dc008800f000a360c26a80090016460484489b52a2a00d4873892f08e249ac0db4011810a003c00280110bca00ac06f84f2805706b484480dd011642a2008c011035a00ac02580dc805700243518c2f0016013c271805f018d004600684d50012002c851917d006a610415891af085209fcb3c818500ea43fa007c005001e0024001800b29660444857400f810a0024002800b2966003c3838215091a013c7a184d50d4630bc01d802b2162004427187c7090e145431282b7009a09a4139945d2132185ca2f96da807700140d68a93042a135400590a709de26d4496906900e200ec854402b80160024a598707042a12340278f430d4630bc02290a903165224134827302fa4262007c00b001252cc0d690ab005642c406e8053125a429c03889b5001e42a483480932131014e0058009296606b406e892d248e012c02990a8809724b4923892f24d61a4c15b836d0f3a099c84c8183030a0dfc834816b0f4900ae00580092966135401590a7136a5454834892f125a49ac03890a9017a01cc1b68163213100ae0058009296606b406e800b001252cc15b869309aa24bc49a892d24d625cc92393db0db21e7413487fb0306062c25a925d21510016b29802b0096001426a80090006452c8a18087228900160048067001600d4c20802b0096001402d8069091a013c26a800322964514895913901d2019431285292912122486f8183087a05a43fc406980f20024001800b2296450c8a2912b00d20ac41308f5f21bd01e6005803500126104034c0090006452c8a391452256172c11782b101d2034a033c02b009641e202dc02b0096002c00494b320f1012e0058009003a52cc8548003215e012c85380ab304a24bc49a926b12e61a4c15b836d27264264858844902de0302025c00b00120074a598003215e002c004801d296642a4ae8800b00120074a59892f24d61a4c15b836d27b6099c84c826906fe59da015c4d5001600ac02784e300961234243805b0c4a019600480030016452c83c94b31b1244aa02dc00b009e1234081801c809b00240018bf7215d012e015804b0099014603e80c2809b0024001800b229641e48a394b301d644aa025c04b0016002400e94b3009e138c02f804d013e4262026c00b00120074a5984d5214e56b4497926b00060db4857404b8232002a015c0050016002400e94b30429008e01a964080130024015800b004642b4166801d258e4522015c009005645242f28023047642b2022c4e3090e4dcc242402b8012008c85684d5006600ac8f285d700d100ae0048023215a00acc0a91ec805700248c3800b1faa035a011c4d50012002c01182cd003a452400691cf009e00ac8f9848d2b1a47e412691ed09c60f44243402b8012008c00582cd003a02ec8a440238012))) (q (ReplayFast.packedGroup 6 0xaf4be1976b0f0e006c09b9475063500360028001001a123c05f801d004604d2008c00502b651b405f400d800a000400480bf09ca056c00e9853014a15a401a804f095612b402f824b2c725f0c00685f303e60d4c320974701b61bdc1c48210801b1c0c9e980130de500260008005110e02fa003c01d00890006003803b000202bc6c980c28003001c01d80af000a00bc9c4888d110a222448b9247112249c413e80bb016600f40d6800114762c1408080fd001a5c5c112800b2b2e0a9c15a88fb11e6257c45c89110012028423284db29aa4edc9da8121032100261bf8701059a06b42378637276618c425e905f00e2037c1c0844902de10d46a58b55023a21c2003c005007e00ec05f80050116042c01b82cd0f3602ac003800b04921c049b0938700364e349f5831503ce0a8a003c0af04fa042c055864b0c1e001c015805d006609f404582cd0f3602ac11197fd106a232c3dd87c31122026c069808908aa61bc0a2939700e1001e057864b0c1e1184055810b02e25fcc04d80210efa3bb40218e5f091e0bec02c4005812a003c0018001010e001c00280bf007a03fc11688a100c1001e0028007015e5634c8480a0800f02bc0028015001500160618005001200e4aa881fd04d2034c03a80af00e2037c3488007030a04fcacb849b26810016061802b015e176c0028009014e004401697b100e2009c0694011814e176c00080872f62034c008800b0c1e1f0c01381e900e20dfc2a894948023029cbd880d309ce00d4380802700e202f42a8896102c25524a4a84ad0826067491580f31f46095cc1187288013002401d4005815e0024639800f0076007c01585db017e03fc00280a109b601440389549030628aa002c0bf0056176c00f8005004a05e424c80ff0116087c0088071030a050467b8c7d265e1142008c17900720a4c005808b2a9202f40368723252203a2002c01f0056176c05f80ff000a028426d9775002201c2002c7010072139c015808b0c6e012c012817905265ec404c84ad14462c9c37692c305e25f0c406832b000a0fc41c880410eba4d4a012c0d3029a1f0c013827b00e2154405c8161017a1044a3a808e803f00ac2ed80bf0bea027c26f9487199214ec0a6889701a60a4c03794c8802300c42a884db01fe139c92c8f7f1102060c48b93bb163e5bfa007c001010d0026057800f001200dc6398001010e030c0458461001600cc14795690c1e01ac4488889111e16f44659271248e2304008802b2e1e01c409e8185303a483c05088c90416027c2728233044e009404d87030122085c4858807095a1464997801f1f460d4a012c0b30176179cbf681c3038a1abc07d85b308464952008d569111e230444888cb1112002c307828f0186000404385590bb6052c9e882910f6a1eec3e080d301360044381844b00e2039c05e81632d2203349c580d48023052c4528033030a56740e2896d0415003e05780c3001200041248081010e563438080332ad20284a3e8889009201c4923807f017a493ca6a947f054e060c04f91291bde5bfc265816306be0a8cc60830c801b5e649b898a8801302bc05f80ff1495000602d8047010200240078001008e51bc06984290562176c012814d2c76027c03881172a9209a40c19488800302bc00680bf001e0044000804d0015003e00880c2801b00440068029001d0046042805b002200a601e84e10051016e006809480a305040674011801202fc1668c73001a1384365803700760254045807d2966029c2ed80af2f621a2c069814d0f86004402880a100925c24051809f00e21544aa48161017a067c0ce9475015a0adc6984011a96602bc05397b101a61f0c146814d0d16002c230860f01ee2504038809f02c202f42a894751add0026004802a801b021402d80110076003401e801d00c9016e01f8011801a509c01d400d8022016c006809f015e02fc02ad3fd0185003602380af035a02040068011013e14ec05484e12a365ec425580d3306e0154c4b807080b7011c057801d035a02040068011013e14ec04580a7021605b418381ed03060152008c011008e016c05f803d00cb1384a1380cb04d252da008c011035a011c040800d00b6161405f80af27c2225c44e837912d225ccb9f827105621a2c5d986ab2ce20b74abd93372d5d004602d80bf007a019403380110189019e041804680cb034c0d680470102003427080af15de60dc03840638c1e00c411a883480b706b40238081001a00d405284e1003a5904a5980d3015e1a2c02d8adf011a02840388049028e028a02dc047006a0074b2080d3296602bc146868b0016183c5dd405589c2025a029c46504b10086941802080a3029c580404b86920772023c085007500462708010807f007405f402192f22e1c068400f912a01da004c00d007600240d6800f2516554405a829300e9003e0d6820f09c200e4aa881fd04d20a5c069800f01ca01a2007c4e10d16001c0384009809600d4263807d0d9624ac15b805100420024b358269007e034cc2086932912103c0c1818b01925c0c063848d09c60e1c00796590c6a1a8201fc39300e9002615b80210012034cc2080dd016201a2004c2b70d960b14263807d072609b42149551053a002403380d70d26522420780470316016c007806480130e4c0d68185027e00247d3803e8043138406298410d26) (q (ReplayFast.packedGroup 4 0x1457780150026001c006802a800f004c069800500020024003801502da2bbc273802b0f86030c038951b028e037c03198370016136c38080a100f6288c0084013800e278c009401581260bfa009c00100720014b2080c2801b034c03887c3050e00344b1933a800f001400382cd007d0036154978a800f0014000800701521e6c00484e70106005c069803915de05b4006870100f600ac3e180bf00e2037c00c814700231fd46a3400d81a600ac3e1800b01be183c0f4400980020024006801300360074069801500210076041800480371c0402b800502b637c400d809f005614ec34880530142139407186372a3612ac256809d026d006e0ad82cd0f3602a438082930892042418a956d094e12ac25696392b8a091a006c009001a004e02a809e801b003400d8001000a020c009400d8036002402b8001000a007402b8499001900760ad849908c2020c069800b0056183c3e18d511dde1fd422a8ed507320eac75c80ed1d45006e0048057093200040068015898e546c002400d88c209440708e1b0c1e002a004c00d001202fc002801d0002008c009c0d3002300ac04f807109be60da006c0090002001400884ab001a02fc0ad801d014a092401180350e02041406980130be6244c3fa8c630055004e3808249270e58e4b6784552f76) (ReplayFast.packedGroup 0 0x1e000c05780090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39327 : (runProg 6 (evenMask 217) (s39327,get4 s39327 0) p39327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 50] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s39327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3234,Z6719,(R u1 Z3 1)⟩,⟨(R u18 Z899 18),Z4055,(R Z7771 u104 104),(R u18 Z899 18)⟩,⟨(R u27 Z1566 27),(R Z4768 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z5356,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3351,Z6942,Z247⟩,⟨(R u18 Z1107 18),Z4228,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1811,Z4913,Z1811,Z1811⟩,⟨Z2694,Z5567,Z2694,Z2694⟩⟩,⟨⟨(R u44 Z585 44),Z3593,(R (R (R Z7354 u34 34) u98 98) u104 104),(R u44 Z585 44)⟩,⟨Z1243,(R Z4406 u56 56),Z1243,Z1243⟩,⟨Z2117,Z5071,Z2117,Z2117⟩,⟨Z2892,Z5844,Z2892,Z2892⟩⟩,⟨⟨Z721,Z3859,(R (R Z7646 u34 34) u98 98),Z721⟩,⟨(R u21 Z1455 21),(R Z4588 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,Z5205,Z2380,Z2380⟩,⟨Z3074,(R (R Z6453 u34 34) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3267,(R (R Z6819 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z985,(R Z4108 u56 56),Z7834,Z985⟩,⟨Z1615,(R Z4794 u8 8),Z1615,Z1615⟩,⟨(R (R Z2592 u82 82) u98 98),Z5390,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3433,Z6990,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1145 u85 85),Z4271,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1883 37),Z4939,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2748 u85 85),(R Z5604 u56 56),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z634,Z3661,(R Z7375 u104 104),Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4460,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z5100,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2931 121),Z5954,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z771 u71 71),Z3883,Z7673,(R Z771 u71 71)⟩,⟨Z1507,Z4652,Z1507,Z1507⟩,⟨Z2414,Z5245,Z2414,Z2414⟩,⟨(R u121 Z3132 121),(R (R Z6496 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3293,(R (R Z6846 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z1022,(R Z4150 u36 36),Z1022,Z1022⟩,⟨Z1640,(R Z4820 u8 8),Z1640,Z1640⟩,⟨Z2639,(R Z5427 u56 56),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z443 65),Z3472,(R Z7012 u104 104),(R u65 Z443 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4316,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1903 101),Z4997,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,Z5684,Z2801,Z2801⟩⟩,⟨⟨Z675,Z3747,(R (R (R Z7445 u34 34) u98 98) u104 104),Z675⟩,⟨(R u91 Z1383 91),Z4508,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),Z5127,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),(R (R Z6063 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z796,(R Z3992 u8 8),Z7701,Z796⟩,⟨Z1528,Z4682,Z1528,Z1528⟩,⟨Z2435,Z5300,Z2435,Z2435⟩,⟨Z3175,(R (R Z6549 u34 34) u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3309,Z6879,(R Z165 u36 36)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4186,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1658,(R (R Z4885 u8 8) u56 56),Z1658,Z1658⟩,⟨Z2677,Z5509,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z524 27),Z3548,(R Z7299 u104 104),(R u27 Z524 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4356 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5040,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2839,(R Z5761 u36 36),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z702 74),Z3799,(R Z7466 u104 104),(R u74 Z702 74)⟩,⟨(R u27 Z1400 27),Z4546,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,Z5172,Z2342,Z2342⟩,⟨(R u121 Z2980 121),Z6251,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z818,(R Z4024 u8 8),(R (R Z7754 u34 34) u98 98),Z818⟩,⟨Z1544,Z4724,Z1544,Z1544⟩,⟨Z2451,Z5333,Z2451,Z2451⟩,⟨Z3198,(R (R Z6568 u34 34) u98 98),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3246,Z6727,(R u1 Z11 1)⟩,⟨(R u18 (R Z906 u17 17) 18),Z4070,(R Z7775 u104 104),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u91 Z1580 91),(R Z4772 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z5361,Z2537,Z2537⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3372,(R (R Z6972 u34 34) u98 98),(R (R Z272 u5 5) u38 38)⟩,⟨Z1111,(R Z4240 u56 56),Z1111,Z1111⟩,⟨Z1815,Z4918,Z1815,Z1815⟩,⟨Z2700,Z5578,Z2700,Z2700⟩⟩,⟨⟨Z596,Z3603,(R (R Z7359 u34 34) u98 98),Z596⟩,⟨Z1247,Z4416,Z1247,Z1247⟩,⟨Z2170,(R Z5078 u36 36),Z2170,Z2170⟩,⟨Z2900,Z5850,Z2900,Z2900⟩⟩,⟨⟨(R u7 Z729 7),Z3864,(R (R Z7650 u34 34) u98 98),(R u7 Z729 7)⟩,⟨(R Z1494 u85 85),Z4600,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,(R Z5212 u36 36),Z2388,Z2388⟩,⟨(R Z3099 u108 108),Z6458,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3274,Z6824,(R u65 Z33 65)⟩,⟨Z999,Z4116,Z999,Z999⟩,⟨Z1620,(R Z4798 u8 8),Z1620,Z1620⟩,⟨Z2600,Z5401,Z2600,Z2600⟩⟩,⟨⟨Z393,Z3446,(R (R Z6996 u34 34) u98 98),Z393⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4284,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1890 101),Z4949,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z5635,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z642 u5 5),Z3668,Z7423,(R Z642 u5 5)⟩,⟨(R Z1330 u10 10),Z4472,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2227 44),Z5107,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2935 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z775 u71 71),Z3891,Z7678,(R Z775 u71 71)⟩,⟨Z1511,Z4662,Z1511,Z1511⟩,⟨Z2418,Z5252,Z2418,Z2418⟩,⟨(R u121 Z3142 121),Z6518,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3297,Z6851,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4160,Z1034,Z1034⟩,⟨Z1646,(R Z4836 u8 8),Z1646,Z1646⟩,⟨Z2646,Z5443,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z501 74),Z3491,Z7023,(R u74 Z501 74)⟩,⟨(R Z1199 u71 71),Z4324,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1941 101),(R Z5014 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,Z5690,Z2805,Z2805⟩⟩,⟨⟨Z685,Z3753,(R (R Z7450 u34 34) u98 98),Z685⟩,⟨(R u91 Z1388 91),Z4520,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R Z5138 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),Z6068,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z805,(R Z4000 u8 8),(R (R Z7735 u34 34) u98 98),Z805⟩,⟨Z1532,Z4690,Z1532,Z1532⟩,⟨Z2439,Z5313,Z2439,Z2439⟩,⟨Z3181,(R (R Z6554 u34 34) u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z180,Z3313,(R (R Z6922 u34 34) u98 98),Z180⟩,⟨Z1095,Z4196,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4891 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,Z5521,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z3564,Z7334,(R u91 Z544 91)⟩,⟨Z1231,Z4372,Z1231,Z1231⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5048,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2850,(R Z5772 u36 36),Z2850,Z2850⟩⟩,⟨⟨Z706,Z3816,Z7476,Z706⟩,⟨(R u27 Z1404 27),(R Z4556 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),Z5176,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6264 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z822,(R Z4032 u8 8),(R (R Z7758 u34 34) u98 98),Z822⟩,⟨Z1548,Z4732,Z1548,Z1548⟩,⟨Z2455,Z5338,Z2455,Z2455⟩,⟨Z3202,Z6578,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3257,(R (R Z6769 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R Z4084 u36 36),(R Z7803 u104 104),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u18 Z2559 18),Z5366,(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨Z294,Z3378,Z6977,Z294⟩,⟨Z1115,Z4248,Z1115,Z1115⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z4924,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5583 u56 56),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z608,Z3616,Z7364,Z608⟩,⟨Z1251,(R Z4432 u36 36),Z1251,Z1251⟩,⟨Z2181,Z5085,Z2181,Z2181⟩,⟨(R Z2908 u104 104),(R Z5858 u56 56),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z747,Z3874,Z7655,Z747⟩,⟨(R Z1499 u85 85),Z4616,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z5228,Z2401,Z2401⟩,⟨(R Z3103 u108 108),Z6473,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3283,Z6830,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1003 18),Z4132,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1624,(R Z4802 u8 8),Z1624,Z1624⟩,⟨Z2619,Z5409,Z2619,Z2619⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3454,(R (R Z7000 u34 34) u98 98),(R (R Z402 u71 71) u104 104)⟩,⟨(R u7 Z1158 7),Z4296,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1894 101),Z4984,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2783,(R Z5649 u56 56),Z2783,Z2783⟩⟩,⟨⟨Z665,Z3691,Z7428,Z665⟩,⟨(R u27 Z1363 27),Z4486,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2235 44),Z5113,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2939 121),Z6016,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z780,(R Z3980 u8 8),(R (R (R Z7689 u34 34) u98 98) u104 104),Z780⟩,⟨Z1515,Z4668,Z1515,Z1515⟩,⟨Z2427,(R Z5270 u36 36),Z2427,Z2427⟩,⟨(R u121 Z3150 121),(R (R Z6535 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3301,Z6869,(R u65 Z129 65)⟩,⟨(R Z1038 u82 82),Z4168,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1650,(R (R Z4861 u8 8) u36 36),Z1650,Z1650⟩,⟨Z2656,Z5462,Z2656,Z2656⟩⟩,⟨⟨(R u74 Z508 74),Z3510,Z7027,(R u74 Z508 74)⟩,⟨Z1203,Z4336,Z1203,Z1203⟩,⟨(R u37 Z1960 37),Z5026,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,(R Z5702 u56 56),Z2821,Z2821⟩⟩,⟨⟨(R Z692 u10 10),Z3763,Z7455,(R Z692 u10 10)⟩,⟨(R u91 Z1392 91),Z4530,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),(R Z5151 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2956 57),Z6081,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z809,(R Z4008 u8 8),(R (R Z7739 u34 34) u98 98),Z809⟩,⟨Z1536,Z4704,Z1536,Z1536⟩,⟨Z2443,(R Z5317 u36 36),Z2443,Z2443⟩,⟨Z3187,(R (R Z6558 u34 34) u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z188,Z3317,Z6927,Z188⟩,⟨(R u21 Z1099 21),Z4206,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1782,(R (R Z4900 u8 8) u56 56),Z1782,Z1782⟩,⟨Z2686,Z5527,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z555 91),Z3572,Z7339,(R u91 Z555 91)⟩,⟨Z1235,Z4380,Z1235,Z1235⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5060,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2855,Z5789,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z710 74),Z3823,Z7482,(R u74 Z710 74)⟩,⟨(R u91 Z1424 91),(R Z4566 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z5184,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6309 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z826,(R Z4040 u8 8),(R (R Z7762 u34 34) u98 98),Z826⟩,⟨Z1552,(R Z4753 u8 8),Z1552,Z1552⟩,⟨Z2477,Z5345,Z2477,Z2477⟩,⟨Z3206,(R Z6614 u104 104),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3262,Z6775,(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4094,(R Z7809 u104 104),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),(R Z4787 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),Z5372,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z298,Z3385,(R (R Z6982 u34 34) u98 98),Z298⟩,⟨Z1141,Z4263,Z1141,Z1141⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z4931,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2732 101),Z5591,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z621,Z3644,(R Z7371 u104 104),Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4448,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z5091,Z2214,Z2214⟩,⟨(R u57 Z2923 57),Z5866,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z757,Z3879,(R Z7662 u104 104),Z757⟩,⟨Z1503,Z4632,Z1503,Z1503⟩,⟨Z2407,Z5240,Z2407,Z2407⟩,⟨(R u57 Z3117 57),Z6488,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3289 u56 56),(R (R Z6842 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1008,Z4140,Z1008,Z1008⟩,⟨Z1629,(R Z4811 u8 8),Z1629,Z1629⟩,⟨Z2627,Z5415,Z2627,Z2627⟩⟩,⟨⟨Z406,Z3463,Z7007,Z406⟩,⟨(R u7 Z1167 7),Z4304,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1898 101),(R Z4992 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2794,(R Z5666 u36 36),Z2794,Z2794⟩⟩,⟨⟨Z670,Z3738,(R (R Z7434 u34 34) u98 98),Z670⟩,⟨(R u91 Z1379 91),(R Z4500 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z5120,Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z6054,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z787,(R Z3986 u8 8),(R (R Z7694 u34 34) u98 98),Z787⟩,⟨Z1519,Z4676,Z1519,Z1519⟩,⟨Z2431,Z5293,Z2431,Z2431⟩,⟨Z3161,(R (R (R Z6539 u34 34) u98 98) u104 104),Z3161,Z3161⟩⟩⟩,⟨⟨⟨Z155,Z3305,Z6873,Z155⟩,⟨(R u21 Z1044 21),Z4178,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1654,(R (R Z4866 u8 8) u36 36),Z1654,Z1654⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z5490 u56 56),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z512,Z3524,Z7033,Z512⟩,⟨(R Z1223 u56 56),Z4346,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1970 37),Z5036,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2830 u56 56),(R Z5739 u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z698 74),Z3784,(R Z7462 u104 104),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),(R Z4538 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z5166,Z2329,Z2329⟩,⟨(R u121 Z2976 121),Z6094,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z813,(R Z4016 u8 8),(R (R (R Z7744 u34 34) u98 98) u104 104),Z813⟩,⟨Z1540,(R Z4714 u56 56),Z1540,Z1540⟩,⟨(R u44 Z2447 44),Z5324,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3194,(R (R Z6562 u34 34) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z192,Z3331,(R (R Z6936 u34 34) u98 98),Z192⟩,⟨(R u21 Z1103 21),Z4212,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1791,Z4908,Z1791,Z1791⟩,⟨Z2690,(R Z5538 u56 56),Z2690,Z2690⟩⟩,⟨⟨Z565,Z3578,Z7347,Z565⟩,⟨Z1239,Z4396,Z1239,Z1239⟩,⟨(R u121 Z2096 121),Z5065,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2886,Z5820,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z714 74),Z3833,Z7638,(R u74 Z714 74)⟩,⟨(R u91 Z1428 91),(R (R Z4576 u36 36) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z5190,Z2376,Z2376⟩,⟨Z3052,(R Z6318 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4046 u8 8),(R (R Z7766 u34 34) u98 98),(R (R Z878 u82 82) u85 85)⟩,⟨(R u27 Z1559 27),(R (R Z4758 u8 8) u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z5350,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3210,(R Z6626 u104 104),Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3239,(R (R Z6721 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u18 Z901 18),Z4060,(R Z7772 u104 104),(R u18 Z901 18)⟩,⟨(R u27 Z1570 27),(R Z4769 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z5358,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3352,Z6943,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1108 18),Z4230,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1812,Z4914,Z1812,Z1812⟩,⟨Z2695,(R Z5568 u56 56),Z2695,Z2695⟩⟩,⟨⟨(R Z586 u10 10),Z3595,(R (R Z7356 u34 34) u98 98),(R Z586 u10 10)⟩,⟨Z1244,(R Z4408 u56 56),Z1244,Z1244⟩,⟨(R u74 Z2150 74),Z5075,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2894,(R Z5847 u56 56),Z2894,Z2894⟩⟩,⟨⟨Z724,Z3860,(R (R Z7647 u34 34) u98 98),Z724⟩,⟨Z1470,Z4592,Z1470,Z1470⟩,⟨Z2381,Z5206,Z2381,Z2381⟩,⟨Z3089,(R (R Z6454 u34 34) u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3268,Z6820,(R u65 Z30 65)⟩,⟨Z989,Z4110,Z7836,Z989⟩,⟨Z1616,(R (R Z4795 u8 8) u56 56),Z1616,Z1616⟩,⟨(R (R Z2593 u82 82) u98 98),Z5398,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3437,(R (R Z6992 u34 34) u98 98),(R u7 (R Z326 u5 5) 7)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4272,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1885 37),Z4940,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R Z5611 u36 36),Z2753,Z2753⟩⟩,⟨⟨Z637,Z3663,Z7385,Z637⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4464,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z5102,Z2222,Z2222⟩,⟨(R u121 Z2932 121),Z5982,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z772 u71 71),Z3884,Z7674,(R Z772 u71 71)⟩,⟨Z1508,Z4656,Z1508,Z1508⟩,⟨Z2415,(R Z5248 u36 36),Z2415,Z2415⟩,⟨(R u121 Z3136 121),Z6498,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3294,(R (R Z6847 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1025,(R Z4152 u36 36),Z1025,Z1025⟩,⟨Z1641,(R (R Z4822 u8 8) u56 56),Z1641,Z1641⟩,⟨Z2641,Z5431,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z450 65),Z3473,(R Z7014 u104 104),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),Z4318,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1904 101),Z4999,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,Z5687,Z2802,Z2802⟩⟩,⟨⟨Z679,Z3749,(R (R Z7447 u34 34) u98 98),Z679⟩,⟨(R u91 Z1384 91),Z4512,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z5131,Z2299,Z2299⟩,⟨(R u57 Z2948 57),(R (R Z6064 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z3994 u8 8),Z7703,(R Z799 u8 8)⟩,⟨Z1529,Z4684,Z1529,Z1529⟩,⟨(R u44 Z2436 44),Z5304,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3178,(R (R Z6550 u34 34) u98 98),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3310,Z6880,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4188,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1659,(R Z4887 u8 8),Z1659,Z1659⟩,⟨Z2678,Z5510,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z529 27),Z3550,Z7304,(R u27 Z529 27)⟩,⟨Z1228,Z4360,Z1228,Z1228⟩,⟨(R u101 Z1995 101),Z5042,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2840,(R Z5765 u36 36),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z703 74),Z3810,(R Z7467 u104 104),(R u74 Z703 74)⟩,⟨(R u27 Z1401 27),Z4548,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,Z5173,Z2345,Z2345⟩,⟨(R u121 Z2981 121),(R (R Z6254 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z819,(R Z4026 u8 8),(R (R Z7755 u34 34) u98 98),Z819⟩,⟨Z1545,Z4726,Z1545,Z1545⟩,⟨(R u44 Z2452 44),Z5334,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3199,(R Z6569 u104 104),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3247,Z6729,(R u1 Z16 1)⟩,⟨(R u18 (R Z908 u17 17) 18),Z4074,Z7783,(R u18 (R Z908 u17 17) 18)⟩,⟨(R u91 Z1584 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z5362,Z2541,Z2541⟩⟩,⟨⟨Z285,Z3373,Z6973,Z285⟩,⟨(R u18 Z1112 18),Z4242,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1817,Z4919,Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z5579,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z602 74),Z3613,(R (R Z7360 u34 34) u98 98),(R u74 Z602 74)⟩,⟨Z1248,Z4420,Z1248,Z1248⟩,⟨(R u44 Z2172 44),Z5081,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2903,(R Z5853 u56 56),Z2903,Z2903⟩⟩,⟨⟨(R u7 Z733 7),Z3866,(R (R Z7651 u34 34) u98 98),(R u7 Z733 7)⟩,⟨(R Z1495 u85 85),Z4604,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,Z5215,Z2392,Z2392⟩,⟨Z3100,(R Z6462 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3276,Z6826,(R u65 Z34 65)⟩,⟨(R u18 Z1000 18),Z4122,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1621,(R Z4799 u8 8),Z1621,Z1621⟩,⟨Z2604,(R Z5404 u56 56),Z2604,Z2604⟩⟩,⟨⟨Z396,Z3447,(R (R Z6997 u34 34) u98 98),Z396⟩,⟨(R u21 Z1152 21),Z4288,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1891 101),Z4967,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z5636,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3670,(R (R Z7424 u34 34) u98 98),(R Z643 u5 5)⟩,⟨(R u74 Z1345 74),(R Z4474 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2229 44),Z5108,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2936 121),(R Z5998 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z776 u71 71),(R Z3974 u8 8),Z7680,(R Z776 u71 71)⟩,⟨Z1512,Z4664,Z1512,Z1512⟩,⟨Z2420,Z5253,Z2420,Z2420⟩,⟨(R u121 Z3143 121),Z6526,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3298,(R Z6858 u104 104),(R u65 Z116 65)⟩,⟨Z1035,Z4162,Z1035,Z1035⟩,⟨Z1647,(R Z4843 u8 8),Z1647,Z1647⟩,⟨Z2647,(R Z5450 u56 56),Z2647,Z2647⟩⟩,⟨⟨(R u74 Z504 74),Z3495,Z7024,(R u74 Z504 74)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4327,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5018 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2806,Z5691,Z2806,Z2806⟩⟩,⟨⟨Z686,Z3754,(R (R Z7451 u34 34) u98 98),Z686⟩,⟨(R u91 Z1389 91),Z4524,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z5143,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),(R Z6070 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z806,(R Z4002 u8 8),(R (R Z7736 u34 34) u98 98),Z806⟩,⟨Z1533,Z4692,Z1533,Z1533⟩,⟨(R u44 Z2440 44),Z5314,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3183,(R (R Z6555 u34 34) u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z184,Z3314,Z6923,Z184⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4198,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4892 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2683,Z5523,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z548 91),Z3566,(R Z7335 u104 104),(R u91 Z548 91)⟩,⟨Z1232,Z4374,Z1232,Z1232⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5049,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2852,(R (R Z5775 u36 36) u56 56),Z2852,Z2852⟩⟩,⟨⟨Z707,Z3817,Z7477,Z707⟩,⟨(R u91 Z1421 91),(R Z4560 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),Z5178,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6270,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z823,(R (R Z4034 u8 8) u56 56),(R (R Z7759 u34 34) u98 98),Z823⟩,⟨Z1549,(R (R Z4747 u8 8) u56 56),Z1549,Z1549⟩,⟨Z2464,Z5339,Z2464,Z2464⟩,⟨Z3203,Z6586,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,Z6770,(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4088,(R Z7804 u104 104),(R u27 Z954 27)⟩,⟨(R u91 Z1591 91),(R Z4781 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2562 u34 34),(R Z5369 u56 56),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z295,Z3380,Z6978,Z295⟩,⟨Z1135,Z4250,Z1135,Z1135⟩,⟨(R (R Z1867 u98 98) u104 104),Z4925,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5587,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3619,Z7365,(R Z616 u108 108)⟩,⟨Z1252,Z4440,Z1252,Z1252⟩,⟨Z2185,Z5086,Z2185,Z2185⟩,⟨(R Z2909 u104 104),(R Z5859 u56 56),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z751,Z3875,Z7656,Z751⟩,⟨Z1500,Z4624,Z1500,Z1500⟩,⟨Z2403,Z5230,Z2403,Z2403⟩,⟨Z3105,Z6475,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3285 u56 56),Z6835,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1004 18),Z4134,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1626,(R Z4806 u8 8),Z1626,Z1626⟩,⟨Z2621,(R Z5412 u56 56),Z2621,Z2621⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3456,(R Z7001 u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4298 u56 56),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1895 101),Z4985,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2788,Z5650,Z2788,Z2788⟩⟩,⟨⟨Z666,Z3692,Z7429,Z666⟩,⟨(R u27 Z1371 27),Z4488,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2236 44),Z5115,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2940 121),Z6022,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z781,(R Z3982 u8 8),(R (R Z7691 u34 34) u98 98),Z781⟩,⟨Z1516,Z4670,Z1516,Z1516⟩,⟨Z2428,Z5285,Z2428,Z2428⟩,⟨Z3155,(R (R Z6536 u34 34) u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3302,Z6870,(R u65 Z130 65)⟩,⟨(R Z1039 u82 82),Z4170,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1651,(R (R Z4862 u8 8) u36 36),Z1651,Z1651⟩,⟨Z2662,(R Z5466 u36 36),Z2662,Z2662⟩⟩,⟨⟨(R u74 Z509 74),Z3517,Z7029,(R u74 Z509 74)⟩,⟨Z1206,Z4342,Z1206,Z1206⟩,⟨(R u37 Z1961 37),Z5029,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z5705,Z2824,Z2824⟩⟩,⟨⟨(R Z694 u10 10),Z3775,Z7456,(R Z694 u10 10)⟩,⟨(R u91 Z1393 91),Z4532,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R (R Z5153 u36 36) u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2973 121),Z6082,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z810,(R (R Z4010 u8 8) u36 36),(R (R Z7740 u34 34) u98 98),Z810⟩,⟨Z1537,Z4708,Z1537,Z1537⟩,⟨Z2444,Z5320,Z2444,Z2444⟩,⟨Z3188,(R (R Z6559 u34 34) u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z189,Z3319,Z6928,Z189⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4207,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R Z1786 u36 36),Z4904,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2687,(R Z5528 u56 56),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),Z3574,Z7341,(R u91 Z557 91)⟩,⟨Z1236,(R Z4384 u36 36),Z1236,Z1236⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5061,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2856,Z5793,Z2856,Z2856⟩⟩,⟨⟨Z711,Z3824,Z7485,Z711⟩,⟨(R u91 Z1425 91),(R Z4568 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z5185,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6310 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z827,(R Z4042 u8 8),(R (R Z7763 u34 34) u98 98),Z827⟩,⟨Z1553,(R Z4754 u8 8),Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),Z5347,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3207,(R Z6616 u104 104),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,Z6776,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4096,(R Z7810 u104 104),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u82 82),(R Z5376 u36 36),(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3386,Z6983,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4264,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1879 37),Z4932,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),Z5593,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z622,Z3645,(R Z7372 u104 104),Z622⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4452,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),(R Z5092 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2925 57),(R Z5869 u56 56),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z760,Z3880,(R Z7663 u104 104),Z760⟩,⟨Z1504,(R Z4636 u56 56),Z1504,Z1504⟩,⟨Z2408,Z5241,Z2408,Z2408⟩,⟨(R u57 Z3118 57),(R (R Z6493 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z88,(R Z3290 u56 56),(R (R Z6843 u34 34) u98 98),Z88⟩,⟨Z1009,Z4142,Z1009,Z1009⟩,⟨Z1631,(R Z4813 u8 8),Z1631,Z1631⟩,⟨Z2630,Z5416,Z2630,Z2630⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3465,Z7008,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u7 Z1168 7),Z4307,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z1899 101),Z4994,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2795,(R Z5669 u36 36),Z2795,Z2795⟩⟩,⟨⟨Z671,Z3742,Z7435,Z671⟩,⟨(R u91 Z1380 91),Z4502,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z5121,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),Z6058,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z789,(R Z3988 u8 8),(R (R Z7695 u34 34) u98 98),Z789⟩,⟨Z1524,(R Z4678 u56 56),Z1524,Z1524⟩,⟨Z2432,(R Z5294 u56 56),Z2432,Z2432⟩,⟨Z3172,(R (R (R Z6540 u34 34) u98 98) u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3306,Z6874,(R Z162 u8 8)⟩,⟨(R u21 Z1046 21),Z4180,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1655,(R (R Z4872 u8 8) u56 56),Z1655,Z1655⟩,⟨Z2674,Z5491,Z2674,Z2674⟩⟩,⟨⟨(R u27 Z515 27),Z3525,Z7035,(R u27 Z515 27)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4348,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5037,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2831 u56 56),(R Z5747 u56 56),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z699,Z3786,(R Z7463 u104 104),Z699⟩,⟨(R u27 Z1397 27),(R Z4540 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2333,Z5167,Z2333,Z2333⟩,⟨(R u121 Z2977 121),Z6096,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z815,(R Z4018 u8 8),(R (R (R Z7745 u34 34) u98 98) u104 104),Z815⟩,⟨Z1541,(R Z4716 u56 56),Z1541,Z1541⟩,⟨(R u44 Z2448 44),Z5326,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3195,(R (R Z6563 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z193,Z3337,Z6937,Z193⟩,⟨(R u21 Z1104 21),(R Z4216 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1799,Z4909,Z1799,Z1799⟩,⟨Z2691,Z5540,Z2691,Z2691⟩⟩,⟨⟨(R u44 Z572 44),Z3579,Z7349,(R u44 Z572 44)⟩,⟨Z1240,Z4398,Z1240,Z1240⟩,⟨(R u121 Z2102 121),Z5066,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,(R Z5839 u56 56),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z715 74),Z3835,Z7640,(R u74 Z715 74)⟩,⟨(R u91 Z1429 91),(R Z4580 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z5195,Z2377,Z2377⟩,⟨(R u44 Z3066 44),Z6333,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u18 Z894 18),(R Z4048 u8 8),(R (R Z7767 u34 34) u98 98),(R u18 Z894 18)⟩,⟨(R u27 Z1560 27),(R Z4762 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z5351,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3211,Z6654,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3240,(R Z6723 u104 104),(R u1 Z7 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4064,(R Z7773 u104 104),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u27 Z1571 27),(R Z4770 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R Z5359 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3353,Z6944,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1109,Z4236,Z1109,Z1109⟩,⟨Z1813,Z4915,Z1813,Z1813⟩,⟨Z2698,Z5569,Z2698,Z2698⟩⟩,⟨⟨(R u74 Z592 74),Z3596,(R (R Z7357 u34 34) u98 98),(R u74 Z592 74)⟩,⟨Z1245,Z4410,Z1245,Z1245⟩,⟨(R u74 Z2162 74),Z5076,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2896,(R Z5848 u56 56),Z2896,Z2896⟩⟩,⟨⟨(R u7 Z726 7),Z3861,(R (R Z7648 u34 34) u98 98),(R u7 Z726 7)⟩,⟨Z1476,Z4596,Z1476,Z1476⟩,⟨Z2382,Z5208,Z2382,Z2382⟩,⟨Z3093,(R (R Z6455 u34 34) u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3270,(R Z6821 u104 104),(R u65 Z31 65)⟩,⟨(R u18 Z992 18),Z4112,Z7840,(R u18 Z992 18)⟩,⟨Z1617,(R Z4796 u8 8),Z1617,Z1617⟩,⟨Z2594,(R Z5399 u56 56),Z2594,Z2594⟩⟩,⟨⟨Z390,Z3441,(R (R (R Z6993 u34 34) u98 98) u104 104),Z390⟩,⟨(R Z1147 u82 82),(R Z4276 u36 36),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z4945,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2771,Z5633,Z2771,Z2771⟩⟩,⟨⟨(R Z639 u5 5),Z3665,Z7388,(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2224 44),Z5103,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2933 121),Z5986,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,Z3886,Z7675,Z773⟩,⟨Z1509,(R Z4659 u56 56),Z1509,Z1509⟩,⟨Z2416,Z5249,Z2416,Z2416⟩,⟨(R u121 Z3137 121),Z6510,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R Z6848 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4154,Z1032,Z1032⟩,⟨Z1642,(R Z4824 u8 8),Z1642,Z1642⟩,⟨Z2642,Z5432,Z2642,Z2642⟩⟩,⟨⟨(R u74 Z497 74),Z3475,(R Z7015 u104 104),(R u74 Z497 74)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4320,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1939 101),Z5000,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,Z5688,Z2803,Z2803⟩⟩,⟨⟨Z680,Z3750,(R (R Z7448 u34 34) u98 98),Z680⟩,⟨(R u91 Z1385 91),(R Z4515 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z5135,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z6065,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z3996 u8 8),Z7719,(R Z801 u8 8)⟩,⟨Z1530,Z4686,Z1530,Z1530⟩,⟨Z2437,Z5305,Z2437,Z2437⟩,⟨Z3179,(R (R Z6552 u34 34) u98 98),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3311,Z6881,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4192,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4889 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2679,Z5514,Z2679,Z2679⟩⟩,⟨⟨(R u27 Z531 27),Z3551,Z7332,(R u27 Z531 27)⟩,⟨Z1229,Z4364,Z1229,Z1229⟩,⟨(R u101 Z1996 101),Z5044,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2841,(R (R Z5770 u36 36) u56 56),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z704 74),Z3811,Z7474,(R u74 Z704 74)⟩,⟨(R u27 Z1402 27),Z4550,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R Z5174 u56 56),Z2348,Z2348⟩,⟨(R u121 Z2982 121),(R (R Z6256 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z820,(R Z4028 u8 8),(R (R Z7756 u34 34) u98 98),Z820⟩,⟨Z1546,Z4728,Z1546,Z1546⟩,⟨(R u44 Z2453 44),Z5335,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3200,(R Z6570 u104 104),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3251,Z6767,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z936,Z4076,Z7787,Z936⟩,⟨(R u91 Z1585 91),(R Z4777 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u18 Z2548 18),(R Z5363 u36 36),(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨Z287,Z3375,(R Z6974 u104 104),Z287⟩,⟨(R u18 Z1113 18),Z4244,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1854,Z4921,Z1854,Z1854⟩,⟨(R u37 Z2706 37),(R Z5581 u56 56),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z603 74),Z3614,(R (R Z7361 u34 34) u98 98),(R u74 Z603 74)⟩,⟨Z1249,Z4424,Z1249,Z1249⟩,⟨(R u44 Z2175 44),Z5082,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2906 u104 104),Z5854,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u7 Z738 7),Z3868,(R Z7652 u104 104),(R u7 Z738 7)⟩,⟨Z1496,(R Z4608 u56 56),Z1496,Z1496⟩,⟨Z2394,(R Z5218 u56 56),Z2394,Z2394⟩,⟨(R Z3101 u108 108),(R Z6464 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3277,Z6827,Z35⟩,⟨(R u18 Z1001 18),Z4124,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1622,(R Z4800 u8 8),Z1622,Z1622⟩,⟨Z2616,Z5406,Z2616,Z2616⟩⟩,⟨⟨(R Z400 u71 71),Z3451,(R (R Z6998 u34 34) u98 98),(R Z400 u71 71)⟩,⟨(R u7 Z1154 7),Z4290,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1892 101),Z4979,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),Z5644,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z644 u5 5),Z3689,Z7425,(R Z644 u5 5)⟩,⟨(R u74 Z1352 74),(R Z4476 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2230 44),(R Z5111 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2937 121),Z6006,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z777,(R Z3976 u8 8),Z7683,Z777⟩,⟨Z1513,Z4666,Z1513,Z1513⟩,⟨Z2424,Z5255,Z2424,Z2424⟩,⟨(R u121 Z3144 121),(R (R Z6533 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3299,(R Z6859 u104 104),(R u65 Z117 65)⟩,⟨(R Z1036 u82 82),Z4164,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1648,(R Z4853 u8 8),Z1648,Z1648⟩,⟨Z2649,Z5452,Z2649,Z2649⟩⟩,⟨⟨(R u74 Z506 74),Z3496,Z7025,(R u74 Z506 74)⟩,⟨Z1201,Z4328,Z1201,Z1201⟩,⟨Z1958,Z5021,Z1958,Z1958⟩,⟨Z2817,Z5695,Z2817,Z2817⟩⟩,⟨⟨Z687,Z3756,(R (R Z7452 u34 34) u98 98),Z687⟩,⟨(R u91 Z1390 91),Z4526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z5146,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),(R Z6072 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z807,(R Z4004 u8 8),(R (R Z7737 u34 34) u98 98),Z807⟩,⟨Z1534,(R Z4696 u56 56),Z1534,Z1534⟩,⟨(R u44 Z2441 44),Z5315,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3184,(R (R Z6556 u34 34) u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z185,Z3315,(R Z6924 u104 104),Z185⟩,⟨(R u21 Z1097 21),Z4200,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4898 u8 8) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2684,Z5525,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z550 91),Z3569,Z7337,(R u91 Z550 91)⟩,⟨Z1233,Z4376,Z1233,Z1233⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5054,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z5776 u36 36),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z708 74),Z3818,Z7478,(R u74 Z708 74)⟩,⟨(R u91 Z1422 91),(R Z4562 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),Z5180,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6282,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z824,(R (R Z4036 u8 8) u56 56),(R (R Z7760 u34 34) u98 98),Z824⟩,⟨Z1550,(R Z4751 u8 8),Z1550,Z1550⟩,⟨Z2465,Z5340,Z2465,Z2465⟩,⟨Z3204,Z6598,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,(R Z6771 u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4090,(R Z7806 u104 104),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),(R Z4782 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2568,Z5370,Z2568,Z2568⟩⟩,⟨⟨Z296,Z3382,Z6979,Z296⟩,⟨Z1136,Z4256,Z1136,Z1136⟩,⟨(R (R Z1868 u98 98) u108 108),Z4929,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5588 u36 36),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z618,Z3620,Z7366,Z618⟩,⟨Z1253,Z4444,Z1253,Z1253⟩,⟨Z2207,Z5089,Z2207,Z2207⟩,⟨(R Z2910 u104 104),Z5860,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z753,Z3876,Z7658,Z753⟩,⟨Z1501,Z4626,Z1501,Z1501⟩,⟨Z2404,(R Z5231 u56 56),Z2404,Z2404⟩,⟨(R u57 Z3106 57),Z6478,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3286 u56 56),(R (R Z6839 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u18 Z1005 18),Z4136,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1627,(R Z4807 u8 8),Z1627,Z1627⟩,⟨Z2623,(R Z5413 u56 56),Z2623,Z2623⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3460,Z7003,(R (R Z404 u71 71) u104 104)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4300 u56 56),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1896 101),Z4986,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,(R Z5659 u56 56),Z2790,Z2790⟩⟩,⟨⟨Z668,Z3694,Z7431,Z668⟩,⟨(R u27 Z1377 27),Z4490,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2239 44),Z5116,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2941 121),Z6038,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z783,(R Z3983 u8 8),(R (R Z7692 u34 34) u98 98),Z783⟩,⟨Z1517,Z4672,Z1517,Z1517⟩,⟨Z2429,Z5290,Z2429,Z2429⟩,⟨Z3158,(R (R (R Z6537 u34 34) u98 98) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3303,Z6871,(R Z139 u71 71)⟩,⟨Z1040,Z4172,Z1040,Z1040⟩,⟨Z1652,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1652,Z1652⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z5467 u36 36),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z510 74),Z3519,Z7031,(R u74 Z510 74)⟩,⟨Z1212,Z4343,Z1212,Z1212⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5033,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R Z2827 u56 56),(R Z5711 u36 36),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z695,Z3780,Z7458,Z695⟩,⟨Z1394,Z4535,Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z5162,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2974 121),Z6086,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z811,(R (R Z4012 u8 8) u36 36),(R (R (R Z7742 u34 34) u98 98) u104 104),Z811⟩,⟨Z1538,(R Z4710 u56 56),Z1538,Z1538⟩,⟨Z2445,Z5321,Z2445,Z2445⟩,⟨Z3192,(R (R Z6560 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z190,Z3321,Z6930,Z190⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4208,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R Z1787 u36 36),Z4905,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,Z5529,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z3575,(R (R Z7343 u34 34) u98 98),(R u91 Z558 91)⟩,⟨Z1237,Z4392,Z1237,Z1237⟩,⟨(R u57 Z2083 57),Z5062,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2857,Z5799,Z2857,Z2857⟩⟩,⟨⟨Z712,Z3825,(R (R Z7633 u34 34) u98 98),Z712⟩,⟨(R u91 Z1426 91),(R Z4572 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z5187 u56 56),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6311 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z829,(R Z4043 u8 8),(R (R Z7764 u34 34) u98 98),Z829⟩,⟨(R u27 Z1554 27),(R Z4756 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5348 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3208,(R Z6618 u104 104),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3264,(R (R Z6783 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4098,(R Z7811 u104 104),(R u91 Z979 91)⟩,⟨Z1606,(R Z4792 u8 8),Z1606,Z1606⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z5378 u36 36) u56 56),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3388,Z6988,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4267,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1880 37),Z4934,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),Z5595,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z624,Z3647,(R Z7373 u104 104),Z624⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4456 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),Z5096,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2929 57),(R Z5870 u56 56),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z763,Z3881,(R Z7664 u104 104),Z763⟩,⟨Z1505,Z4640,Z1505,Z1505⟩,⟨Z2411,Z5242,Z2411,Z2411⟩,⟨(R u57 Z3123 57),(R (R Z6494 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3291,(R (R Z6844 u34 34) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1014,Z4144,Z1014,Z1014⟩,⟨Z1632,(R Z4815 u8 8),Z1632,Z1632⟩,⟨Z2632,Z5417,Z2632,Z2632⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3469,(R Z7010 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1181,Z4308,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z4995,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z5675,Z2797,Z2797⟩⟩,⟨⟨Z673,Z3743,Z7442,Z673⟩,⟨(R u91 Z1381 91),Z4504,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z5122,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),(R (R Z6061 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z790,(R Z3990 u8 8),(R (R Z7696 u34 34) u98 98),Z790⟩,⟨Z1526,(R Z4679 u56 56),Z1526,Z1526⟩,⟨Z2433,Z5295,Z2433,Z2433⟩,⟨Z3173,(R (R Z6546 u34 34) u98 98),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3307,Z6876,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1051 21),Z4182,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1656,(R (R Z4879 u8 8) u56 56),Z1656,Z1656⟩,⟨Z2675,(R Z5495 u56 56),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z518 27),Z3545,Z7295,(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4352,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),(R Z5038 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z5748 u56 56),Z2834,Z2834⟩⟩,⟨⟨Z700,Z3789,(R Z7464 u104 104),Z700⟩,⟨(R u27 Z1398 27),Z4542,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,Z5169,Z2339,Z2339⟩,⟨(R u121 Z2978 121),Z6098,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z816,(R Z4020 u8 8),(R (R (R Z7746 u34 34) u98 98) u104 104),Z816⟩,⟨Z1542,(R Z4720 u56 56),Z1542,Z1542⟩,⟨Z2449,Z5327,Z2449,Z2449⟩,⟨Z3196,(R (R Z6564 u34 34) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3339,(R Z6938 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),Z4224,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1800,(R Z4911 u36 36),Z1800,Z1800⟩,⟨Z2692,Z5541,Z2692,Z2692⟩⟩,⟨⟨(R u44 Z574 44),Z3589,Z7351,(R u44 Z574 44)⟩,⟨Z1241,Z4400,Z1241,Z1241⟩,⟨(R u121 Z2106 121),Z5067,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,Z5840,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z716 74),Z3854,(R (R Z7643 u34 34) u98 98),(R u74 Z716 74)⟩,⟨(R u91 Z1430 91),(R Z4582 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z5196,Z2378,Z2378⟩,⟨(R u44 Z3069 44),Z6335,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u18 Z896 18),Z4050,(R (R Z7768 u34 34) u98 98),(R u18 Z896 18)⟩,⟨(R u27 Z1564 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),Z5352,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,Z6666,Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3245,Z6726,(R u1 Z9 1)⟩,⟨(R u18 (R Z905 u17 17) 18),Z4068,(R Z7774 u104 104),(R u18 (R Z905 u17 17) 18)⟩,⟨(R u27 Z1572 27),(R Z4771 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2532 121),Z5360,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3359,Z6971,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1110,(R Z4238 u56 56),Z1110,Z1110⟩,⟨Z1814,Z4916,Z1814,Z1814⟩,⟨Z2699,Z5572,Z2699,Z2699⟩⟩,⟨⟨(R u74 Z593 74),Z3598,(R (R Z7358 u34 34) u98 98),(R u74 Z593 74)⟩,⟨Z1246,Z4412,Z1246,Z1246⟩,⟨(R (R Z2164 u98 98) u108 108),Z5077,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2898,(R Z5849 u56 56),Z2898,Z2898⟩⟩,⟨⟨Z728,Z3862,(R (R Z7649 u34 34) u98 98),Z728⟩,⟨Z1483,Z4598,Z1483,Z1483⟩,⟨Z2385,Z5210,Z2385,Z2385⟩,⟨Z3096,(R (R Z6456 u34 34) u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3271,Z6823,(R u65 Z32 65)⟩,⟨(R u18 Z993 18),Z4114,Z7841,(R u18 Z993 18)⟩,⟨Z1618,(R Z4797 u8 8),Z1618,Z1618⟩,⟨Z2597,Z5400,Z2597,Z2597⟩⟩,⟨⟨Z391,Z3443,(R (R Z6995 u34 34) u98 98),Z391⟩,⟨Z1148,Z4280,Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z4947,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5634 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3666,Z7390,(R Z640 u5 5)⟩,⟨Z1307,Z4470,Z1307,Z1307⟩,⟨(R u44 Z2226 44),Z5104,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2934 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z774 u71 71),Z3890,Z7676,(R Z774 u71 71)⟩,⟨Z1510,(R Z4660 u56 56),Z1510,Z1510⟩,⟨Z2417,Z5251,Z2417,Z2417⟩,⟨(R u121 Z3138 121),Z6512,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3296,Z6850,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1033,Z4156,Z1033,Z1033⟩,⟨Z1644,(R Z4832 u8 8),Z1644,Z1644⟩,⟨Z2644,Z5441,Z2644,Z2644⟩⟩,⟨⟨(R u74 Z498 74),Z3489,Z7022,(R u74 Z498 74)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4322,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1940 101),(R Z5013 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z5689 u56 56),Z2804,Z2804⟩⟩,⟨⟨Z681,Z3752,(R (R Z7449 u34 34) u98 98),Z681⟩,⟨(R u91 Z1387 91),(R Z4516 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z5136,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),Z6066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z802 u8 8),(R Z3998 u8 8),(R (R (R Z7733 u34 34) u98 98) u104 104),(R Z802 u8 8)⟩,⟨Z1531,Z4688,Z1531,Z1531⟩,⟨Z2438,Z5310,Z2438,Z2438⟩,⟨Z3180,(R (R Z6553 u34 34) u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z174,Z3312,Z6920,Z174⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4194,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4890 u8 8) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2680,Z5516,Z2680,Z2680⟩⟩,⟨⟨(R u91 Z541 91),Z3563,(R (R Z7333 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1230,Z4368,Z1230,Z1230⟩,⟨(R u101 Z1998 101),Z5045,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2847,(R Z5771 u36 36),Z2847,Z2847⟩⟩,⟨⟨Z705,Z3814,Z7475,Z705⟩,⟨(R u27 Z1403 27),Z4552,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),Z5175,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2998,(R Z6262 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z821,(R Z4030 u8 8),(R (R Z7757 u34 34) u98 98),Z821⟩,⟨Z1547,Z4730,Z1547,Z1547⟩,⟨(R u44 Z2454 44),Z5337,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3201,(R Z6571 u104 104),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3253,Z6768,(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4080,Z7789,(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),(R Z4778 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u18 Z2554 18),Z5364,(R u18 Z2554 18),(R u18 Z2554 18)⟩⟩,⟨⟨Z289,Z3376,Z6976,Z289⟩,⟨(R u18 Z1114 18),Z4246,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z4923,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2708 37),(R Z5582 u56 56),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z605 74),Z3615,(R Z7362 u104 104),(R u74 Z605 74)⟩,⟨Z1250,Z4428,Z1250,Z1250⟩,⟨(R u44 Z2179 44),(R Z5084 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2907,(R Z5857 u56 56),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z739 7),Z3873,Z7654,(R u7 Z739 7)⟩,⟨(R Z1498 u85 85),Z4612,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z5227,Z2398,Z2398⟩,⟨(R Z3102 u108 108),Z6470,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3280,(R (R Z6829 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u18 Z1002 18),Z4128,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1623,(R Z4801 u8 8),Z1623,Z1623⟩,⟨Z2618,(R Z5408 u56 56),Z2618,Z2618⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3452,(R (R Z6999 u34 34) u98 98),(R (R Z401 u71 71) u104 104)⟩,⟨(R u7 Z1156 7),Z4292,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z1893 101),Z4983,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z5647 u56 56),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z657,Z3690,(R Z7426 u104 104),Z657⟩,⟨(R Z1355 u82 82),Z4484,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2233 44),Z5112,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2938 121),Z6014,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z778,(R Z3978 u8 8),(R (R Z7688 u34 34) u98 98),Z778⟩,⟨Z1514,Z4667,Z1514,Z1514⟩,⟨Z2425,Z5261,Z2425,Z2425⟩,⟨(R u121 Z3149 121),(R (R Z6534 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3300,(R Z6861 u104 104),(R u65 Z118 65)⟩,⟨(R Z1037 u82 82),Z4166,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1649,(R (R Z4855 u8 8) u56 56),Z1649,Z1649⟩,⟨Z2651,(R Z5460 u56 56),Z2651,Z2651⟩⟩,⟨⟨(R u74 Z507 74),Z3508,Z7026,(R u74 Z507 74)⟩,⟨Z1202,(R Z4332 u36 36),Z1202,Z1202⟩,⟨(R u37 Z1959 37),Z5022,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2819,Z5699,Z2819,Z2819⟩⟩,⟨⟨Z691,Z3757,(R Z7453 u104 104),Z691⟩,⟨(R u91 Z1391 91),Z4528,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R Z5150 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z6078,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z808,(R Z4006 u8 8),(R (R Z7738 u34 34) u98 98),Z808⟩,⟨Z1535,Z4700,Z1535,Z1535⟩,⟨(R u44 Z2442 44),Z5316,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3186,(R (R Z6557 u34 34) u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z186,Z3316,Z6926,Z186⟩,⟨(R u21 Z1098 21),Z4202,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1765,(R (R Z4899 u8 8) u56 56),Z1765,Z1765⟩,⟨Z2685,Z5526,Z2685,Z2685⟩⟩,⟨⟨(R u91 Z554 91),Z3570,Z7338,(R u91 Z554 91)⟩,⟨Z1234,Z4378,Z1234,Z1234⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5059,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2854,(R Z5777 u36 36),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z709 74),Z3820,Z7479,(R u74 Z709 74)⟩,⟨(R u91 Z1423 91),(R Z4564 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),Z5181,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6304,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z825,(R Z4038 u8 8),(R (R Z7761 u34 34) u98 98),Z825⟩,⟨Z1551,(R Z4752 u8 8),Z1551,Z1551⟩,⟨Z2471,Z5341,Z2471,Z2471⟩,⟨Z3205,(R Z6606 u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3260,Z6773,(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4092,(R Z7807 u104 104),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),(R Z4785 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z5371,Z2578,Z2578⟩⟩,⟨⟨Z297,Z3384,Z6980,Z297⟩,⟨Z1137,Z4260,Z1137,Z1137⟩,⟨(R (R Z1869 u104 104) u108 108),Z4930,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z5589,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z619,Z3642,Z7368,Z619⟩,⟨Z1254,Z4446,Z1254,Z1254⟩,⟨Z2211,Z5090,Z2211,Z2211⟩,⟨(R Z2911 u104 104),(R Z5863 u56 56),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z754,Z3877,(R Z7661 u104 104),Z754⟩,⟨Z1502,Z4628,Z1502,Z1502⟩,⟨Z2406,Z5235,Z2406,Z2406⟩,⟨(R u57 Z3112 57),Z6486,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3288 u56 56),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1007,Z4138,Z1007,Z1007⟩,⟨Z1628,(R (R Z4809 u8 8) u56 56),Z1628,Z1628⟩,⟨Z2626,(R Z5414 u56 56),Z2626,Z2626⟩⟩,⟨⟨(R Z405 u104 104),Z3462,Z7005,(R Z405 u104 104)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4303,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1897 101),Z4989,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2792,(R Z5665 u36 36),Z2792,Z2792⟩⟩,⟨⟨Z669,Z3696,Z7432,Z669⟩,⟨(R u91 Z1378 91),Z4496,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2242 44),Z5119,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),Z6042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z784,(R Z3984 u8 8),(R (R Z7693 u34 34) u98 98),Z784⟩,⟨Z1518,Z4674,Z1518,Z1518⟩,⟨Z2430,Z5292,Z2430,Z2430⟩,⟨Z3160,(R (R (R Z6538 u34 34) u98 98) u104 104),Z3160,Z3160⟩⟩⟩,⟨⟨⟨Z141,Z3304,Z6872,Z141⟩,⟨(R Z1041 u82 82),(R Z4176 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1653,(R (R Z4865 u8 8) u36 36),Z1653,Z1653⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z5469 u36 36) u56 56),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z511 74),Z3522,Z7032,(R u74 Z511 74)⟩,⟨(R Z1222 u8 8),Z4344,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),Z5034,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u56 56),(R Z5734 u56 56),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z697 u10 10),Z3783,Z7459,(R Z697 u10 10)⟩,⟨(R u27 Z1395 27),Z4536,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,Z5165,Z2325,Z2325⟩,⟨(R u121 Z2975 121),Z6090,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z812,(R Z4014 u8 8),(R (R (R Z7743 u34 34) u98 98) u104 104),Z812⟩,⟨Z1539,(R Z4712 u56 56),Z1539,Z1539⟩,⟨(R u44 Z2446 44),(R Z5323 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3193,(R (R Z6561 u34 34) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z191,Z3326,Z6934,Z191⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4210,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R Z1788 u36 36),Z4907,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,Z5536,Z2689,Z2689⟩⟩,⟨⟨Z560,Z3577,Z7344,Z560⟩,⟨Z1238,Z4394,Z1238,Z1238⟩,⟨(R u121 Z2093 121),(R Z5063 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z5817,Z2858,Z2858⟩⟩,⟨⟨Z713,Z3830,Z7637,Z713⟩,⟨(R u91 Z1427 91),(R (R Z4574 u36 36) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R Z5188 u56 56),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6312 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4044 u8 8),(R (R Z7765 u34 34) u98 98),(R u65 Z872 65)⟩,⟨(R u27 Z1558 27),(R Z4757 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2485 u104 104),Z5349,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3209,(R Z6622 u104 104),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3265,(R Z6785 u104 104),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4104,(R Z7815 u104 104),(R u91 Z980 91)⟩,⟨Z1608,(R Z4793 u8 8),Z1608,Z1608⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z5380 u36 36),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3390,Z6989,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4268,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1882 37),Z4935,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),Z5596,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z628,Z3651,(R Z7374 u104 104),Z628⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4458,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5098 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2930 121),(R Z5871 u56 56),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z766,Z3882,(R Z7665 u104 104),Z766⟩,⟨Z1506,Z4650,Z1506,Z1506⟩,⟨Z2412,Z5244,Z2412,Z2412⟩,⟨(R u57 Z3124 57),(R (R Z6495 u34 34) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3292,(R (R Z6845 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1021,Z4148,Z1021,Z1021⟩,⟨Z1635,(R Z4819 u8 8),Z1635,Z1635⟩,⟨Z2636,Z5420,Z2636,Z2636⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3470,(R Z7011 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1183,Z4312,Z1183,Z1183⟩,⟨(R u101 Z1902 101),Z4996,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,Z5680,Z2800,Z2800⟩⟩,⟨⟨Z674,Z3746,(R (R Z7444 u34 34) u98 98),Z674⟩,⟨(R u91 Z1382 91),Z4506,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),Z5124,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R (R Z6062 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z793,(R Z3991 u8 8),Z7699,Z793⟩,⟨Z1527,(R Z4680 u56 56),Z1527,Z1527⟩,⟨Z2434,Z5296,Z2434,Z2434⟩,⟨Z3174,(R (R Z6548 u34 34) u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3308,Z6877,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4184,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1657,(R Z4883 u8 8),Z1657,Z1657⟩,⟨Z2676,Z5496,Z2676,Z2676⟩⟩,⟨⟨(R u27 Z522 27),Z3546,(R (R Z7297 u34 34) u98 98),(R u27 Z522 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4354 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5039,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2837,(R Z5749 u56 56),Z2837,Z2837⟩⟩,⟨⟨Z701,Z3792,(R Z7465 u104 104),Z701⟩,⟨(R u27 Z1399 27),Z4544,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z5170,Z2341,Z2341⟩,⟨(R u121 Z2979 121),Z6250,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z817,(R Z4022 u8 8),(R (R (R Z7747 u34 34) u98 98) u104 104),Z817⟩,⟨Z1543,Z4722,Z1543,Z1543⟩,⟨Z2450,Z5328,Z2450,Z2450⟩,⟨Z3197,(R (R Z6566 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3341,Z6941,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u18 Z1106 18),Z4226,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1801,Z4912,Z1801,Z1801⟩,⟨Z2693,(R (R Z5547 u36 36) u56 56),Z2693,Z2693⟩⟩,⟨⟨(R u44 Z583 44),Z3591,(R (R Z7353 u34 34) u98 98),(R u44 Z583 44)⟩,⟨Z1242,Z4404,Z1242,Z1242⟩,⟨(R u121 Z2109 121),Z5070,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2890,Z5841,Z2890,Z2890⟩⟩,⟨⟨Z717,Z3858,(R (R (R Z7644 u34 34) u98 98) u104 104),Z717⟩,⟨Z1447,(R Z4584 u36 36),Z1447,Z1447⟩,⟨Z2379,Z5201,Z2379,Z2379⟩,⟨(R u44 Z3072 44),Z6452,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u18 Z898 18),Z4052,(R Z7770 u104 104),(R u18 Z898 18)⟩,⟨(R u27 Z1565 27),(R Z4766 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),(R Z5353 u36 36),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3233,Z6698,Z3233,Z3233⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39327 ok39327)
