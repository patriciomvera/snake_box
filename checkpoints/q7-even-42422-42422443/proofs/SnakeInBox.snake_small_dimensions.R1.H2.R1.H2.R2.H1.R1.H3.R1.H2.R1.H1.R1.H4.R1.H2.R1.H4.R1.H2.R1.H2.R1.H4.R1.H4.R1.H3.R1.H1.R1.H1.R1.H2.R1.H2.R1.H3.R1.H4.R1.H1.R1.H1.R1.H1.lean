import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116061638501487749844697152) (lf 107761669537806) (lf 57349)) (node (lf 15235080355) (lf 864776899690758172) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 1135006071808557108) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 7896161321232462676012) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152083657170950) (lf 3244337) (lf 129756331606096) (lf 9740205152083657170950)) (node (lf 12416524425) (lf 878307492130979886) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 864774696171208728) (lf 44535120437257) (lf 44535120437257)) (node (lf 876643) (lf 9371810782835944980538) (lf 876643) (lf 876643))) (node (node (lf 99516071190675) (lf 3244381) (lf 8707745998485074772004) (lf 99516071190675)) (node (lf 1466531) (lf 1135012668542779456) (lf 1466531) (lf 1466531)) (node (lf 123159329734800) (lf 6862999529118679597084) (lf 123159329734800) (lf 123159329734800)) (node (lf 811091) (lf 1135030259722092640) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 83572548526104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341787) (lf 136348770959472) (lf 4228341787) (lf 4228341787)) (node (lf 1007707) (lf 1116979577060458526) (lf 1007707) (lf 1007707)) (node (lf 16980599019) (lf 16577839214) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204359) (lf 3162383) (lf 130851816718356) (lf 1204359)) (node (lf 95119098552483) (lf 1135014318951071772) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862583841) (lf 9664593992) (lf 70922862583841) (lf 70922862583841)) (node (lf 13134604253569890156580) (lf 9372062976718496792620) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1216014782356905990) (lf 3391803) (lf 7674737325460087685134) (lf 1216014782356905990)) (node (lf 7315234853) (lf 98965375221812) (lf 7315234853) (lf 7315234853)) (node (lf 1794255) (lf 1143997876692451352) (lf 1794255) (lf 1794255)) (node (lf 13429734148749317144620) (lf 1116998268757803072) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 3359079) (lf 8707800060372300988486) (lf 1237015)) (node (lf 6936804533563976614036) (lf 139651063988296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 9371810766343270563868) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 1112496869227397128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 13087408200) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 864774701003046936) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402709) (lf 7822284270745919422504) (lf 8389402709) (lf 8389402709)) (node (lf 8389566573) (lf 936856486645727300) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630814725) (lf 3227927) (lf 13959299104) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 878307491728326696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 136349106503792) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 1144009971320029230) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 114358941237384) (lf 3293509) (lf 7305757411287486660628) (lf 114358941237384)) (node (lf 7449600047) (lf 1144021519816441908) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 7084306414808068325404) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 1144019866925006912) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 18143619768341) (lf 3342703) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466519) (lf 1026938372113596502) (lf 1466519) (lf 1466519)) (node (lf 52232641372183) (lf 9298185919634883772444) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 417824) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 756688309610414104) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 1116978479159509020) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 9371954888128416448552) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711701987074490430) (lf 122054918258696) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3293473) (lf 122058407919676) (lf 4764917767)) (node (lf 15503515783) (lf 864785695783780396) (lf 15503515783) (lf 15503515783)) (node (lf 56630151028807) (lf 8264852997332330070040) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023721) (lf 864790092018352180) (lf 15504023721) (lf 15504023721))) (node (node (lf 1220629) (lf 3211601) (lf 90168543707168) (lf 1220629)) (node (lf 7583834159) (lf 105562444988480) (lf 7583834159) (lf 7583834159)) (node (lf 14966972559) (lf 8412490002516081475612) (lf 14966972559) (lf 14966972559)) (node (lf 1076488969238724782) (lf 136347495825480) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416393353) (lf 3187075) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 1135030264486920288) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 9297933719155262193694) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 13288529990) (lf 2039929) (lf 2039929))) (node (node (lf 35736342732825) (lf 83572212760600) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 94567664255020) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 9297969755648862617644) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8191246156226359771144) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 129751902421006) (lf 286727)) (node (lf 29139809902627) (lf 954848892238331932) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 102264245977146) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 9298113870836938735660) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 92918464454789) (lf 3391797) (lf 130856782774366) (lf 92918464454789)) (node (lf 7181131821) (lf 1035923581135798318) (lf 7181131821) (lf 7181131821)) (node (lf 745551) (lf 9150449835259330035736) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 1008908578629353530) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3162463) (lf 891802894763343908) (lf 99516339658901)) (node (lf 33538661720085) (lf 116557561364552) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 7822257242551085383708) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 9372081019704308629600) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 107212988088350) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 139647305891952) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087579) (lf 6641602578033813061672) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 2023552) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335435) (lf 3293455) (lf 103364428267546) (lf 1335435)) (node (lf 125906229436579) (lf 864777999202385950) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575969) (lf 1008922874427998292) (lf 8657575969) (lf 8657575969)) (node (lf 15369789605) (lf 864786790799114286) (lf 15369789605) (lf 15369789605))) (node (node (lf 87420906365063) (lf 3309885) (lf 8707863079980758712334) (lf 87420906365063)) (node (lf 130304812884133) (lf 1008905281906409524) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925315) (lf 6641539521041959993372) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 9150539929242110165056) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84023517438318590189256710) (lf 3539303) (lf 1071965571556163654) (lf 84023517438318590189256710)) (node (lf 466967) (lf 1008922877850550356) (lf 466967) (lf 466967)) (node (lf 64327135043605) (lf 1144000075715379228) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 9529876494) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165847) (lf 123154967126112) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 1134990678645768216) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846489043028) (lf 9150449844055423057960) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 139105067180221) (lf 1112503470458011718) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 1048608) (lf 11074183301)) (node (lf 3154452519) (lf 1008913530189774888) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 1144050654458658936) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 9150593962542034059310) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 3227975) (lf 8781532965983954173972) (lf 1204243)) (node (lf 131403384938639) (lf 954870335869190202) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 8412471988117571960860) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 1026937269984591944) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 31338296188937) (lf 3424627) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 1135024763170685014) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 9298275991627431346204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 11006271524) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771350710796430) (lf 810731505138958360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665309) (lf 86871082860574) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862875) (lf 9298275998224501112872) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 8190993954647226564616) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 108864805060676) (lf 11208302727)) (node (lf 2751782921) (lf 1008913530458210348) (lf 2751782921) (lf 2751782921)) (node (lf 98530627489893313900199942) (lf 6862963498122637312024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136354878750888) (lf 1008905279020531764) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 46732801122323) (lf 3342673) (lf 1062957271447273504) (lf 46732801122323)) (node (lf 7583834153) (lf 963875882702389312) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192777) (lf 9297933718055750565916) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202605) (lf 1144050653250650184) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673615379) (lf 3416479) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622761) (lf 125353654616164) (lf 12416622761) (lf 12416622761)) (node (lf 15101239449) (lf 7084360459103108497438) (lf 15101239449) (lf 15101239449)) (node (lf 1693423836756623416) (lf 13959618640) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10625612834976808796184) (lf 1134990678310223896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 1116987275252531244) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 9150422824656682041388) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590897) (lf 8191291192222633558024) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 9932374036) (lf 548899)) (node (lf 29140078370853) (lf 1026906486276390940) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 1026926277821235264) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 9150593961442522431532) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 756683911430455428) (lf 3522869) (lf 15972958318) (lf 756683911430455428)) (node (lf 1342130966965370924) (lf 1116988374428614702) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876635) (lf 83570400493592) (lf 876635) (lf 876635)) (node (lf 62129722712165) (lf 1135009369001164858) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 117110136316053) (lf 3318163) (lf 8707746011679214305340) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 125357412614216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 7822284264148849655836) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 1144052852273938544) (lf 2023651) (lf 2023651))) (node (node (lf 2214830101) (lf 107214061830190) (lf 2214830101) (lf 2214830101)) (node (lf 9224227824150620029082) (lf 1144050654123114616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 8264916056523206393896) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 936847138716516372) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597603) (lf 3522835) (lf 122056126218266) (lf 1597603)) (node (lf 125906229469349) (lf 1116979578335592478) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 1008923973939626070) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 9150449847353957941294) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 3408193) (lf 7305604288900155785236) (lf 6420178585566483398790)) (node (lf 129754989961380) (lf 1035926879670681652) (lf 129754989961380) (lf 129754989961380)) (node (lf 8634058124478226382986) (lf 8264852999531353325596) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127393965) (lf 9150593972437638709312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429659287) (lf 3260781) (lf 1062963869859545168) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 116557561593940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 117112149942421) (lf 9150539909450900865052) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 9932529684) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 136349106659448) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 783712106733486108) (lf 35738221912093) (lf 35738221912093)) (node (lf 1567320846488993820) (lf 92366493515816) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 139105000128700) (lf 81372987424776) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1105927) (lf 3293467) (lf 114360215797796) (lf 1105927)) (node (lf 11342766243) (lf 1116999921246863400) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 6346382606463792283672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007367) (lf 9298276001523035996206) (lf 15504007367) (lf 15504007367))) (node (node (lf 82814444134824463330082835) (lf 3490121) (lf 8707800032884510294036) (lf 82814444134824463330082835)) (node (lf 130853629116558) (lf 1035935129162006586) (lf 130853629116558) (lf 130853629116558)) (node (lf 14027448519) (lf 9371702679952213475356) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 1117015860944044104) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 1026943869671735392) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 7084306415907579953182) (lf 14967038151) (lf 14967038151)) (node (lf 991351) (lf 12617932860) (lf 991351) (lf 991351))) (node (node (lf 999903581552427150) (lf 83572212432920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 92368640999464) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 783720897994670124) (lf 140202699612319) (lf 140202699612319)) (node (lf 1148553160883421374) (lf 891787497707929608) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 130855037943876) (lf 13355835527)) (node (lf 3825541129) (lf 1116987274916986924) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575865442498) (lf 774702706307989528) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16644866216) (lf 1116991671688364084) (lf 16644866216) (lf 16644866216))) (node (node (lf 46732801187861) (lf 3359063) (lf 1071971067906097184) (lf 46732801187861)) (node (lf 1369155863667130408) (lf 1026926277485690944) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1513271053890756686) (lf 7822203199355556839452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8657969263) (lf 9298167936022699835476) (lf 8657969263) (lf 8657969263))) (node (node (lf 10404369013426501156891) (lf 3408255) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 1135032463510175844) (lf 12953526425) (lf 12953526425)) (node (lf 123159665344664) (lf 8265006123018195828766) (lf 123159665344664) (lf 123159665344664)) (node (lf 2056315) (lf 14899142750) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225560) (lf 711654512359882780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 95667175882798) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510223393) (lf 864785693971841068) (lf 6510223393) (lf 6510223393)) (node (lf 70926889525313) (lf 8781650052977196253192) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 108861583835156) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 107212853608476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 1144019868133081152) (lf 17114325151) (lf 17114325151)) (node (lf 64328208785445) (lf 1116987273641852972) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171595) (lf 3473719) (lf 936826793187606542) (lf 1171595)) (node (lf 368677) (lf 1144009972192886830) (lf 368677) (lf 368677)) (node (lf 1794253) (lf 9150593950447406153752) (lf 1794253) (lf 1794253)) (node (lf 62129722662957) (lf 1008911876090298432) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 8781541999571487998020) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 136348770959432) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 8486367050803601473564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 12013600776) (lf 2056371) (lf 2056371))) (node (node (lf 10537353364) (lf 107214867136570) (lf 10537353364) (lf 10537353364)) (node (lf 35738222026805) (lf 702645114417414168) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510305365) (lf 9371720700947792756776) (lf 6510305365) (lf 6510305365)) (node (lf 8658067573) (lf 1112496871106445348) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 11006148640) (lf 2483101701)) (node (lf 125906229436549) (lf 878297596123529256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 1117015862554853472) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1035923578652524590) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574514024582) (lf 3178821) (lf 999880487445200916) (lf 7600842271574514024582)) (node (lf 385039) (lf 1116999922052169780) (lf 385039) (lf 385039)) (node (lf 129756332400836) (lf 9371657643955939688476) (lf 129756332400836) (lf 129756332400836)) (node (lf 1135037413930401964) (lf 9150611986836148224064) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1135023663659057236) (lf 1515671) (lf 1515671)) (node (lf 134704470204565) (lf 8412724189696705167388) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 10335182874) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550798358) (lf 139647641542782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 954848892573876252) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 9298113868637915480104) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 103363220307976) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3178785) (lf 11006902308) (lf 4764803079)) (node (lf 11745419427) (lf 1144021519011135528) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 8412417942723020161048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 9297996781644673400884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 3260747) (lf 882795691481792544) (lf 10403111059)) (node (lf 4362461229) (lf 1135009370007896122) (lf 4362461229) (lf 4362461229)) (node (lf 14966972615) (lf 7084324429206577840156) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 1135032458745249864) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893321) (lf 3449251) (lf 10268893321) (lf 10268893321)) (node (lf 8120639541) (lf 123158389456992) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 6862963501421172195358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 13154312260) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 963853892469833752) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 1134999474738790440) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 7084360466799689891884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 7674584199774221926408) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 129755660517446) (lf 40134926082057)) (node (lf 11342766217) (lf 1144008872681259052) (lf 11342766217) (lf 11342766217)) (node (lf 8486466157489704943750) (lf 9150368770466037219352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893035) (lf 8265006138411358617658) (lf 893035) (lf 893035))) (node (node (lf 83418980840614172431630340) (lf 3490135) (lf 129750962896928) (lf 83418980840614172431630340)) (node (lf 417827) (lf 105562445316160) (lf 417827) (lf 417827)) (node (lf 1008921229322190992) (lf 783712104586002460) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584194641) (lf 1008923971792142422) (lf 7584194641) (lf 7584194641))) (node (node (lf 120409073901723) (lf 3178881) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 1117019160754192486) (lf 16711622809) (lf 16711622809)) (node (lf 136354475966616) (lf 1116979577060130846) (lf 136354475966616) (lf 136354475966616)) (node (lf 8389615675) (lf 16577822828) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 783712106397941788) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 864790094165835828) (lf 4362592287) (lf 4362592287)) (node (lf 15101313232) (lf 1008900880974020652) (lf 15101313232) (lf 15101313232)) (node (lf 70926620958785) (lf 84671925010446) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 108861181181966) (lf 155653)) (node (lf 1017911383462019235) (lf 878307490923020316) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 864793392700719162) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 8265096202707324796972) (lf 15369789603) (lf 15369789603))) (node (node (lf 9740205152083657170948) (lf 3309873) (lf 130855843250256) (lf 9740205152083657170948)) (node (lf 828755251310133384) (lf 107214061240366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477224663142154308) (lf 7822284261949826400280) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1007723) (lf 1008908577555415098) (lf 1007723) (lf 1007723))) (node (node (lf 117108257235091) (lf 3277149) (lf 882795695508586532) (lf 117108257235091)) (node (lf 1466515) (lf 1135014321366990912) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 7084360458003596869660) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1144037459111051360) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 107212585435160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8254873627) (lf 136352529055856) (lf 8254873627) (lf 8254873627)) (node (lf 745499) (lf 1134993975838375966) (lf 745499) (lf 745499)) (node (lf 16980599003) (lf 1048627) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335431) (lf 3211535) (lf 9933160468) (lf 1335431)) (node (lf 99517145063587) (lf 1144000076588236828) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575905) (lf 136349106503752) (lf 4362575905) (lf 4362575905)) (node (lf 13134604257418382180388) (lf 9372080991117006307372) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1216014783430647814) (lf 3440955) (lf 8191246159524894654478) (lf 1216014783430647814)) (node (lf 4094009381) (lf 107214463893556) (lf 4094009381) (lf 4094009381)) (node (lf 1925327) (lf 9298275989428408090648) (lf 1925327) (lf 1925327)) (node (lf 13429788193594314407980) (lf 1135012667535720512) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2080579607) (lf 3408231) (lf 936857582734803014) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 963886877818667092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 1008892084880998428) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 1112497968739041288) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 116557897359444) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 1008889889079164952) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510256157) (lf 8265006128515753967656) (lf 6510256157) (lf 6510256157)) (node (lf 8389566525) (lf 1071964475467087940) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 14898937888) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 107213658587176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 138548129792112) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8265096203806836424750) (lf 1892455) (lf 1892455))) (node (node (lf 13959831694) (lf 3342661) (lf 8191201126827155750932) (lf 13959831694)) (node (lf 7449468943) (lf 864793392365174842) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 756690504137375772) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 9298276011418640646208) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564839) (lf 117657073221718) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248672326) (lf 1116978477548830748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549845) (lf 1466400) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592731) (lf 878294296514854936) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 1134992877669023772) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 1116985074618597416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 129751499767816) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4765048839) (lf 3326241) (lf 129754989428796) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 878307491996762156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 6346436649659320827928) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999657) (lf 9150449850652492824628) (lf 16711999657) (lf 16711999657))) (node (node (lf 15944596496403) (lf 3244369) (lf 882808885621522464) (lf 15944596496403)) (node (lf 4362444841) (lf 107215269199936) (lf 4362444841) (lf 4362444841)) (node (lf 16040714383) (lf 8486276978811053899804) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696787118) (lf 138546787516488) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 828746454143238280) (lf 3219847) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639529) (lf 1144037459983581280) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 9371720695450234617886) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623476) (lf 16577511494) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528777241) (lf 107212585173016) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971869) (lf 954857688666898476) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338129) (lf 9371756731943835041836) (lf 6510338129) (lf 6510338129)) (node (lf 70927023743073) (lf 8707754990291166740488) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548871) (lf 3326211) (lf 130851414065166) (lf 548871)) (node (lf 55528088969251) (lf 954870333855924252) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 1135009370343440442) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 9371900847131911159852) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3424565) (lf 14899216478) (lf 92919001391241)) (node (lf 7181131823) (lf 1035935128356700206) (lf 7181131823) (lf 7181131823)) (node (lf 876623) (lf 9298023787849274884120) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 9298167921729048674362) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3211615) (lf 8707863092075386617892) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 116561319460936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102157552558725185994768402) (lf 9297996768450533867548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007251) (lf 1117018059967430756) (lf 2007251) (lf 2007251))) (node (node (lf 2214830107) (lf 92368641548328) (lf 2214830107) (lf 2214830107)) (node (lf 138001528610971) (lf 139651063988336) (lf 138001528610971) (lf 138001528610971)) (node (lf 6107586587) (lf 7084324435803647606824) (lf 6107586587) (lf 6107586587)) (node (lf 17114816699) (lf 882803942785318926) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597579) (lf 3326223) (lf 107762474844186) (lf 1597579)) (node (lf 99517413531813) (lf 878307491057238046) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241696) (lf 1026937272937513044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307497681093) (lf 7822284274044454305838) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96216999387271) (lf 3326269) (lf 8781713106670514438158) (lf 96216999387271)) (node (lf 12617883812) (lf 1008913530995081268) (lf 12617883812) (lf 12617883812)) (node (lf 1925339) (lf 7084261378811794538524) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 9371900858127027437632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3178861) (lf 8707863116264642429008) (lf 10268893331)) (node (lf 417831) (lf 1026937272601968724) (lf 417831) (lf 417831)) (node (lf 12544308434414017740820) (lf 8265096193911231774748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 12013649934) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 123158389719136) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 1143997877900525592) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567305452923551772) (lf 9298023796645367906344) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 139104664527037) (lf 1062963868517138483) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3162395) (lf 103365099356196) (lf 13221666949)) (node (lf 6912548903) (lf 92368305782824) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 1144052853481914492) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 9298167915131978907694) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1543675923) (lf 3293511) (lf 7674737328758622568468) (lf 1543675923)) (node (lf 131404458745999) (lf 963872584167505978) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 756690506821730332) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 1144030862041055304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330320810210796666888) (lf 3473779) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2023591) (lf 1135024766928781398) (lf 2023591) (lf 2023591)) (node (lf 14967038163) (lf 9372062967922403770396) (lf 14967038163) (lf 14967038163)) (node (lf 16443416757) (lf 12013830180) (lf 16443416757) (lf 16443416757))) (node (node (lf 999886538786652302) (lf 878300893584719896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021045) (lf 774711504548495400) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 9372062974519473537064) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 8707502788712033533960) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 114362363281476) (lf 13355786375)) (node (lf 3825541157) (lf 94567329038380) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 7084324427007554584600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15436906664) (lf 98963563282484) (lf 15436906664) (lf 15436906664))) (node (node (lf 29139004497941) (lf 3162451) (lf 936857579513495584) (lf 29139004497941)) (node (lf 1369129474180087848) (lf 963877535526600768) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12396716473473078771784) (lf 9371720694350722990108) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946257) (lf 1144052852273938504) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 125357412712548) (lf 12416622745) (lf 12416622745)) (node (lf 16711852185) (lf 810734799177547806) (lf 16711852185) (lf 16711852185)) (node (lf 2040053) (lf 16577593424) (lf 2040053) (lf 2040053))) (node (node (lf 10625756950164884652056) (lf 1135014318682636312) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 1135001673762045996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 9297996777246626889772) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590881) (lf 8707800026287440527368) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 90169885884436) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1026927927893983260) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 105562780860480) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 9298167914032467279916) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 756688309476966532) (lf 3359031) (lf 5682263785514463297550) (lf 756688309476966532)) (node (lf 1342130966965354530) (lf 1116999921649516590) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1486246157188972610) (lf 1143997876692123672) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68727060930667) (lf 1144016568390123578) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525670533) (lf 3342687) (lf 8781532987974186729532) (lf 117108525670533)) (node (lf 103916265447589) (lf 126456924258376) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 7896071240443822080028) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 9372081032898448162936) (lf 2023603) (lf 2023603))) (node (node (lf 4093911069) (lf 98965711314996) (lf 4093911069) (lf 4093911069)) (node (lf 1126003273486450842) (lf 1144050657881211000) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14698569883) (lf 774711502401011752) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 103366105989152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 129752707727386) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1134993976845107230) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567420) (lf 1026943870007279712) (lf 12953567420) (lf 12953567420)) (node (lf 15906676901) (lf 9298023799943902789678) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3440961) (lf 8781343814799604269076) (lf 7600770206283894702214)) (node (lf 1433647) (lf 98965375549492) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 8412426952121298173980) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598604) (lf 9298167925027583557696) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546515) (lf 3309933) (lf 8781713150650979549278) (lf 10671546515)) (node (lf 1515699) (lf 116561319690324) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 9298113862040845713436) (lf 16443416773) (lf 16443416773)) (node (lf 7852564565) (lf 12013699092) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882882575) (lf 136352529252472) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 810733704497758236) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 1134999473396187176) (lf 1826911) (lf 1826911)) (node (lf 139105000063164) (lf 84671522357256) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1006706695) (lf 3326235) (lf 122056797306916) (lf 1006706695)) (node (lf 11745435815) (lf 1134999474403246120) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 6420169582758764707864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 9372062977818008420398) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3162443) (lf 882790193923620890) (lf 10134659219)) (node (lf 130854635823246) (lf 102263910432826) (lf 130854635823246) (lf 130854635823246)) (node (lf 14966989007) (lf 6420241642551826022428) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 1135030259721961544) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428900450345582600) (lf 3375481) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543157) (lf 1026943873429831776) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 756691603649003550) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 16577429564) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140077751713934) (lf 107212584845336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 1008898685172187176) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8264925065921484406828) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 999873890375434248) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13154385988) (lf 13355901063)) (node (lf 10920724715757726105608) (lf 1116999921515298860) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 963883583311200390) (lf 9371720692151699734552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1135006070466281524) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 114357799878688) (lf 83417800140907063963435012)) (node (lf 1369155863667114024) (lf 1026927930309902400) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1513271053890756680) (lf 7895990175650529263644) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584211025) (lf 9298185950421209350228) (lf 7584211025) (lf 7584211025))) (node (node (lf 10404369013426366930962) (lf 3441023) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 1144039659006836836) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 864777997390446622) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 15838576691) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516209176) (lf 756690508633669660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 1008901983707070510) (lf 1564735) (lf 1564735)) (node (lf 8657838113) (lf 9150449846254446313516) (lf 8657838113) (lf 8657838113)) (node (lf 70926889394241) (lf 999873892657643528) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 114359142055956) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1116978478823964700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 116557896908872) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426180) (lf 1135001672419770412) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1269899) (lf 3506487) (lf 8707601871202370748430) (lf 1269899)) (node (lf 499757) (lf 1144021519413788718) (lf 499757) (lf 499757)) (node (lf 1925325) (lf 9298167903037351002136) (lf 1925325) (lf 1925325)) (node (lf 68727060930605) (lf 1026926274868215872) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 8781713136357328388164) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 136352529055816) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 864776897878818844) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 9127780360) (lf 1859795) (lf 1859795))) (node (node (lf 12617752730) (lf 105562781081664) (lf 12617752730) (lf 12617752730)) (node (lf 35738222026797) (lf 756688309945958424) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402715) (lf 783718698971414568) (lf 8389402715) (lf 8389402715)) (node (lf 8658067565) (lf 936847139790258212) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 12616957984) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 810740301231980584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1135030261064368224) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 95665028399150) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 114908697059465) (lf 3195205) (lf 7231862348601457147924) (lf 114908697059465)) (node (lf 909359) (lf 1135006071473012788) (lf 909359) (lf 909359)) (node (lf 1695823) (lf 6346436651858344083484) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 9371972915721065496640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 3260783) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 1135023667417153620) (lf 2023609) (lf 2023609)) (node (lf 1098995421161226388) (lf 1008892085954936860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 12013748250) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 139651064135806) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 1008892088102420508) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364451415) (lf 1008898683024703528) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023726687) (lf 107761266884616) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3211553) (lf 107764756545596) (lf 1543626759)) (node (lf 15503515811) (lf 878297596391964716) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 702645112269930520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 864790089333997620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3293515) (lf 891802890870751264) (lf 14161207443)) (node (lf 7583686701) (lf 1135014320964337722) (lf 7583686701) (lf 7583686701)) (node (lf 16040714439) (lf 774704902646890524) (lf 16040714439) (lf 16040714439)) (node (lf 140203773255855) (lf 1144039658134208584) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 1117015862219309152) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 7084324430306089467934) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 16577495108) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 1008913529116033048) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 1144006673993547816) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 7822230229749414133804) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 8781388844198808289288) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3326251) (lf 130855172161606) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 1144021519279570988) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 9297942723055982067736) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960547) (lf 864793390553235514) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980840616371454885892) (lf 3539287) (lf 7231970443788607258660) (lf 83418980840616371454885892)) (node (lf 417811) (lf 107215269527616) (lf 417811) (lf 417811)) (node (lf 114912791199888) (lf 9150368772665060474908) (lf 114912791199888) (lf 114912791199888)) (node (lf 8657969233) (lf 1144031961552912470) (lf 8657969233) (lf 8657969233))) (node (node (lf 6862900449933387776138) (lf 3211649) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 1135033563021803622) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 1144001175227007006) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 15972810803) (lf 8523833435) (lf 8523833435))) (node (node (lf 811043) (lf 810733704162213916) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 98965710766132) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 94565516771372) (lf 1859683) (lf 1859683)) (node (lf 70926084087873) (lf 9529720846) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 114358739402766) (lf 286725)) (node (lf 1351717) (lf 85771235688476) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 102264245649466) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 8412670155297269645356) (lf 15772475619) (lf 15772475619))) (node (node (lf 84122371432583) (lf 3326257) (lf 13959692368) (lf 84122371432583)) (node (lf 3959808045) (lf 954870335063883822) (lf 3959808045) (lf 3959808045)) (node (lf 1477224663142154248) (lf 8265006119719660945432) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040960235) (lf 102262098165818) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 3293533) (lf 8191246171619522560036) (lf 117108525670547)) (node (lf 1482805) (lf 1144019867797536832) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9297969746852769595420) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 9298276029010826690656) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 85771571781660) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 138547794247792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 1144001175227334686) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 1466496) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3244303) (lf 10335027226) (lf 1597575)) (node (lf 99517413499043) (lf 1144021518205829148) (lf 99517413499043) (lf 99517413499043)) (node (lf 8657575997) (lf 138548129792072) (lf 8657575997) (lf 8657575997)) (node (lf 15906676963) (lf 810743595270570030) (lf 15906676963) (lf 15906676963))) (node (node (lf 1216014783430770703) (lf 3522875) (lf 8707754993589701623822) (lf 1216014783430770703)) (node (lf 7315234853) (lf 954862086377865268) (lf 7315234853) (lf 7315234853)) (node (lf 1695883) (lf 6346391615862070296604) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 1144019866924679232) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838675991) (lf 3424615) (lf 8781713137456840015942) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 963886881576763476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 1026906483658915868) (lf 5704818709) (lf 5704818709)) (node (lf 8389599349) (lf 936847137911209992) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165851) (lf 116561319952468) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 83572548304920) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402653) (lf 8412580081105698816040) (lf 8389402653) (lf 8389402653)) (node (lf 8389500989) (lf 1112519962998456388) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 15838576672) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 954870334661230632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 139647641436272) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 9298113871936450363438) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 114358941237384) (lf 3162439) (lf 8781496937186935144468) (lf 114358941237384)) (node (lf 7449468943) (lf 878307492936286266) (lf 7449468943) (lf 7449468943)) (node (lf 6375989319) (lf 7822176177757792567324) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 9372062987713613070400) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619768329) (lf 3359091) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 117660831318102) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 1134992876326748188) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 974880) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 774702708119928856) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 1144000076923781148) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 1134999473396514856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824383) (lf 130851011411976) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 130854501072956) (lf 9597689991)) (node (lf 1384489) (lf 107213927022636) (lf 1384489) (lf 1384489)) (node (lf 47833655336967) (lf 6420241640352802766872) (lf 47833655336967) (lf 47833655336967)) (node (lf 16711983273) (lf 9298023803242437673012) (lf 16711983273) (lf 16711983273))) (node (node (lf 29138736029715) (lf 3260753) (lf 1062952873400696864) (lf 29138736029715)) (node (lf 7583670313) (lf 954868683447631936) (lf 7583670313) (lf 7583670313)) (node (lf 1712209) (lf 774704905331245084) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 139646433361992) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1144037463741677664) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 7084333437505344225310) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 13959299123) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293661) (lf 1116976279800709144) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 1008900884195442732) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838175) (lf 7084387488397454164012) (lf 8657838175) (lf 8657838175)) (node (lf 70927023743041) (lf 8781541966586139164680) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 9530507278) (lf 286739)) (node (lf 29140078338083) (lf 963856091493089308) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114341567) (lf 105562780532800) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 8412724198492798189612) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 6198790635083801870468) (lf 3473717) (lf 130857722298476) (lf 6198790635083801870468)) (node (lf 1342104577880981538) (lf 95666840666158) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745539) (lf 9371810764144247308312) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 9298185936127558189114) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3277151) (lf 8781713118765142343716) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 117660831105096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9371783744745506291740) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1135043453861691504) (lf 2007219) (lf 2007219))) (node (node (lf 1946378261) (lf 94567664803884) (lf 1946378261) (lf 1946378261)) (node (lf 855787295844221082) (lf 1135043454868357240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070931) (lf 774711499716657192) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 98416223059988) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3391763) (lf 108861986488346) (lf 1335443)) (node (lf 95119098552453) (lf 963857191004717086) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 116557897138260) (lf 106115624304824) (lf 106115624304824)) (node (lf 125909316706469) (lf 8265006131814288850990) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96217938927759) (lf 3350935) (lf 693635708623208468) (lf 96217938927759)) (node (lf 15839109284) (lf 1026919680415924276) (lf 15839109284) (lf 15839109284)) (node (lf 1794187) (lf 711654507863588892) (lf 1794187) (lf 1794187)) (node (lf 139104127590605) (lf 963875880890449984) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671562903) (lf 3195245) (lf 999913475076243536) (lf 10671562903)) (node (lf 516135) (lf 1035944471856726100) (lf 516135) (lf 516135)) (node (lf 14295916741) (lf 8412670146501176623132) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 9530433550) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 9664815216) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 756690508969213980) (lf 35738221977629) (lf 35738221977629)) (node (lf 1567320846489042972) (lf 9371810772940340330536) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 139105000128748) (lf 1062963869255565392) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13221798021) (lf 3195163) (lf 107763145932836) (lf 13221798021)) (node (lf 6912532515) (lf 107213658914856) (lf 6912532515) (lf 6912532515)) (node (lf 55531042021381) (lf 5829873772398985314328) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012120989734) (lf 1116988373153480750) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1812111379) (lf 3342663) (lf 8781541973183208931348) (lf 1812111379)) (node (lf 104465350049934) (lf 963877535123947578) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989263) (lf 9150341751067296202780) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 1144031961552699464) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10330428900450345598996) (lf 3506547) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023575) (lf 1144031962425442390) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 9372080982320913285148) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040562678857908) (lf 11006828580) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552459926) (lf 864774700667502616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 783718703803252776) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862863) (lf 9372080988917983051816) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 8781289765007005958152) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 122058944790596) (lf 10134610055)) (node (lf 2751766537) (lf 94565516730412) (lf 2751766537) (lf 2751766537)) (node (lf 98531217821735768159698950) (lf 774702703623634968) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750888) (lf 1144013269854912564) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 46731190542357) (lf 3227987) (lf 1062958370958917664) (lf 46731190542357)) (node (lf 1369155862459154472) (lf 1008911878976176192) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1513262256791076936) (lf 6862972507520915324956) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7584211053) (lf 8412724220483030745172) (lf 7584211053) (lf 7584211053))) (node (node (lf 10404224882845128286226) (lf 3359103) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 1117018061242564708) (lf 16711622837) (lf 16711622837)) (node (lf 16711950489) (lf 810734801861902366) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 14898937907) (lf 16712114361) (lf 16712114361))) (node (node (lf 87046201075363972919820312) (lf 1143997877564981272) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401632412) (lf 1144008873016803372) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 864785691287486508) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 936823497874341896) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 103364025614356) (lf 1106053)) (node (lf 55528894308389) (lf 1035913685531148316) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 1116998270368809024) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918501) (lf 9371954890327439704108) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 756688309946753158) (lf 3408183) (lf 666610812324053006) (lf 756688309946753158)) (node (lf 1342130966965370914) (lf 1135002772938129454) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695949) (lf 954846691403137048) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 954868679756546112) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 882808889648119868) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 9329049672) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 8265006121918684200988) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 2023475) (lf 2056419) (lf 2056419))) (node (node (lf 4093878293) (lf 107214464483380) (lf 4093878293) (lf 4093878293)) (node (lf 1126004372998078618) (lf 1144052853146370172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 9150359772062875484200) (lf 16846119067) (lf 16846119067)) (node (lf 8389615725) (lf 114361222430752) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1089541) (lf 3195157) (lf 130852219371546) (lf 1089541)) (node (lf 125906229502117) (lf 1135014319085289502) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953567416) (lf 1035951069262037088) (lf 12953567416) (lf 12953567416)) (node (lf 16443547845) (lf 1008901980485648430) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842263877932630150) (lf 3522881) (lf 738671705165398036) (lf 7600842263877932630150)) (node (lf 385063) (lf 107214464221236) (lf 385063) (lf 385063)) (node (lf 15906513101) (lf 711654510547943452) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930598572) (lf 9371954901322555981888) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 3342701) (lf 1071986462277091436) (lf 14429642899)) (node (lf 1564857) (lf 1117009265149542484) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 8265105201110486532124) (lf 14295802005) (lf 14295802005)) (node (lf 7852564533) (lf 9933086740) (lf 7852564533) (lf 7852564533))) (node (node (lf 52231030431759) (lf 138548129915004) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 864776900026302492) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 1144006672785145896) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703804) (lf 9127067656) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 129753378816036) (lf 1543577607)) (node (lf 11342766215) (lf 1135014319756378152) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276964839618) (lf 7084252369413516525592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 7084387492795500675124) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3195211) (lf 936833390257373210) (lf 10403094675)) (node (lf 1071961176664227982) (lf 107214866874426) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 6641602571436743295004) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 1144037459110920264) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 123154631360608) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 756691606333358110) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 13153894451) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 954846693215076376) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 92368641327144) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 783720900679024684) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 1062924286098145288) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 114362497499206) (lf 13356032135)) (node (lf 92919941079177) (lf 1135001673426501676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177349128326) (lf 783709902878392344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 1144013269855240244) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 122054381387808) (lf 83418980732527781374738436)) (node (lf 434227) (lf 1035933476740448320) (lf 434227) (lf 434227)) (node (lf 123709085556881) (lf 8264925057125391384604) (lf 123709085556881) (lf 123709085556881)) (node (lf 70926084186193) (lf 1117009263874408532) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416524441) (lf 1144039662764933220) (lf 12416524441) (lf 12416524441)) (node (lf 136353804877976) (lf 1008893184392626206) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389615723) (lf 15839158380) (lf 8389615723) (lf 8389615723))) (node (node (lf 1335331) (lf 774704907143184412) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 95667176210478) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 9298023798844391161900) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926621089889) (lf 8781713103371979554824) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 122055723565076) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1116999920441557020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592289) (lf 123154966773832) (lf 4362592289) (lf 4362592289)) (node (lf 13134604257418382426148) (lf 1144008871808729132) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1171471) (lf 3522871) (lf 7674728318260832927758) (lf 1171471)) (node (lf 892973) (lf 864790093830291508) (lf 892973) (lf 892973)) (node (lf 1679499) (lf 1116976278525575192) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 1035933474257174592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957683957892) (lf 3506533) (lf 1071964472044535876) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 138551552344136) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933445) (lf 9150449837458353291292) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 16577003528) (lf 1859763) (lf 1859763))) (node (node (lf 103364630364308) (lf 107215269789760) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738222026781) (lf 774702708455473176) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389353557) (lf 837761894499958824) (lf 8389353557) (lf 8389353557)) (node (lf 70926889492541) (lf 882808893070671932) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 13153894432) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 878300894658461736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1144037460319125600) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 1116988373153153070) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731948680) (lf 3227973) (lf 738671711339446292) (lf 9731948680)) (node (lf 3154436111) (lf 1135014320561684532) (lf 3154436111) (lf 3154436111)) (node (lf 5436465223) (lf 6420223628153316507676) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413527748780) (lf 1116998268758130752) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1144030862913814612) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 9150593952646429409308) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 10335739930) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076311) (lf 702645114081869848) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 1026906486611935260) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451359) (lf 9150593959243499175976) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 108860778528776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3244321) (lf 108864268189756) (lf 2617368583)) (node (lf 11745419399) (lf 878300894926897196) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 7084261376612771282968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 7822284277342989189172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3342667) (lf 999889283538255904) (lf 14161240211)) (node (lf 4362461225) (lf 1144016569262653498) (lf 4362461225) (lf 4362461225)) (node (lf 13893165199) (lf 7822194192156302082076) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696983758) (lf 126451354222664) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268876937) (lf 3506553) (lf 10268876937) (lf 10268876937)) (node (lf 4362543129) (lf 1117015865977405536) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 774706002158518302) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 13288128563) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 1026904287253135384) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 783720902826508332) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 8264952087519248678956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808625) (lf 7305793433487435923464) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9740205143286557491204) (lf 3178801) (lf 13288603718) (lf 9740205143286557491204)) (node (lf 12416524453) (lf 878300895061114926) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 9371729699350954491928) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 9150449853951027707962) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371656237060) (lf 3178845) (lf 8707709969688055742500) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 1116998270033264704) (lf 1482931) (lf 1482931)) (node (lf 1008921229322190992) (lf 9297942725255005323292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958563) (lf 9298185957018279116896) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 3277185) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1144040758518464614) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1008893185466564638) (lf 778331) (lf 778331)) (node (lf 8523833403) (lf 15973376110) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 878300893853155356) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1008905282241953844) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 1135001672419442732) (lf 6913040483) (lf 6913040483)) (node (lf 116061638510497148122693696) (lf 90169483231246) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 122055320911886) (lf 155655)) (node (lf 24741763391523) (lf 107212853280796) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 1008908580776837178) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 9150539918246993887276) (lf 15504007331) (lf 15504007331))) (node (node (lf 84122371432581) (lf 3375413) (lf 129757271130206) (lf 84122371432581)) (node (lf 7181033517) (lf 1026927929101942830) (lf 7181033517) (lf 7181033517)) (node (lf 1477224663142137864) (lf 864774698855563288) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906726115) (lf 1144016568389795898) (lf 15906726115) (lf 15906726115))) (node (node (lf 86321931657349) (lf 3342685) (lf 8707755005684329529380) (lf 86321931657349)) (node (lf 31339638464533) (lf 1144021520621748288) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 7084387479601361141788) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 9372063005305799114848) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 86871082819614) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 138551552344176) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 6420241649148895789096) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 1048695) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204363) (lf 3260687) (lf 90170288537626) (lf 1204363)) (node (lf 125905692565667) (lf 810734803673841694) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 139647641436232) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789637) (lf 837765193034842158) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 936826796409225230) (lf 9961593105864873598982)) (node (lf 7315365933) (lf 954870335466537012) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 6420178592157042720796) (lf 1794243) (lf 1794243)) (node (lf 13429788193594314358828) (lf 954868681635692608) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838725143) (lf 3457383) (lf 1062958372301406278) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 1008922874092453972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 85769423749148) (lf 7852433429) (lf 7852433429)) (node (lf 8121131109) (lf 1112503466297262088) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022421519) (lf 117657408987222) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 1116976280136253464) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389304349) (lf 864783494948585512) (lf 8389304349) (lf 8389304349)) (node (lf 114852675792889672658419772) (lf 936857586157355078) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 15972810784) (lf 13221568645)) (node (lf 1368103) (lf 1008898684836642856) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 1135043455203901560) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 1008901981559586862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13959831688) (lf 3211591) (lf 8707745989688981749780) (lf 13959831688)) (node (lf 61026049777679) (lf 107214866546746) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 8264898035527627112476) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 9372081002112122585152) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 1117010364661170262) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 1144000075715706908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 2023456) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592719) (lf 878297595049787416) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 783713206245113886) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424395685918) (lf 1144006672785473576) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578693311) (lf 9127854088) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 12617515068) (lf 10134560903)) (node (lf 22542605918217) (lf 1008900883859898412) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848834) (lf 6641602569237720039448) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16644882660) (lf 9371810779537410097204) (lf 16644882660) (lf 16644882660))) (node (node (lf 46730922074131) (lf 3293521) (lf 936856480001851424) (lf 46730922074131)) (node (lf 7583834157) (lf 954870336271843392) (lf 7583834157) (lf 7583834157)) (node (lf 53331750412361) (lf 9150359765465805717532) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 1135043453861691464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 1035953267949748324) (lf 12953526453) (lf 12953526453)) (node (lf 16711950549) (lf 783713204097630238) (lf 16711950549) (lf 16711950549)) (node (lf 1693419988264583224) (lf 13960110160) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53330676293657) (lf 1116999920173121560) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 94567664582700) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338081) (lf 7822257251347178405932) (lf 6510338081) (lf 6510338081)) (node (lf 70927023611969) (lf 891787501600555016) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 84672327663636) (lf 548883)) (node (lf 55528894275619) (lf 1008913529384468508) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 1008911879311720512) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 1008900882047959084) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 684626317392527492) (lf 3506485) (lf 15838740588) (lf 684626317392527492)) (node (lf 1342130966160048162) (lf 107214061568046) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876611) (lf 1008889885857742872) (lf 876611) (lf 876611)) (node (lf 1941613) (lf 1116994970223247418) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3293535) (lf 7305793462074738245692) (lf 117108257235077)) (node (lf 93091568007182266614972436) (lf 123158389325896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 864776895194464284) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 1144050653250650224) (lf 2056439) (lf 2056439))) (node (node (lf 4093878299) (lf 107213927612460) (lf 4093878299) (lf 4093878299)) (node (lf 1126004373065261234) (lf 1135043458626453624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846151899) (lf 7822194198753371848744) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 882803943187972116) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3490067) (lf 114359544709146) (lf 1597587)) (node (lf 125905692598437) (lf 86870747643934) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 1135023663994601556) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 864786793483468846) (lf 16443613413) (lf 16443613413))) (node (node (lf 113810124972175) (lf 3375425) (lf 7231817312605183361044) (lf 113810124972175)) (node (lf 15839232173) (lf 1026927929504596020) (lf 15839232173) (lf 15839232173)) (node (lf 1925259) (lf 7895918118056491204636) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 1008911877164236864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893319) (lf 3244397) (lf 8781713142954398154832) (lf 10268893319)) (node (lf 516119) (lf 1035944475614822484) (lf 516119) (lf 516119)) (node (lf 14295916693) (lf 954848890426392604) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 16577052686) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030448159) (lf 13087408240) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723839311925) (lf 774704907478728732) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567320846086340636) (lf 1008898681950765096) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1139548161054703804) (lf 78074452492296) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 882795696851320965) (lf 3277083) (lf 108862657576996) (lf 882795696851320965)) (node (lf 6912598055) (lf 1116985075893731368) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 6198808653873847435288) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911075) (lf 1135002771931398190) (lf 16040911075) (lf 16040911075))) (node (node (lf 5570207763) (lf 3457353) (lf 8191291198819703324692) (lf 5570207763)) (node (lf 130854635823270) (lf 1008908580441292858) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449731087) (lf 9297915703657241051164) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 123152819290184) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 1144031966183538774) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134423) (lf 6420223629252828135454) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 16577232932) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 878307490654584856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 864783497096069160) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 7084333445201925619756) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443547838) (lf 639585922467348488) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 129755526299716) (lf 11208351879)) (node (lf 31338833158153) (lf 107213927350316) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 7822194189957278826520) (lf 127008023044231) (lf 127008023044231)) (node (lf 16644882600) (lf 9298167918430513791028) (lf 16644882600) (lf 16644882600))) (node (node (lf 46732801155093) (lf 3391829) (lf 999913472794427424) (lf 46732801155093)) (node (lf 1369155863667130412) (lf 1008913531800387648) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1513271052884099144) (lf 7084333436405832597532) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084202577) (lf 1008922872280514644) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 1117018065000661092) (lf 12953526441) (lf 12953526441)) (node (lf 136354475983060) (lf 864777994706092062) (lf 136354475983060) (lf 136354475983060)) (node (lf 2039993) (lf 14899634270) (lf 2039993) (lf 2039993))) (node (node (lf 10625756967207516225564) (lf 1144021517937393688) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 864786795630952494) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838161) (lf 8265006130714777223212) (lf 8657838161) (lf 8657838161)) (node (lf 70926889525345) (lf 8707863076682223829000) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 107762072190996) (lf 1138821)) (node (lf 55528894341157) (lf 85771236016156) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1135012668878323776) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 9371972904725949218860) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 756688309946753156) (lf 3424567) (lf 7674512145478718750734) (lf 756688309946753156)) (node (lf 1417261) (lf 1135014320159031342) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 1008889886931681304) (lf 1679555) (lf 1679555)) (node (lf 68727060930661) (lf 963875879145504832) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 8191246189211708604484) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 13087146056) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 8412580074508629049372) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 9127223304) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186389) (lf 102264246198330) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868826) (lf 9297933724652820332584) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615677) (lf 882803944261713956) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 10335813658) (lf 1409359877)) (node (lf 125905692565637) (lf 878296496611885096) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953551032) (lf 123154966904928) (lf 12953551032) (lf 12953551032)) (node (lf 16443547813) (lf 1026916379263565870) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574581174410) (lf 3547567) (lf 882786895388737556) (lf 7600842271574581174410)) (node (lf 516143) (lf 1116991672963498036) (lf 516143) (lf 516143)) (node (lf 15906480325) (lf 9150296715071022415900) (lf 15906480325) (lf 15906480325)) (node (lf 1067481769849749676) (lf 1026926275673751616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 3162479) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 1117009268907638868) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 9371909845535072895004) (lf 16443416725) (lf 16443416725)) (node (lf 7852433461) (lf 16577101844) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664234464075638292494) (lf 138551552508028) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 68723570810925) (lf 85771571232796) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 8265096200508301541416) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104597409980) (lf 90169080578056) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 130852890460196) (lf 2617319431)) (node (lf 15503532199) (lf 1144006673658003496) (lf 15503532199) (lf 15503532199)) (node (lf 954875284410613892) (lf 8264843990133075312664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 8264979113515059462196) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3244363) (lf 8781541976481743814682) (lf 14161191059)) (node (lf 3154485289) (lf 1116994971498381370) (lf 3154485289) (lf 3154485289)) (node (lf 14027448463) (lf 6862963500321660567580) (lf 14027448463) (lf 14027448463)) (node (lf 140203773485231) (lf 125351842578504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893333) (lf 3424633) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 123152819290179) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 6641602572536254922782) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 13154803780) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 954870333587488792) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 1116985076229275688) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 6862999537914772619308) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841393) (lf 1071931485487104008) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1122313) (lf 3244331) (lf 122059079008326) (lf 1122313)) (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 783709905562746904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 864793387868880954) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371656237074) (lf 3473751) (lf 1071986461069115424) (lf 83418980840616371656237074)) (node (lf 483379) (lf 1035935129564659776) (lf 483379) (lf 483379)) (node (lf 123159329751244) (lf 8412499009715336232988) (lf 123159329751244) (lf 123159329751244)) (node (lf 8657969261) (lf 1144030862041284692) (lf 8657969261) (lf 8657969261))) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 126456924340326) (lf 16711622825) (lf 16711622825)) (node (lf 136354475983000) (lf 86868935376926) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615707) (lf 15838666860) (lf 8389615707) (lf 8389615707))) (node (node (lf 303139) (lf 878296495806578716) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 837768496401563700) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 9371810775139363586092) (lf 15101321425) (lf 15101321425)) (node (lf 70926621089857) (lf 81373390077966) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 129752305074196) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 1134992877333479452) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8657575999) (lf 125353990062152) (lf 8657575999) (lf 8657575999)) (node (lf 13134568224772871192612) (lf 9298276000423524368428) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1215997190170861574) (lf 3359035) (lf 8781532962685419290638) (lf 1215997190170861574)) (node (lf 4094009381) (lf 878307492533633076) (lf 4094009381) (lf 4094009381)) (node (lf 1695939) (lf 1134990677303492632) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314408036) (lf 105560633049152) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822230220957885309060) (lf 3539301) (lf 8191291226307494019142) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 139647305891912) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933397) (lf 9298023790048298139676) (lf 5704933397) (lf 5704933397)) (node (lf 1728691) (lf 882803942382665736) (lf 1728691) (lf 1728691))) (node (node (lf 12617752724) (lf 9664815176) (lf 12617752724) (lf 12617752724)) (node (lf 68723839311931) (lf 810731505474502680) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389353501) (lf 864783492264230952) (lf 8389353501) (lf 8389353501)) (node (lf 8658067517) (lf 891820490371940420) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 4630683653) (lf 3211543) (lf 13288128544) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 864783496760524840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1135032460087623780) (lf 680003) (lf 680003)) (node (lf 134705543946405) (lf 1135002771931070510) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 114358941237384) (lf 3260741) (lf 7231970434992514236436) (lf 114358941237384)) (node (lf 7449468967) (lf 1144013270727770164) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 6862945485923151052828) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1135012667536048192) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 1144030866671910996) (lf 1466535) (lf 1466535)) (node (lf 52232641470535) (lf 9371954881531346681884) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 16577151002) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014032031887) (lf 878287699444989976) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 85771571560476) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 9298167911833444024360) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 114358336749576) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3277089) (lf 114361826410556) (lf 4764852231)) (node (lf 15503581351) (lf 878304193461829676) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 711652308840333336) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 8265006135112823734324) (lf 16711999717) (lf 16711999717))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 1071946878649925664) (lf 7748434236364146507923)) (node (lf 7583686697) (lf 1144021520219095098) (lf 7583686697) (lf 7583686697)) (node (lf 16040845519) (lf 8264916049926136627228) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983726) (lf 1144040757645852744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 1135030260728823904) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 7822194193255813709854) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 13289021510) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1035911486507892760) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 864785696119324716) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 9150395803058917769260) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 7674728314962298044424) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 122059750096976) (lf 9740205152082650513412)) (node (lf 11342749833) (lf 864786795295408174) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 7084360455804573614104) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 9298023806540972556346) (lf 909419) (lf 909419))) (node (node (lf 86321931657363) (lf 3195229) (lf 7305793448880598712356) (lf 86321931657363)) (node (lf 1532083) (lf 1116999922857476160) (lf 1532083) (lf 1532083)) (node (lf 123159329751184) (lf 9371729701549977747484) (lf 123159329751184) (lf 123159329751184)) (node (lf 958547) (lf 1117015860944175200) (lf 958547) (lf 958547))) (node (node (lf 8043618172539944263818) (lf 3309953) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124059) (lf 1144040762276560998) (lf 4094124059) (lf 4094124059)) (node (lf 745555) (lf 9298185920734395400222) (lf 745555) (lf 745555)) (node (lf 17114833147) (lf 15972884590) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 837755301926486044) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 98965711093812) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 1144008871808401452) (lf 7181475939) (lf 7181475939)) (node (lf 116061638510494949099438144) (lf 103363622961166) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))))))
set_option maxRecDepth 524288 in
private def p38651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1c6875101362b6417b83fd0662224c409888712a6066c9008b851566285c39283a501d60c32900c3630ea21fa455d872b0ecd2d26274920b1692483453392050efe4804909caed0fee2d52900c3db0f661ec43a29200969313a43fa87df14962e242749213241928ce09281231692074c5195213a42613a43fa920b013600a400b877f14d60f6c1c687b324121ec40ce8ad30d5e1d1450b824116d22acc1d182152095482e9059213148e0b8c57652159166255e4ac8956a42747f427452118832152c2eb520b89d2482c906520fa41e2d8c3ea8b5ea41f1fac3ef8b94a41b48345aa87eb170948363f487f516bd2b6656c87e915a5482e2748433072e0f5c90591f515521fd4559520b89d2291c3fa8a4aa413009c00b877f0f621d0c3a2811aa40f1d043d8520596aa1f745b15203a38a25721c6c09b05fe0e32900c029002e0aac3578240a3ff0bf41b38324a3fb1fd48fdc7f915f147e6444880d12aa1d9a8fbcaa923eb0d8c3a882f50e5608448f9c767061647c68d98954a3df47bc5af87ed15d947be3f587f91601073e20581c88397072c1a281cea3db063481251cd813647328f5c96310b52b5e38a87ac83a710640e943b994362adc04d91eb07720e8c56b51eb94362adc013801713ca04540759014a3d31d143d851e78efe1ec245ac811116947962068434871b101c1c651e38e960f5c3d841d38136026409c81d2a3bf23dc493c943124d47568e5814c908b25a442249459026251438151d3a34e210a8e5c845236725a444451ad86720cd404d8099039146363c587cea167204c449833094e325bc49048f391e6452a527c0990bee02fa274d1ad09d2293c538918d2166262a8c6c7590ada159452387fb0fde28fc529840d0efe46343e750b3a16602648f150b3894a127404c91d309ed29c604c8a570fc6291c2b691df017a262a4c6d1cb216513a68d68a7109d246cc04c898d23ba47548f387e523ca2bb28f3c09916c647962b691e3a3be02fa8eec7fb0fc62c128eac99b0fca26e24c6c98d0ada46bc4dc87e3135126368ef898c9fb32a6453c828515b926d61ee819a931b026406089b90fae26d421983db05ca2632792c6b70f59261638c834e89d347748ef898523aa29c48d68f2509d2026406089a889d31fbc3b791df081a026427480990052005c21780c1130226d44cf83d707b601e44c9823b131a08447ec44e989d203044cf4f25a3be1d6c5ad857713ca15e4337867116321fbc3a3850d0c0213a403c8b8d1e4a47863bf8720a3bf007c00b8092a3bb47548e7c40d22d9463625684a5013602640158029003e005c2eb918d039126168ea840d22da26128dac655069d26c63a48326930b007c00b809323aa29c404c80bf1362103401380170ede159c21891dd022e261404c80bf1301261604c80bf236a026405f89a3239e26128eec09b004e005c1ea811b0331476e05f899aa3ab29c48d691af23a30ba44cd51b795fa1fec5ad4a71a35a129424e84fb09ee17dc8ea866f0ce21d748ed91d115fa1fc45c6877f0e821f2c3d687cf0db21abc2098a91236e29c28e8c099003e005c206916d23a1476e8d691d50cde19c4300875d094a127427b84fb095e00ac00f8b910fca2bf48eb856306e211cc21a834308121b8c32e51d9847619028ebc099003e005c8e851d5894a127427b84fb0132474e00f80170ada474604980bca39f03b47d851cda01e472e0c59010a393061c7d951c788c643328e2c80f108d2b5e5c6919f15ad074e2e981d2a2870bfc8a151c385fe1d6c3c58720a3830cf439051bf85fa0c8a193c2fd064d46f61f082aea3771dfc3d64b419682112c59151b982ba024a8a1c78b228546de1428ad6a36b01e44cf51b3a35e26c28d8c093018146be04c80c2a35b129424e8099003e005c5c091ad012602442b684f7018546b604c80bd135946ae490896f10dd46a63f38af8a34f25bc47851a58efe1f32169cfbf1f7611ec7de42d185a20d0c16951a3907203d28d0c1fd04c520e645f87b7927a20e2190c2fd06411ece3db87070f65467e17f87850725467617f838c886f0cc48b088ae886710dc19a84329b4736b46d187df1b51466e75a8f030fee3c1a8cccebd1e1a1f6c7875197881a1f3a8cac55108e5464e49788bd92a222f28c8c343085d15263ab854888eb110c23a518f97222d6c3f38afca31b04b409585d7095a00ca8c5c099016946264b08872a30f24f448151858876185c020845090f31d043904809901221e28c1c68509614606460886b922221aa8bfc58d0e4145f634286b690eb258c43a517b8586028a8bcc0a3229b453443a51778b2212c28bac04104da11f48b9c05900fd45c633f82bb051d45be2ce86a4a2db0dc421a516b8a8a23ce38188f322d325a44a348c592c223128b3c6ed0d41459633c86a0a2c70cc4443916192de224a8afc14703d5457602f80a2a2b709fc0485159896a455e26a84faa2ab10643bf9148a2a7028c245828e90432584410515192c2212a8a7c84d229b258c411486992a221a2280c4d7016913fe27f84950a010cbe194832f0855452e2828544a2931d6c2e787cea28f03fc0838032a28b1d7412b834ea287104c1ca439188261e2c1c8514189c602e289fc75b0db244f612f865ca27715640988578a27317f430e51378bfa1922116c221045a00ca3b1c7510ec5) (ReplayFast.packedGroup 6 0x484a4c9c33122c221ba490cabf01e22cf2444c15109d2073c8f791cf241d074e0e991cc839f0544274809b039e06642b480e10212057444487290e562a92444c92101320c3405e8992861b0bd43a8809b0ece25544068889061a0e5c0cd48918ea247e2408c811112124861b1835914751bfe17a830c839f05442b481cf1412158c50684e90e5227cc1b18751140a1d9c4a9881311e21bfc90b454380ee058a0e7c1cf02a2158c2b484e9013247340ae85430bf202f4490499f8eb61dfc3e54921893a129427d45438056129400f84730b6617dc52789a71316005c24e802b08ae267c4d183630a0a1ca43a8876712a62554409880d11e223bc2a1852b08fa0b4a449c921203a026c04c81ad034a424a423c11d101f0f5c21941cf839e074c4f941cf82a2158c2b484e90ea20d8c0e781d31412281450687290ece254c40988f10dff14143a886ff08c628543ae880f13e2049c8a585b30b7e288c3bf919714021fdc50b480f813602640e5812d0b9e0724511840b0fc2280237fc09b0132151c2a181270b66072c4f8438da07e40f423d9040839f05442b484e9093a005c0158457039e1fb43ea81d31446473c50041d3813606448f641cf9672287c0c8809b0a4a0634869415189d22d240e981cf0dfe224c1c683650ea2026c00f801714ae2e5439289bd0ab6289c0498b1f169a01e4092876712ba203c423815113f6066451149fb813647224dec09b03322cf45ca85a714451bfe27481d3039e0e345a48027002e03844de8a57172a1fb43928b0513f61bfc513c3650ea2156c58f8b4d00f204943b39203029d27ee04d8027002e045455f819b072e0f644f4d1f514f126f627481cf11271f743ea8b848dff045c1ea8432871b27a43ea89ec839f074c27481cf13da1f744f041cf839e074c2748a3f00f228b20e7c4e906ca224c5a48027002e1bfc4da81cf01c2045408b814f07ae0d9c2ad843108160e320e7c89309d20d9437f89b50136026452589bd029e048409191cd039e27c24dec89309d20d9437f89b503a6026c04c8a27235a102c0e4843102420e5c1ed89bd02a2064454a89fa944f0d945138a230fba285a513c0eb144e048c0ea81508dff13a41b28751108e203c4ae86ff0e521d9a37fc8930dfe26d40138017022e28245258a331549292e17e83d706ce1d1419246ff908e203c4ae84e906ca224c0e98b490ec21d443a186ff0fba1d9c3958671157e0bf41eb8367064618cc3d946ff9712156c37f49b5813626d237fc847101e2574421881311e20d943a8809b01322d0c3b381250dfe15142d985bf039628ba51fc1d309d2295c3ee8a4a945b2c7c3ee8b149383026c07689c1033a28024e0c0ed01de2c02449c1d3169213a444980e1138a27043fb87e11711270658289cd138228fa4e2c09b004e005c08b811b07c6066a4e0c3650ea2026c04c855b15c22ba403c8125029e210c4238813101e23c44ae87670dfe15142d985bf039628a2449c09b0132007c00b8893139a275451481cb0bee024c8ed4893813606643f089ed144607844e241d389d22d240e9809b14fe17dc5468893138228fc20689bd241210c40cd836714a526f64e08027002e0f741eb8ad8912713a45a481d314fe17dc2e785b30b962a344498a2d139a27544de920893ab026c0cc8a0103aa27168f691cc937b273404d89bd153a0f8c1e58a01241a2b0a4dec397004e005c18291f5022a0f9453048938efe009c00b89bd071a2b2c449874323c61ec4513839707ba0f6c08a8aba937b1dfc206809b138a4824218819b0f620d9c4de87431392473407889d4938b0e5c1eb83db139247d44e24acb8efe0264013801f002e048c449874323c61ec4049839707ba0f6c05f811513262aee5198a95a3ea27d2449c77f0eb610343e686bf15760d8c0138017212a0f741eb8117152a2b2c17a872b14661b644498a14a12b10343bf875101364824218819b0f620d9c391876712a6204c4788a95146628248a58a0c9597026c0cc83d724162a56552921b13f52a3604c801f002e1fdc8d889ac94ff1dfc3ad91970f9e0fcc2098419082e28b45468a7f139a1fdc4f04a8d947e1fdc5254a7f82460d9456587410f5a1abc53f87f715a62a545464a7f958629fc1428a60960328041f18a9c95971d4458087f7158629fc5658af096031d445698a8d16d22b2e17b82490e4e4802516ca290fee28ba490c09b0132425485c81b12159224e3a8824b0ece254c409889311e2248419886490e02151456583ff145929d64b7895283a7074c53a4a95850a29aa53ac4e9132f265c3f687e915f1265e5c287f7160121c64a1887083a713a40e9899714ea1fa45354997881a13a44cb8a95013210d419b82cc932f475c4cb521b81da47324cbc40d15760a144cb5219813602642e781ca9577026c4c0c2ff0f160e520e9c099003e005c0e98093017a26020e9c017004e074c1e983d9022a13a455d8a33242f287c3f48a1695772aec3f48ab2a41b07540b39024a4170d943a882f50e5628cc4fc89ff13e209241fe812324030cc4449881312a61d9a56cc11514a728ec4f98a3381d647320e9c4e91466074c52987e9149528ce4f487e913c1074e274840d15b2074c1b3842e871b04940918a2c83a72a54124838d024a048c51987e91686074c5174ad981320b3419b842e952b2a343f48a94871b)) (q (ReplayFast.packedGroup 6 0x211e50d87dd1445204e2ef85f8901b1d041b782fd07ae08c4191450382a200a427489b5093a00ac013801708ba140c3ee8a23167a2dcc516844b108e292c49090168a0726d425784ad094a026401380170a06068440986dd11120b4408b8a4b13d215842ef898d11262cac59e8b09101a2c8a4c6c4a5095e1b744da8a11140a288c4068a0c9127224c07680f11391204e015849d002e11743318b3516da2c6422589e91722068425684a50ac62d1c2ef85bf20d9140e04d80990a06198c518840b039204b44f445038056127400b845d136a12bc2528099004e1b741688889022e292c4c68a9913da2afc59e8b7316fa1b140778503102526364da8027002e222408b8a4b094a007c4c6881308ea199c2b089cd101a2ab45b38b2b13ba03bc8e349cd804e005c08b802b093a11744ec8a0d16462d0407690c8931b1b1c3618a88911315b43334813936a009c00b81171496009c00b811701362a845848a0513a203bc4c6480d894a00ac00f853d08f2127400b845d136a009c333856d022e292c40684630d8641ea406ca8915622cb44ef86c701de140e22590c88053204c2748151095e129424e802b003e005c0148a2922aa2c143ee8afd0cc6159c2b0866515c211cc22b8af50dba2b945748af108c61b0c22591188053204c2748151095e12b4252849d013200ac0148027003e005c0d0850315fa198c2b385610cca2b84239845715ea2b94574888915e2118c58285df089616fc88b4503902613a40a887dd160a1d6c3bf85030ab62ba4252801f005611cc5708569139a1d0c3d687b1095e1274013801713aa14bc4068a610d6e27ee1f08114901b19843128af50e42118c7af45038efe1d6c25784ad093a00ac0138ae50a062ba428c8127101a16cc4d18359153a1d143d887ad13830f8435b82fd13731894390480d95ca140c57485050056009c25685190e521d4404d89fb137219843a28af115c22a7422583590ece255440688ef0a56038407881991401140e394877f0eb61d442b185cb15c227343e7899f13f60d941a286530cc21d9c2ac8af112aa140c225880d11de14ac07089c094d7049c282854693cb47c437f481389d205443fb89e5102527a604d89c513d12986257849d0136066c3d68a5387ca1ada4f2c77f0eb612b4252809b0056009c00f89e50e8219943308b1916f211d44fd85cb0f5a2d1c31284631ebe1c8428c852f13d3074c4f449fb8efe1d6c25784a514a5279625784ad094a02640158029004e007c444866313ca4654329899e93cb2794384913f13f527a60cc8a1a93cb2db43bf84af093a27a42b4855b13ca1ec43d68b4706ba04941cb86b707c20f9455b8a1b0e6a078451dc0eb144f475437f49e98efe27a24fdc2e1152127a6257849d004e005c3d887ad0d6e0f841f2811d03a6286a4dcc77f0eb61f3c4cf833d11e3193c39048898efe199c39c85670ac214644f448138fca1fdc2748151095e129424e802b003e005c5c886630ada159c2b0866508b22c7c23a86dd16fa27b459e8b4d16e61d542fe87330a0a118c092844b0a8e446447886e91026245c30d44e989d227ec252815109d2289c3ac87390cc600ac25780290cca182404c89b90dc2105c51f44e982a222243328a61170228ec2744a6182a222243328a3b09d2298251dc4af094a02643ad840d234a28fc51d4889935222248d789ac9353129424e84f69113222424e83db07ae0f7425284f71351299e37d86f70de244ba4d4c0170052090c0a8836f0132007c21a80c306861034141808f02ba26a40e987e3144529865c887e316b528ce17a872b1465295e2a885d6948f102c21a4a3f84a60b32519c75106b247ca4dec283068610d24dcc77f0f9a47043bf84ad094a267c90887cc9113054444482fd06d21d141918231045612bc24e86b70f65222604d919f02a212bc25684a5093a02640158029004e005c4448a3f06ee1ce4332845709ee295c4dc8a3316aa2acc5698b31162a2da44de844b148e29ac1d0821721f528ce252849d09ee28cc52389bd15da1f945b14a578e721d64331877f13d214642a58a538f9e267c527c4170dc1291e155842f081a26e2519c017093a00ac22b809b233e12bc01486b704861ebc519877f0fc629e45b98b1f15ba2afc59e83a10d32112c8884a3f82a2289c1b78a47147e2d6c3f18a15172128fe0a88a2706de28fa523c151144e0dbc5c08a3f942a13a2513ca2716aa47ec5c04a27a36e289c3fa8aec947719843704a33893a12bc35b8acf15522d545a88a67042e0e8434c90fc944f1fdc3fc8b549113026c0cd888893f726f457689fb16c526f68ee91a9171126e604c827f018226a44dc87e3135922263a1809b233e22248f389bc942b103421749e98eb6198c33286090e420cf419f87cd059a1b824dec151095a129401380170866463c2b5855d022a175433189e9137a2bb44fdc7e516a927a6252801f005611cc56e8abf14462d3458f89ed16fa0e8c0758463218126f63f189e116862acc50b8ad301d616d41d190c2934f18c422c48898e861ec43bf84e9a40a1fd43ef8b88839f1b8433086b682a313a40a891fd039d054627481cf111205448e7880f0fbe295c2198abf072e0f6c4f449a38ea21ca48a5876714ea23c20e7c889039e05442748a47134648141b8840d08620e5c1ed83d723ee299a4d1c4e9039e) (q (ReplayFast.packedGroup 6 0x201a464c9511191234e4b088d2912b258444a480392c2200a475c961126d236e4b089088e07253c38148d9929a1c0a46bc9490e0523564a587028a1723b428548d391d6142a249c8d90925226e46b849291332354249489791b6124a44ac8d309250cc644d833090832264198483f912e0cc2418c895066104a64208128905f20fc09440d1905e0342416c83101a1201641680d080272014009480b9016004a403c8070025200e4018012a27b13248ae49d988822762897c75b2349177622085dca22f1d6c8cb417f813605fa0bdc09b02f5060604d81808307026c0c14479888611e2238c44308e102c604c80b0a22b02648a040b9813202e23e5c75b0f950e5617f839487270bfc1c947d38eb61f4a3e6c75b0f9905f604d817c8a33111428c44578882115a3e8c75b0fa1037e18180de864b0bf419251118eba44f232ec75d0cb911de221847688e7110c2394609888e182222ac44108a91176220845c88b7110422d445988821162101c301040502de04c80b6816702640594501813214022acc75f0ab102d627180b495bb135c56e490d927a243287ec769102d24fe488893e8c6b189c31a8720a1f71eec36850d580ce01a41a750d38cea1b42864d1930d41207e456881e812f11fc2774095812a005404b50c38f4a16b285cc3310e0645a444a424584fa0d3a11ec245003608f205ac09900de0b2405a50ad8a1e165a84ac1bb069d424e42c81eea0530a041a74fd9901221425cac9530ec5227619888b7113921364b1884c9723063c0c990d4971b00b408d4b898b5a07cc47fd1eb11fd2e16338866f0c0219725c0c6f721092df6022827f04892de622084b308ad2d4604c859103822d425b9d03b031640a25b6c7b316d310a43cd8c1696cf10a43cd8ebe96c717dc27b4b5b8882013422c4b558f36445251fc09b147d0e4617f83909207240c49e88be96a305f401080b2969b1e243e74b499b9236fc3ef8dcc968f126427c4b438c1609025a0c193031e409259eca3714c60b7452d4b358f4a305a598cc19181e1f7c60a4b2d8be616b2595c337059d212e42580f512c220ca591c42305dd2c7e3d286a2924b25644924885915a221258cc01515e92c262868720928f251c3814b0582e600341494b0181de07a257ec0d502392be6011823e95eb008c11d4af1884a43ca576c5ab125b29fc4704835925a258c470408392c620d2040c0830002020241bc951106d2ba601f906895cb212c4b088b891eb256447a4ae184a60b3a1c7c2ff071d2b7604c8065017602ca56cc84b12c22162569c8e910c722b44314acf8d1a1a2c3904a79813229e2565c42303dd2b0e220804708b12afe2198bb4957710cc5ef48ef855e3362422c84511dd2ade14e86a2956700bc2584ab18f92176a556c2d105722f72554c785071d2a96223872095430ae417748a792c6229a54ec37108592a662f285ac843f0c1410f4a95862e046a548d18912552a3624488469513216c4b188ff0b5929862128a6090bf24f442f487390e6258443e4a7f92c623fa53cc0b7017229d603280c694c31ecc60b4a4b832616b251fc0d50b2205f2518c88311cd28be3af875b0bbd28b63af875b0ba928a62f7907c944f0c14120484f927a213a511c0470125286e0358474942f097c1674a158a6a045a508c9df120928361818301006524ce48889330d4527fe32984749107244444149f18502056c04949ed849644da4f4c5f109e5277e48889328bbb013422d45d98bba12842ec49dd8eb6104c8c647cf8eb61f3a4ecc04708b5275617e810906d60c924cbc99715fa2e343f88b8093a3195413148dd91ba124a4e6c76911c127261b98a149033254440c49c587ba10ca4d4c0991352030a4b6ca7512d9270641189b592c624b2085c10b0331269e0cc89f09337158c2ef498d881a24861b98434870b0bdc0b3838491770bdc1c2489f8186266a449c96f12d9222e2c481b102dd22261a28434908f03340b7480d90461da64b188ba8a070f5c08a44e986920722252c15d011d0ee64ac888a864703bc37f430d92de227a0e7c7510ed1054620a82cc805727e44ff828513e900a62748151013600a40e78af90056159c3a185690ab62e044f08b4306ca1f840928b890efe45543d88a2f072e076c18683e315661cac0cc80e1144d0c3650b81d30e861dfc3d687b10eb615a4257849d004e005c29789c1022900ae04d802b033200ac014815109d2073c57c80e11662026c0cd89c507c615b45598b8106a61cdc186402b8052054427481cf15f212bc256849d0056009c00b8a1703a6045c08e856d0ac60bf43a28b810a321f845c4875b0efe1ec43d6872107c2189435b41cf936a285c0e783b90f660dbc257849d004e005c21881d3067a04743a28322877326d450b8027002e0f5c08e81d2839f26d450b8027002e15a4444802b0ad21d0c4da84af093a009c00b87b10f661c5c38c8323022a269c29d402989d2054425784a5093a02640138017005226d428185670e8615a40e788470f621ecc38b8719064604541dc8409147d0c8e1b7880d064608ac35b43b98136467c4da8743093a00ac00b8a4b0a760ee422c87dd0d5e3f62423c9b5108e009c00b888987ae04540e941cf8eb61dfc20687b10f5a28fc8d283db039d140e0a8802906de479401489b502a2009c00b85030cca203408e89b503a6) (ReplayFast.packedGroup 6 0x207c03f531d838a02ca87ed1750c2e43f298dc76908a1458e300872087030e048b153198cf20a748ed86a0a62f010430b8452a62b017c26480a0a627155423952b5928a4ad2920d24109614c462e1853d08e54c3e14c9170a61b19e414e828ea61719e4147530984fe0902980d301089d4c1e0358946a60b01ac45b53038a4a48ec980c90324554bfe3cd85f30b614bf64108aa8a5f70d643b252f986920b3a97bc5c311b623f297ac8bf11861edc40f92f501e94ba601f805925d14bd6003807ca5e701c44a3c443128d4bc628d844ea5df033495444138f16104c3e652ed8342463a973c053007e4b9a975c41103014ba623e92e7a4ee4b9640b92e38ed248ee01f923a98633074618846318694b860d081eaa4170b14905528f835a179c94752df8b2a164c315463b907a2372315c62b0c761c8296ed18709254b6e915928125b320ac48352d7a392453489e52d58d9e4b4e49f8828951b014c54652d189924b3e0d1918e8c0f096c3038202a59b185c8b3c67522cd4ade0238441096e2b0c22b862b245e4adc916502984f240a2965c16102b20d3a964c5832552179c8a891d6a58f132c44a52c586d60c92961c83d120d4b062258af2a57f0b24165834ea57b071495dc1c7069d4ae629e8466a457179c91552b78b2a12c295ac9650f4d4ace40c9174a56308a401952af8c721772956c8bb114a1c0a955c33503994aa60d2858902dd2a560af8a94a54f0b2c53c52a58cfe0a3a951c06d00de0d3a84ac1bf21294a860618094a53f1cfc3b791bea53b2ac42ef529b896e488a907c5830346483c0b752998046090294bcacf22ed4a560af8157069d4a4e0a49291913a23ea947d281251b07ac945c85f104d46e602191b8a5130114943c0c3011d4a1603a834ea50313349404a8d83462a340505283819a03d2940c1ad014149fe2a58518a4fb19d436286a0a4f70b1405252798d0a45de04d9176a4ef051c03e5275a4ae208a939c5e50b51454e15c81f722a5201e1c08383217103960fb82990432039440352718ca619aa937c65708ed48f625b923c811b0114046526d899a06c4052526b822a1d2c08b5269881210ba933c68924cb1a1c3905263822a045c3a591bea4c311ac15986430dc1497e3c985a8a39319fc0fb91c8843f146c225821f023149763058450a4b722644855259888212dc25852578cfe226292ac26500fd494e40a9251904245ea50ac04b1429047e25b811ea49f1a148ca524d81ae1462925c02d047d45ee267917a823f18f45ad4119823e006408c52498b261c82923c64308d549162078914a48720848b052418b1e1c8291fc52501e94876023921ca47b18c4561523b8a4a113a91cc68509b6194c36e86e1082e0b3412e847488bb013431e845ca46f104c3c587d2937318bc4dc52358c3a246c46a5233892a48c625186b69083249c4205161899e4582917c6890d0e48b629685330e4148ae2be85aaa453084c22852278c6608fa912c047244714d422b52218e861ec2572cae52435023613f808ca43f144406f521d80d6023a90dc0cd031a05ba90bc34f242704cc09b8032a4232084050520f909e209c050520b814e453414752098e8e14ea902c79b0dee1a9a572cae52359480e0fb828ea3fb1c6c32051fb8ca611c28bbc4df22ed47e60358032a3ef1e6c37b86a2a3e7157c23951ef80a6479e14e91e6a3d7154423851e78572478c41180a2a3c721d433c82b91132004414751798cf2226287ed0fd08a144ee15c91792275477623e844ea3b7225449551d5a3aa0a3a8ebc8fd0b55475643d88dca39f22b44b9516983fe45a28e6c93712454726162828ea38f14f423651c18afa23728dbc58302e146c6298872092ef22944bb51af8d4618fe24885ac8c5b18b431f8720886f10dc21551ad8a4a114a45ac8b50e0546a6006821a8b3f26d444c859f0d45469649f86cea33f45442c1816f001e2252465c6cf127e232a8cbc0d502f9465626d86530dc1463e02980a0a31b136c23951698c52193c304516180a645ea8aec4dd00e202e28a5c82122830ae4052513b8cf20ae4148513784fe024a5a8c5db15631e2c209838e95530b0c89e4a6b8362222c4ffc007014127c633a82c30da127b603888b692ff0024053497d89ba01c4059496f80120a3a4b4c82112cf0ae489e49639042258602989598572028a4a8c75f2275025e25e8096929f010c4f8494d89be2ac24a5c75714d525263aa89ec928f13648ca49438eaa44da325c7550c9519363aa864c8c931d54324444f8876113a229c43b08a5114621d84508a8b1d5c2a2493d8eae452a3b2c7510ec91d9e3a887668a8f1d5c2a347bf8ea61efa3e0c7530f811ef63a987bc88db10f42364467887a119a235c43d08d50c4617a831086170bd4185430f85ea0c3a234c43d08d1245617f8aa891af13845a848b789b627fa416c8b71059229645b88a4909322dc42448ad92b2235a41fc959107d202e456880a915722b4455487b915a21ea436c8ad10d9214e4568852907b22b441e482b915a20aa44cc9631131004e4b1801290cf258c43340d1922a034247cc91511f1234648a88d09237250c48d48cf9286233a49bc969128d20164b48804923325a44b3491192d22462450c969114121564b78854921324444bf48a9922222a2476c93d12f9142e4a8850a82532544094480792a2)))) (q (q (ReplayFast.packedGroup 6 0x51fe21482b9013d51f62f884f0a8f7106c1f4547986de10d28afc19122bd4e5633f9394a8ef0dd4141545d80b211fca2e547586920a0aa2ed45d012d51ce3679465051d514603888e728a224fc24886cca3d713648f55469a8d2028aa38d2fd11bd51be2548032a69b4d34275546d80b6069c050546b82ba025257cc01515f151a6414893f0da1232e26388cb285d519e367946590f62502a31c4d114355186489882b0141517e261805309de51769a2807e90a30194280448d8f3e0eea0b9c48d001e123c0b7837f10a22024149416f86fe063c0b9409f834607bc42d8859109a2084052809f0912001c0b7545b83262b2aa2cc27f28af0c6411d5455832e28faa29c27503fa08eaa28c4dd11ce237c49f88db0b8a17040d0853d017211e415986430da5513e2f1944d897e13c293bc49924ed512e17b83ff11395126125864b8bfa192aa23c3db0f6551160d69210a88706ac8c7544189821bac2784ab3813616541c48ab2a87f12d427d4b5b89662d6a33ec6750cfa48d2a1ec9730f7d498602f8821118a4984051543b88460bca27cc5f709f150e62c1818b02dd430e0c985e70afa430a9aad151231205c414681a126a950de14e86f90cf213c4a1ac8350d4150ce01d8481089d19de2fe8677239a250a988c57d11b620842f39281035a01449885431a6d2250aa17c05908d550b622789030b5150ae46089df0d3d50a6384853aa84f18cc35a476581ba1462194c3570ec9054e093893c8297054c194814aa4df01d4937528580e64a1272ec4251cb950963fa8df0a847022c1ba8162a843134426985589d533aa42258eb8a83f135427b541d80a6130c9afd35f00f9506e4a8856ea833016423e807ca82f015c8595415805a006c08d4b8d80922e3412153fd861e46cc4aa9390a1cb23942764e5d8852439263fd3fd18fe03b472e52018df613ca72ec0eb1cb931fe63f8c54990709a49004c7f98fe03c4641541380e2137423951fb89b647eaa08cd0f1a22112c68b4aa191062a82a07c76712222552559cab30301503624084eca817005494c44f989a613e2a04c4c10de613baa03d1f1061d5016024811b280700b4120437b88660deaa00c53d27ff13249dc53fd98aa340c0778d10a7f706c48c74bb7976e2ee42258bbc98131d0c3d643b58b9e043e20c87d08207043c081803287632ffc609839918110e9e1d883b5074e39521d6c3ad073a33541cc8cd8873b0eb41ce83a31bb14846029921100fd37960388474875b335c6eb83ad1bc937869fd8df51bc20e646f553fba7f637941d28dd8a7f70e7c1d78dd6a7df04449f7412b825e04ac01953f989024fde01d807ca7eb130c0514a6ba2a220842668a6aa7e7014c02f8fbca7e304d401953ef8e960c9a9f4d3e920c60a8c82a53ed89860292053c05f0992029a9f5c03f089d33866728ce10d2e33a29f4c2a5054e412a97dc72b25f54f9e408896aa7cb0c344b253e3897a13ba9f0c4ab09424f7e3ae875b0db94f76029807ea7b701cc23a53d9809204529ebc2ef267644f2936d26d229e222a9ead0d501254f4e33a84c111294f4637c84f08b8f068429e85c6a79f0f1c0c053cd93fe05ba9e5d3b108f64b8e97188e0a79315f425f8898a78f157423953c580be11aa9e1c415059d04de09b812d011d4f06047809104a64b2a9dfd1870b614ef626b84f8a7771eec2e253b980be11a290dc58324354ede4558906a76b214c48353b3889e240c2d553b188f64d1a9d7c15b062b0c5408a53ad8cf20a4a9d5c05908d14ea64e6844e951b051c0c380cd01ea20cc410915115194e9e34782ac90e321c446a53a58126159423951cb861e472c0a753a3849609ca35ec7270ec51ad635a849b0d794e862e59116a73f16440bf539d8066283412c834ea7371e043c184b0a537012c94d5399880a1ef29cbc0150046090a9cac2bb05214e4e23d84eca7231cac3b3538f8efa22ea9c6c3d508614e2e03884dd23154e263cd90e8a70f01ac2398563011d4e163ed938387f610aa9c0c3f908554dfe2598ac293ab0f8c4ea521582461d96077814c86bf1fb41af8765242a10aa9bec48b11c613ba9bdc6f9012d4de626184ef269e028a9bbc6850d714dd63bf87cea6e712d427b4a998afa2a62994c1b10b124ca40505371a682025a9b7c51924c94db633987930d714dae28c92668e03225449586a28a8b249447a86490e0215129b4c1f9049e0a3a9b3c6850d654d968e68948a6c721c444652eba5d6465a93bc4ab0d6d46c601b92768a7314e48d853618192046a9afd34509d948469088814a6bb160c2d5535b89264d668c385a8a4cb1af435b878124c94d5e318917ca6ab0acc05b40f9944e03e29a9d21111bd4d462f881a309864d2c276534f905623a29a6c89511bd4d2e46f8821231d4d260d180a0a68f17c4276486da68621b449a5345903e23a2402c013100a20c29a1c1f704354d0646488e2925b24b42d8533f89c2175a99ec58311314a469488544a677208443e5339899a06b40525337857220848c4917b266b002498653338042024a998c59103a14cbe3058a26a65b14bc390532b8d0a1b8a994c82b11b9203601d84c908fa463c4068450947f070451f5327894202bc8cb52ed90424bb28d2d1a5112d4c96004807ea1fb11f401d90fca6471e4c35d5321827e046a8c0d1810435495e2639256a63f) (q (ReplayFast.packedGroup 6 0x3fd44a386f30cfe54747f74fd380e227b44a384dd00e211d4321843b1fe2556433a84c10df2137403884750c863f4c15d86cf2ac724fc473947caab319d426086f92ad15476260944d11ce24fcaaf4ff18df23f5c7f886792ac54f0e4be93c3271551ce26e807108ea190c4f6951d2ab242340fb829909821bcc33f82bb28e55566aac89472ad9556637c84bf2ad65564823556d8df2422426095598cea0aecaac92ccaad7185c25f85eb286d55964da92ccaa3b137403884750c8627b4ab29045211a4c1c26086f30cfe0aeca8e9086aacb137403884750c8627b437c95652072415c33c930709820aeca8e9052aacb137403884750c8627b4022827f0126251c37c843b0cf255948239043098255a615d857d2349559633c829d027e1be421d95652112057426082bb203a1b3c01f8939128224fc4da808310ea2214473916722e20bbc278844b2acf00340f280f4aacb19e437c9563a89a55869e488e0aabf0aec367555d906a5132aadc42905e5556636788eb12555476367951d2899555e2f9842703dd555604c8065008a2832958c2392561492e00c924aaaa7014492a8af8aaa3067ca92819aa63b01b498e554f8382553688a954b8042060aaa4c49909561ae2aa3c75d0ebe01c423c4ff38bc617bc7f94fd1890211ec7e845738b9e174c2b9415780da07142a980d302ae04f287ac5e30bde43d2aa2c75d08f14a960fb92a4aa2b1254a8a5543898e4eaaaa0c4bf2a7f162444a52c78afa19fc96341718b1206940b8553d86060bfc0c0553b826604b49ec553988f613ba9f1c47b27c554de01080b2aa6b17dc2ed553181aa065ca98553381aa54c602483190239546e05d951aa4931654924544d8bd651324e6c44f139a13caa97c8e1289d54b62a68720aa570074018823aaa53138405c5527862608f2a92c0d50305548e24a84a30d7554863a491beaa3f48cc05c43f18ebe04e41a7417787d205dc1f8551d91d6237a87dc4cb21f5546e26b943eaa3311444e684eca88b0c6411e5181808246028e5c35723954ca62669328a41f062c9074ae5807e2b9289dc29d2275478e14e91e2a2a70a648a9416f853605ba1d3c4cd28890e761d3839ca76312f49d853a580d64e9290ac35724294b260c592c893e31bb44f854f7807e53da9dcc4c9277152a61ac94a8aa2f092c3264a09830a28220b9c01102e54ebe3938766951b00dc546538d80864eba469c3672719034617d80d0905b0bec416443f887e234a285c43f0a1546b601f91aca937102c54e5453808a514a9e2c3fb293520fe26493c48803100441f539186b24e429c7c401271d49fe2c6927ea447012c91150c9a1921142a53c4e1038e105c05c53ef87ae529a8b4c36b27dd27563a289d48d171a2c8b4551589461ae2149c2f705f219fc1495513989230643f68c4aaa2313bca87c9cd08a154363358671274a1972a85c12d03a15426268943eaa0f10a4177550586ce10d2a81c6ed0d9d540613f8094a9ff15f42e153bb8bca4eea18ac15f06294a260ae9288949f293c36e54578092515aa7ec5ef09e153ee99a947ca9f3149498b54f785f60bd429280faa9eb051c07954f380b24fe2971d2e3268d53c625e847f285d4b3615292cca60706449814851817621428e3c643238e175aa77c7090e7653b632e866aa9d74b2c04954e989a211caa73c95711454cd646f882111c221d415c933512b153964348876a9c745e447054e1820200ca276c4bf09d9537e2a891faa98f12fca6354dd80a64a02a6dc57d0b592a962228aa4a5df061c97753238b5a19cc99154d98c1650da941c187250550d6a1a8096a9af01ec004821a89db178c27654d58c722d6aa69c43d0afa131444a54d18c161152a67c4b7299d490e92188dea99f18c422c50e58b5612fc8c390e4a99b12dc3188454a6231334988445d896e1172a65c04708ad4d2e261934b268d46068c08450a6f30ae426186f909de4de4a64c8e1001221d498654c78bd613b2a62c0531fb14ee623e93b89fb306b426685e70afa3f62a61c17f030603540cf531f89864d1a8a9c8151042205c43a9152a48b4c7c4614add8afa4b1a428c06515ba4f0442846e5879e491236fc6e509461b7aa54d4a923e24beaa60c0d502f51b6e2a985d68daf1b5c36d84b0a97f1cb43bc86970f4d52f639a86fea96b1cd41d094b4a9671cb4a594b7381362d065a08b72a97716dc0a954b98e96044496254b7849e1b144a154b5842e0c2aa59c69d0ef20ea43d341cf86c6073aa58c36f23c952be2b58114a95b0c3444354ab8e621bfaa54c72b0615529e1b394a58e8a46faa51c2a12089528684782a120b1527e3bc88baa93b105c3e8549b8fb61dce3b987bea933103c1ca5469881e1b8a04fc18b013d518648c895496bf133ca34435f8e4a0d7a59cc41726e920fe3be87be80bb0da43a48231064d016e02d805d107d0c961b68324964f13249304a0994122d7c2d38b26943f224c4374a099412168c2d28b38941328242d08a1ea78310549e044a5808612927ecd4610b85244e415891282df160c1bf816f1fb24e52a4bc375069d52561ec8432a92710943cf87fca92317842ed548f85da0d6c177548d870e0b3aa0bc055282d522e0388032a9130c4c13e823aa90f20844ac5485854650eaa41c29905d94cee8b082c326754fee26693faa903256499dd33b05d9) (ReplayFast.packedGroup 6 0xb3a791cf23208a1374032816b260e11cc23a90870a7a190c25f85eb298e239c46f893f11b655dc81993a5211a1bcca39c67f2abd4e9626e806508ea196c23985550886555402292a7012609ec8a290951e4d48fe022827b2af13fc60c48aca9e4f0b2c8ae4f238df205ac9838f2311ce502427784bf260a4222791c6f913be011426e84e70c1609fc9d2867082d705ac7f891651e463c9c23e8fa89e47120423d8f22a2cb1374aa34ff182d63dac3af875d00ca11dc23d8f6290db0a9443684e69fa7010430b8b81854a277c33c8fd309cd2c7e0c5803b028e033491f4b01854e2c7a4bbc4e1038254dc0c1482f8cf2534a273c29d22c905ae0b584e72ad620ba0b5c97709ce05ac46089df210241d4a39955d20a22c045c08ff0908f061c423555da0fe3d9c0328077040a011413f80910126162c84184c7143f1bb433a893f1106277c14e82bb0d461b4436782ed05de523c9e28a1f274551ce273897720ea42040b588c113be562c82880410c2e0a945808ff11fa72024435934305be480a580c679210125deab484e788921204273897705a52ba62c18ae892ef3f4c273d473160211ec0b588bd11c623044ef8449071a41e437c944d20ee25dc81684e7209e3fc42459566aa3b22f447188c113be1be4a8e944d208e4b3481c551da1124b34829416b82d63d9c580c48108f63c647af84432aaa3dd47a18f4b0df227b49838617054a3df47b7955d22cd05aea8e8b0102d620baabac6f7085255d4902559783e623fc2d854d785761b4298cc90513be4812455c3bd0d4622ac49a51a19032535a574c18b0b55289e84a8655234120be7df847d20e905aea8e8b0120ea420498c8a27205e05ac8289317170220ba548c2cb038e4452417d08120820a9430b804100ca19e4a9281f715223fc484182b3125e24c488a886910be06840e381c52686087481482dd23722ba480d416b80ca011413f80912372024c80d813f0b16420c3769041030e3d947b48675019a10ec14e882f089614a4350892b126a26d48c488eb110a45c40fd816a905f0a7433a80cd007e10ec22980f50c26183441d88330106220c49f880902d5162e2708fe114f20b2c16492ca82d7131c15d939522e22254367948f02d600240fc858b08c620bc4034fe184fe01940e380ad2af64b2a513d31909c22c0484081c114f20acc513905117022a4615286791521289e98c84e1038229e40328b0121024104022827f1fc246e4841901b0a4a0a7401f86ed0566114c3058191144e21fc17784292109565621485ed03dd4c66580907f2a3a41d4840958b2631564e06a8197022d4c66828931921015646a69958f91fa430aac6c2790caa19ba98cc4c51702185c21d857d2631562e82080652b1309fc8dc901b0cf25616a6991d78afa179c0c8852523ad468684a80ad23413f862718fe096035474224848116020b4aabfc58328fa4f4c46f424584ee09128cfd47d233e237a7e8c0d90305289e0418875261a00340fa8a2701f52c0623d951d1fa213844bb902d20f21be4224838d09ce413c98b82a50c2e0104032867903ee3fc4495892f12624624434885f24064d0c10e82b304ca0b7453c91b903424064574c1871601139e23d8449071a0194022827f2372024c80c813f030e112423d8ae90df20a7433c957f09ce562422586a11262217cac25589819a061c07a883710ba56160f9842920f955fe33c847b053a03340c386f92afe277c4739566aaff112423d8ae90d42112c07a87b711ca559e27894918bea41f24bbc47b09c241e437c8449071a07042c88a79056655fc83d84c10cea25dc82792cd1256277c47588e70da213c43dc949092ef11ec83c867509820acc2c881c10df20194270844908760264022827f2372024c80c813f02c20564574829d2b12182c2259585055e25dc351892b125e24d44ef9189106e2214473930d05de559c2784977872e13040b285b328fa238447388751132220c49f82910eee0bbc36883f5117625dc9e25589853a19d426086f922ce50dc49585e111d6176c3dc86d0ab0b492c11f81830062103c9ce557f85660a7433c8fe1209e2a465488ff09fc309fcabe4fd188f61204a8e957f1fa23f8cac28fe0ab0f04fc2ba55858df25134470843b2b0546ae37c829d057621c4a1b82ed291e51248d593a2ab0719e49e4557f88f61204a8e844908760e3483c90770df2513446f957f205a560633c9540aaff1be4a2688e7110623842f5957eaafb0194022957d012555fe4da84bf0df23d847ae8065087619e4a1b88991fe2184c30685850b0e413c49b804504fe248c049957f20f6138cabe557f853a0aec438944905d955f613f8065254e0b24abdc65523414a9e0b092cb212a4a9aa8ed51d2ad555e618b823aaa4b0aec14e952495232a44901484b828e4bbc0c380cd109555de0d285890b8555d61799573936a21fa450c8a1106155b60c8956caae31eec760556f81aa065c9ec556d8a4a48aaab5c4dd00e211d432b89ed018e4f0aa8ed51d2ad34204aacc9ed09ba420c7b28f6900ee01c423a864310e2251c83f5525a54a2a4496649418b225492438c2bb053a19d4376843b0996469436785850b0e24e44a089b510ea221496686a122e2523c17686130c1a07e44388272aa3b51cc7e94ff18c2e3f5615286a09fa7120426e807108ea190c4f68fd31faa))) (q (ReplayFast.packedGroup 6 0x2cc83c802300da025ca2e834f11c20994189876924ba0902423c03b208a07a480f8847038254c4843851b0bd62732423c319034200ec82290330be227a40c589cd11c223a428d884d10c650e40f580c9264107a60d0814703d240cc0e090870bd654dc474886313a107a64b78187028e238c47488471032218c04082e303d125be27985f5211d211e47088e3109a21d440c8847236212444b755418076462c9c5802300a241e404b945d11c2238c1328769103211448d8860b0a52407a030c0611ed601840b595411ef121be3b4918508760aec4375541a2ca3d8c25e86f92a7223843b491851e9e26d43ac875d09ce182c13f866ca5770194252525b970223027e9c7b90dcd056e0ad9540943f162492d95768b174afc88a957b25750186030858b20a2557c0b591851fa623022c5c0612abe5564022806522b6018483a90412abe01942c5958920fd162e0309075040a557c032807702d616cc2c59083098e09fc8dc901b2476287c460556b87be09022c5c06100ca44dc7b3858aa26f011489b555f80c24202aaec58327a54be61a292f8a7d723044ef86a6a61f19e427390c91256001495cd1892619491e1d794a890e3036401948078082185c15290c888cf0bf4180824084f728c4176406190e2119c83c84bd00c222f447182b52a710186233887120f209ec82a816b00c2201c82a84bd00ca445416482cb055a0a648228f752596491c6ae8c6d0502076c21a8deca54f1beca835247a3724b8c80f406188ce05ac13d905500c2201a4e8c1f10852423a403d08d28121486470887502db07dc987406188ce09ec82a816b00c202b40a0c2ad05322f82030c16b08ce09ec82a8041089e146c228860b10e241e482284bd00ca10ec03090870bd6531c47088df109a050419b834304f219544e8866d0036024c84784350ada10a474c414191b6231427181a11eea05041409095206654fc2c486730b8a1ee4371414189c63dd482280652372407c9779033212a4a9c3b7866d0aea190c95c406180ca068483c90551eea07140e381c1205240cc0a0824713a207d41568299056a12f4a9c88e100c246e480f4061909a010422886190c22113c7b98f77087614840c380cd02da004c0308d8d04d6201a0a0d0791eea40a4271806523160d3c0a082b58df6423a0a0c4bd2a722384426835120aa010422886190c22113c7b98f77055a0a649238043010e407c6e88c6d0a42061c06682b50282201c0b652479eea53aa13dc27f08ce05ac13d908d2812239c49f88e10ed21bcc4389079097a01948dc901f007e1144305866b1fc3190ca39427b808a119c7ba806504f60b24165827f29d509ee2718467208a21c483c8f7500ca05ac88a81a104fe55ec7f0849104f6421ca6388e1109a46e4abe901f108e40ca7f0c27f008a12f47ba8065087609ec84394c711be54fc81981bf29d509ee13f80451eea01940e394ea825309ec13a834e8197032c03081410a8204a2479cacf0dc5119e0b58fe108ce23ca798c197030123ce25e86f92a7223843b4918500ee239c46f88c5053a3d247a6955c8b770a7427391710c1607d4294c23f04820c6415744679e623d147a0827f1fc212f437c806502d610ec8dc90112a7200fc47088e711be1da449f88c527d6114429085290c16183492390470cd619d4321846b08ce1b3403093d30ef616ec479524784fe0114032809301223d0c271957d0b164094ac090429e633f840b592471e6121be49f888310ea26d433c930d10de22640048a1f2abe1b42437c679053a139c98682ed291e00240fc827308d621bc5389430a48f0acc25e86f92a72237c46288e110ea26d413f84e7261a182c00492470cd53cc637c8fe1097a54e447089b509ce182c14e86790d4610ec44c8f3111ce24fc3b4827f00ca05ac8dc866b0c8651cc810859d27d555a6096834eaa830c5c9ec4f3180ca44542718f3123153cd679a8583201d3cd60e093c920393cc67f0816b2a8209fc03291b9053a12f437c953911be231447388e1040a01dc79a8f312ab9550613f804500ca024c09f84bd0df254e447089b509ce182c0d084e311d2218c46f88c511ce081403b956b04820bf4abe858b2ad207acaa081871e7155ae13f804500ca024c09f84bd0df254e4470829d0342138c474886311be231443a88e7040a01dc0fa8301275a55f42c582f72a8255a62fa85eb2115550614e955d03d6061c79e4fe18df221c40b58fe11e46413a7f0c871207e3d847ae807702d608147f095692a812c8e1538b22aad309fc0228f5f00ca0b2416594ea9fc30814438903f1ec23d7403b816b1fc2550683d940911ce46ae44184c1143e17ac8d54fe190e240fc37c806509c644548c5954104fe01147af8065289a41dc7f08092aa8319e4438843b11be138c13f80451ebe0194abe8093205a162caa0907682ab0554069813c9fe306947f855678f72434aaaec93f0ed221d44da843b0cf2139c44c86a32aba0aec50f91710da20024aafc5bb08d155763bb829d0c1a184c2ce844f000211a423585098a124734a1855478cf20a84901487189ba01940b58871260a423423a84c10de65024321951d91ce24fca39537d8df240e4791d1850082185c15288bd26fa4322438d30709ba019423a8643260a3c8c03b816b2a3a46147a68f4920a621c482b5537897e17ac27553a5881e) (q (ReplayFast.packedGroup 6 0x5ac8408529210619d4376880720a201847df9041007610ec228844f0c16146c2c5923b203622ac4d08817136a3d4c580905e9ea754c48178f238b0645e24d0c07d00fe04fc132940491570c1418c905f054e108c3d281931155162e0288059128e41d2294c1412102162c24585291182277c4d0482f8a5e3d4a294c1410b1642044178529102e26d424589a1853a47dc842482fa0fe1314920452982d605040308fbf00764204227851b08a2182c8c29051018e138c8208f6b1ece4c74990901b134214a22c5c1412102162c83f8f23117227b441790749e4705042c580611f7e00ec840816b08761144309860d1e46205c40a88c5239a49064f69074a39b41fc35f8f651ed242049d5942f0a7e21d433c829d22f250c42c391cc9e4705ac0a080611f7e00ec840844f0a361144305918520a2162c83f90412606406c4d0807d00fe04fc1329405060a0c6482f829d08461e948618193183f4edc1de49a180a2016445b90748b17138c0a080611f7e410401d8f6b1ece4204063816b0892026425c937d118222e446188091212231440f858b00fa01fc8d88149028a09b480d90510d16537c83a93ab285e4efc7918c1f0c6e49042978acf0e42163c4d084b0a4833d4c4d28acf24813c8e35f8613129229c484289530dee17cc3b38f22a77f16cc4d19085270b1bdc2f98f22a6fb05042718061018e4c7435f8fbf00763dac7b38f651ed242040b5843b230a1144227923b20a2182c309860d0a36147480d94df20ea01642948817102a2314a1788750cf20a748bc94310b0247322c5c4e3001201448c582b3261914a6024807f00fa099409f9405062e162c0118528a64346c402c94df20e913ae2f1956109d54c3e15986dea4bb48ec2928191277e22fa8d7c78d072546ae0d285890b8944d61bf81709ea7035c93f4f358afa45e2791c4290f36200278ad44b11f537960d085c4990707fc3044ab78cf22ada5f8c6fb0de644d255dc265048129e63408683246927461bf81891a0d22d6134896e8ffb10a43dd87fc8eef0a9c3d2874f8cea1a8a284c2a70f4a064c8d744bb8f861e42202c241005a0472148c42305760a6c17741e9823a00b412140e781ce200a0a0c06102d6031c0a0833b068e1d3c3ac875b22ca3c747a38f791e2a3d8c01d86f926f612f402c90fd28ba238447388df11c63d3c13282710ed2220c4628819286611449d594f32362146c399860b024a04fc79b940506323d4c21684231646306460a8405190505060a0816b03d24df40f4814100c205ac25d8fb70076142414890568a131afc030816b09763edc01d8f491e9a1be433c829d21921424279c9ed209d12ee37c8f2283d307a425d904702d601847da814108761be47a08f450982502446f88e1136a21d44738883127e1da4a19803b08a21ccc3068675053a0aec9ca88950d460bbca4786d10ef20e7c28388b5270912ee0f4814100c2031c0b584f30eee12ea437c31728091dde01d877705231304a0488e111ce238c3b48883127e2064a1984510e661834148483189ba37923bbc2b30df23dfc7bd8679053a4c3c284907b00e2167e26e93c304be11d225dc14102d613cc0f48061018e4e2c25d937b281241ea25dd38b0076238447388e30ed2220c49f881928661144399860b0c1a12ec00a802300a2167c8d8807f097a09942948291204112ee01d88e10ed2114430694330e66238c40c88e7127e220c8c584bb09c21ddc148c6750ed250cc43a89b50df210ec14e82bb05264c34148947311321a8ca4782ef26d200243bc83f50eaa141c9fc8937028a20c23bbc43b2b064222279c1e9040a0504030816b1e363c5c7e2940911be231447388e109821be443791aa83d3050437c8061018e05ac35f81e91e823ed47a284f3056619e414e930f0a1227b481f45098c1a184c01d86f908764dec25e945d11c2237c4da87691132231435194330a0e1ddc9b2942e89e700ec7a28f4109c61afc37c843b2716462c81f801500464dec25e945d11c2237c1328269136a1da4462943308a250bc9d587330c1618344a48505047e248c33b8297126e1a8c3bb889883d30184063814102d6142415981e913da1be44e8937b09e52746271843b11c2238c43a88190cf24c3400491b113a2005402480b320323cd425e889893d30c64a0249d1807623843b484510c1650cc471881910ea26d437c843b0cf20a7498686a3001207d42cf84bd0b3a22620f4c6bf13da1be47de81e9097a5324a9c450980c2031c271814102d64e2c8c58a79002a008c02881a10d7e07a45f8803b0df219e414e90c90c1614242cf881911c613cea4884f28b3f46c403f901904ca14a2284c29d0cf200ec37c843b26f612f4a2e88e111d20b742f8859f10c607ba0f4c6f908763c6c78b8fbd097a54e433c829d11c2237c44a89b510ea231427386a308d211ac309860d0eee14220a0c061018e05ac0f4814120a907a60308fc3007605ac21d820503d2423426086f32812238447388df0ed224fc22784510e6642347b98f770cfe0aeca3988950da217f4283877b2469211e48b861c83d301847e19045018e05ac2718847002a01248c580b3203e0acc15a81e8908f01847e180c702d60ad4423497d8e6625be89c894314e2245a423c4e3208a550415982cb108e418c157842305362aea423c0b509c600ec7ba884712fa) (ReplayFast.packedGroup 6 0xccc1a082b32c9a300c3c98f850bea4a9c43f888314fe21d4473947d0912122c2d685a9240606140c8818b0a363d2c79995331e7d300eb26833f067a0b341678f4306663e14214843518063a7ab1fd13f0cdd300e34289ed2612300c7af5309896e18c43594c0388f63d5a562cf431ea2108cb1f82ab067a0ccc21684e506020bf4b298045158a030c9848c02aca73d0c7a88423067a0ccc21684e5018e304cb26c6fb1f092b167a1842306020bfc17e80452aaa2a7c56283a516064c263579308ac7f3d442728f4325c60cf4199842d06020bfc17e830308460eb444f8bdf14c6031c06180650066010c0cf52e3a5c60a6c7a852e3852e0bf414c8f4b2c7e3d5c971848116fa3c62971d63f1eae59340c28f4306020bf49718f330092594a971c5f1007e4b8c2928489276558fe02682a92c7d2df6154863316f9227e04c889eaca718cc12154fb8df2130ca7d56518d5e1902b27c42314c5593619e833305fe0bf421a83e6ac974534aa3564988fe025ab23c47f2361591615c8bee990b32140ee81d51a29321664281d918a9300e17f82fd17f32fe460183a5182d590e411882111be29fc26185f10316160ca3e88990d2616b2b20d179104554f60d082ff06063cac79d81ad030616447b75331867a0d0417f830302f64cc4a9e563f86020bf431e8242ac7b197c2ba563b8142208446f931eac7329fc2d55637897a4f2a8fcc44306020c0c02191f892ef16444bb563580ca4a92b19cd1f074a341ab18c0cd241d58be08b836b0239467e0c5919ea7a7002c9e9562d8bf215e2b15c85903d558a649588fd0d4216ac305851b08b5589e06a83891e61580e0c99602ac4b1d2439056238bce44b2b10cfc12c3f571c7d954358cea50d2b0ec6392c3550d63759434ac37012c29a845a9bcb15f46f24bff842a2ffa04bc059012e4d148d856198bb6156c2ef5617838202e299fc59103824cfa06ec0dd24fd58561c493a8ac2718e4338561186fa060aaa5c1f72a8e4eb4159837d2a9602e2b07c5f50dde13c2b06c3d10d69582e2c881c102f9582606a8f30ac0f160c0c58b2cac0b1e6c34f56038f4a16c2a33d2c711fa536a952c441008e2832706c67f28ce4a926eec2a1209936466ee8d91042a3832ad3c8352b4d58063dc85d4a63b138498e4f3f9e7e3cec1a755ff8afa410aafec877117a114a87ac5f121e957ee26084bf21112d0e147845103ea2d0aafcc199175d57de10a8a32930b1c3c4c24915922a46741d6491599aa060466c8915075e33a20f4c31903d157d65df8bb50fca2f120f4c04903d157ce3418894abe34cc40c055ef87be046aad9c23d249656ca4ffc1a313fe50e20f4c451089e182c28d81e8abdb0f0c0c154e980d653a29c9c4bd272557ae9ce825d069d57a62b68670abcf134427b55e58e721ec29b7d26501ae4dbaaf1c48909162c12424c4d30bee4dca0a6c849029957863cf8a9894af17dc2688a56abbf3b3c3f88e98abbb1e7c2d855db84be19a29b7d27726dd57660d19438abaf0574ab755d5905e1c82ae9c1ad26294c3e321930eaba3477ca5d55cf881a1b8aae6c06b2371498626484df24c154de1819536a32f065c8cb55cb8eba1d6433755c985fa0c0411d55c789c2070405955c588321752302c4470c0a12c2ae1c5f709fd37e62f98df8a7f30bf49fc48f38f9220bc479557b80de55ea891c7d529513f9e7f3912308fa3fb27f3c47b09023f9aa72d4e5268557062668894ab571e6cad555bf8046006c04755bd80d611da9adcadd26b624acaddc44b0d3d56e638b87acab6f1d043d6469f8cea1ba434f55b58eb61b7aad9c3cb030156c6016801b023956be24885a8ab5b128424c84faa7d7185c9f59184ab571ba43a755a9a50a251a351c6750dd61a8aad3c6750dd61a829d4d249030513be9d484eeab4b56843a08670ab4718dc3a2823cab4319c433786010c81567e31b86290e4156760af85370af12cb63cd8b2cab371d4c3aa86ccab33010c428556f863255baac5c0650176456a18fc76b063e14dc3a65589899655da07cc00d03ea03e2ac1c519159d536e2f394daaa9f1644aa7558182ba44daabec3c7022955e633c91f681cf039c03e4a9580922a52a9fc4c52a7d55861e98432aabf22f48d65559885207caaa0c44703fe00ca0f8c5ed085207c2a9bc2fd0235541e37b9506a9931b042e054918e821902992c4c126494fe61b3834ea2b701148ad53c38ede15da572c58315c94efe00691d4a76f14dc18f811aa76b1b64334537da5ea4ed490d53258cea1b3a353ca110d4d4c8629e81a129fd4bd62c18525031a16aa2cfc0710b3e4e2a920c5a1089d473615d867f03ee47528c0c899127119f63b7834e8cf719ec33e516b8afa538c27651358eb215da7a9c409059d2c7e22891930d4922ae33a8adc8313062445549a18dee2ada455cff110b6213489a48398cea131c44a48078cea131c44c45bb8076461430b82a504da230c8c0881f264914a6291851d22d505ae01d8147247614940c892f4828348ec41c8b1e80c30504294908300c2132c263907f25e641d2030c14100c2031c820852902d641fc84090830dda421421487bb182631142c5c40d0fa105ae0a0816b210214a484186750dda201c82880611f7e410401d88ab1182230c4ef8809103e268480d80490b1601fc13285ba9343162c8d848ab8282))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4a4b56d184565a8aa5ec25100650e8e1d180eb29795b3e3c387caad9b09fca3556cb88764b1ab64c74b0485460e04c84e323055b1e2599156925b17c44969346ad8b0f743d956c3807201ea905c67f2415180e30182029cdf39bc1cc8eb2ad831c6c38a85968c7f29fc4da863ead7f234c08d56bd8e0e1c5432056bb8b9e07327f2c4631fc95ae61a18335050547be2be84cd23dd5ade2619559263d5ad698a934f27255ace2c88941232e2d42ac7c57d2d0e563a92bd25711c113e625984f8ad6359fc4a351a9a35203d2ad3d5a728814d7e02c935ea3930a848e456af89a613dab56c6510c11567625a959cad570254048806925955aa61659114ad4f16542c98634ad4b0b2484a53e58ef21e9c9f288baad470da4a524f0984564a7a72ac7e51e110ede1db83a91ca95a8626b84f6894712842518790ad3f33fc16f8d46acbf1cac4f292fa9cb31f843f28dc287570e6c1d983ab1cb14666b3091992cbe3b02b4ec337069259340b1569b80d6011c90e80910abe1984ade54c7a98e4d3c9405699a5024d3ca265173807209b48b95697808e01ac04956618f725982acec4d509f955ee13b957a8edb1db4ace431f8c6e0c7aa9fc43d2a7d4ede02493b6819706a4065484b806e212a92bc43d24ad27c626789f0a5d70354975415580ce05527cac0971f2919de3098676843f010410f545189965142b4ac78709615a4e1da949d016d577eaef8ed2ad23051cb2a568f808e18e413f845b047a52e45115573897a55cc554568d8c7227628a0c1ad22815a2e53f956ca6a7130c02993532819521ea4388dead131334410889500164a02992c6eb26495a1e21e8838a3e701ac13f863914462b0c4ec849523e53f867f08830a66f1bac260947d266e237ab42c06b22b55566470955911bd5a0e01c826d00fd48a601d8819117a48a49ee5681916e59fe00a94ceacfb23849e8535f897a11fc9af567b949e0b32b3cc6dd149e2d325b3c6f716cd59de2ad9412aceb10a4833567389461acab38c47d164d5936025964cacdf133c93d566d8f361e94833566ba11e1bb4848556baad608fab34c74115ae1902882c5bf2209599e011801b01215996b2f91991e27597c7895661acca4664b2f9660accb1f743f287d71d85598e20a82d49e271fc4789565f8fee1f84b2f56618fba1f5475f565f8fda3c42b2ec7dd0fca37cab2dcdf11c361f6c70e565991a22572b2bd06900be40026eecddd20dd59560c8928eaca7017c96d514f8362486c8a79314ac9b14d45bc56278b2a589ab22c5ff2469039e01b80e6a4bf146c92f491392261702b1ac60b0d69578eaa8939ea29b453414a55738de6208446f947caab3213441089feaa7b0194ae352b781364adaa99c06b08ea1984048552991060bbaa45d5c7038225dc03793a5016d51ee33a86ed160150d61f287b2a82f07042ed45098be21be4a3e88e114fe26d428453cb853a0ae49c5d1f72ae6541a9b8c5ff0d2a1dd491a53658de61304278536380ca54a2352c1a3262918fe31f86a4a39b0a648e652478fda491a139c30b26c609ca683c7550bfa4d921d6d5150dc50e761d6839d1a0e34041cd8d029a0f0eac1d08d069e0f4dc49c58eb10fca3c1a9c5c7e30ff63b129b8c7f70fea1f7475a412f80920c64121412d825a04bc05953578faa305a304c6870c11487e1bb928482eb04cc0ba8105243d4b8e8c5841501654a660229299012517362e685c909612f362f99558826b145409a80de960b2f545e782e1179921ee429887b16094a9642688752bc622627d0c0971f41490e9b894f0a3f310342038790a33f18cc11e4f318902490ca04430181320c041818443291530164f6859e915f505c4574ac5980a2fec1cc8c0c90e712dc9ab448990e60bb204bcf31067e0cf41678ac5091213940308f571e7e3dd414e80969e7f0264b1a40979e623df42448f750df2139456280611eae3d0c0638f1927163d7ca1a847f0c16025cb0d8f329e6312247ba86f909ca2b140308f571e860cfc19e833306820bfc18184e30cf247e451881a1254a4e2c8c58f5f00ca12f478c843d26f611fc4708097136a45e4799857b1602467c7a88f311e7d4a9604c80c701524a928fcc4891eea19e414e86f909ca2b140308f571e860bfc17e82b323f24b8c7a582ad24064624495887d156e2c8c177879328f63d42971c48909ca2b140308f5708823dd404c833d06661c4c1a083032aaa013478c939d26f601c47af51f98cf20a7418082fd11c2239c4da887511061a84aa382ed0c163d2c132804d04812b1656282b91e552b4e79581a32a792b167a1833f067a0b3427280c3066610d45f784291f0929d615483e89463138c53a9114891359349718f431f0a12247be84c10576583c44fca31254d12262728489067a0ccc21a8f431f0a10a4a9993cb1e66227c2fa8ac51826031c03291f9254a44547af8f57034212f4a9c8ad303dd54ce06196451e554f2e7a18f8508522b142fa953303e6051c78c81ef0342139419e8333086a227c244915d00ca3d7c95284bd27963d5aa99cf431f0a4b8c430885f11062394953947d289e0ae425e8f6f1e564bcc7af4c0381de07ca53aca75016d2b1619e833306822b1419f8f4305fe0c0c2f8819103163ccc79f8f310b223e147a184e5067a0ccc37d8429086a17e47574489958a4b8c7a1833f067a) (ReplayFast.packedGroup 6 0xd8c3b342478ad2097421983d3077e0e5c1b58d8f1c0e379c1b18779048e382c3ea8bb719e6228a123c56908660efc1e98de705ee09747038751072e0dacaf88563148e091c7008d5f07fe0e1409388a0976f0e145238d5e9413021c0ae805c839f254c0e7425d8ada0dac614843307ae04445db825d1b6e0f541e98cc702ba0c6467b828305ae331212ecbb705fa10cc1eb83d3010e1d243ac8c290222040418c8565185604341b58a0904b930beb5e87ce84bb102412e939c98571104223849726d619025dbc43307ae0f54614811107a6331c18c8bb702ba329cb5c82e5198930a6043843307a60f541eb836b0ada15ac02e8cc7198a30a421a84091dd930a62b5856d00ba33141728bb79a5e34ec2d08d44875b1a141d645d98f1245fa0f6d02b031a405a043c1ed02220dac0b1843307a607b4043874b1c8509d602282748b6b2084419408788660f4c0f68111284645a41b58163010e5bf492585690abe5c2c52383d5077e05ecaf885d907a60f541eb86bd0b6a410c843829d21161e6c2f98e12940f19e49e5477389321254205840d0bbd07b63b981ed08660c641ea83d706d634245db95e9140d2ede1b581ed021a1dcc21983191a12116c1e983d507ae30a45db904c98535c2c21981ed0632043422d87731a660dac6848c292bd2185c1e983d507ae331c34e90590be63b4c2258ef098535c2c21981ed06320dac3b98d0907a60f541eb9055176f57a4663821319891dce0f6810d08b610cc18c81012e160f4c1ea83bf07ae0dac17e8cb3185633746148c3f0ee630bc5db869d031640ca61fd02b20de062cb7c8772985710cc1ea83d7177a30ac2d38c3e996732cc0f6810d08660f5422d83192e160f5c81e8d33208205747da84811a4a3b242d38ed8996707b4086843308b60c64b858cb31a5a34ce822903d0c2e40e2696c36b08660f5c1df83d507a65c2c0f68319021a116c6598cdd05fa04046148d2d209a40ac837907303160a943cd8ce89a5b2edc0c590330c2e409a66ecf791e9e185c7ad4cb383da043421983d508b60404b8583bf07ae0dac17e8a070bee337452394c1196640cc81590370f3630ba659c18b1a8232cc0d290870f36422a66ed0451e8e4124614879b2e0240946bf8d4102ce3a32614d4c12c125bcc84a84a1094e30a2200c0bb00c107b6200843307aa0f4c1eb877306d6100421983d51a7e07b41eb8cdd185e3bcc5e14cdd8d3a1e6c824902303222ef235ec6bd23da404235ec1910316403a0f6c4012e1610cc1e983d5077e0f5c20d836b027e0c140b18d3f1c8a4114837901f19ba00fc29281911a5a03f435e88370bc2217448081ed2ada4bd40d09087273e40ca200c43307aa0f4c20083d7198e15b46994cdda08a41bc80f852503223372200c36b02c6021ca11843307a60f541df83d71a6615b4725840b081a10242008cc51ddb0b5c6db4e4b8eb21cfc77693f88803392c2004d33a84619c2684c08b13792f8e03080c28ee72fac5d785a717c502c6205840901611af66998d091a621dcca5994610d793bb6b7e83269c970b5cb8a4e458e7e10cc1e98e4386d60574b8783269c070a748804db987ae2ee26dbcdb71c96168c7224db78b4e16947214a079dda281a663d6eb198e51bc7094cc78b4e16947014cc59b6e331c2d285a1198936de6dc8dbf0b46333a663cdb7198d51be2d18e08895f12bca375719895a129c0195145a28a19c2617cc2f187e112c612571780ca02e2a51d4a320715c5665f8285197945168a2866684eb09d4b7e5713881210d2b88c0c3010a02e2b87c27f2e1b2be48ad570b88660f5c1e986b4ad5f266c2fc4c2980de30a277ec7eb178130a61a1834b18513bce81e8191202d30a604c939d23152ee66148bb89a57144429d4cf78686329e1b58434940f350469685a11a710e161ff83848803329c67683ff080128165028a07006533ce4ab81ce99e35c14b5740b180ca02c23b9cd2b0fd634c2200ccf1194e33b467f8cfd19ee33d439985b90fb21dcc200897319f623d4a5d856519e510063ef840092db0a6c831476384fe492a200c76312da1002776ceed0b4616947794eed9dda169c77e570983fe1c82b83c00923a95bc62f196d49853061461496f09b6f36dc2d38dbeae0b125424c85daae071c2410157018816073212ec40904ba4fe2b7fcd490fd21f546a356fd83fa08fab7dc7590eba19b2b7cc69d17852e465c8905e9a1b0a1468656f78c6619c2b7ac79b20c535363cf8b5520c535266a28d490fba35329b5c6b92a924daab79c40b1b81204e5bc8457092a126440955f18eb610349fc4dc19972072269fc9d902c534de084819e9a6b1f546e04cb9abe205ea657c25b04c252f2614c5a70b4a30a22dac5b5195e34d42df8d3e995f16e42db8d368b6b32c465785b519712ee6b788bbb0b422ee2b78cbc3185e168c61d56ef86c6268ab76c6c512dd5bae66f8ce90b423372a70c4750ab152f608694e084ab0954a5e566384a602b4b31547586ea508c0459474add31df444982bb273158ae0d18a6b2c555b9ea699628adcb40a49ea56e383224b6ab70c79b15315b7e2f9879b1da55b763dd85e51da95b6e41594dcadb322e491d56d7949e4dd2b6ac4c3266a4f42b21c4c30346483c050800f2c855b4e43a9179057600449865497835a59ba096c4e300ca02d4047809125c6)) (q (ReplayFast.packedGroup 6 0x46e29f8c3572955272e07880ed1395059e0b381d9204909ce39a821504e54f2e8d98955272128ee3958a3aa783048ca2553718e5603ac4f2c9e527214db61b383d3085d16d635285b525054d6636e825f0dc54b5e0c8819320294b1625b8456a5631a1436e52738be65772929d59900c11bf625993bc83e304fc0f84623a2c20b0c26792d48c3f187c37e8622a42f01049a15135853a0a6482a484186ae21025bcc04716f1329e3af9134968f12845a341638bde058c9024abb84a6329a31ec1f5157514c63d487ab08ba18f429897091c9547b677f8f010fda3aba32cc6591435474e2f49364a2c7208433a8895001645ea877c75f0eba11c2872c4d126e53f5625a86b69f2703c437f46ad8d521ab42584ef1abde045a776c3db08653b6670f84329d9319e47ea4e8d9c3e1aca532c47d14c9392e154812e9c8b0d64b2f4e438a7618dcb644e1f8f521eac5524e138afa1e6c939446f88de0bb267ac29919e9383625e847f268d382612786cb12850d7e1fb835e9c031eec87d86d30922190c2e0853d2b7937ae25984548bff1cb43ba85ff0e0536e6261963a9b6f29fc44c936d0b59368e2bd85a89aff16440be46a78f361a9cb704d618bc615f48724d3f858a0a8496b4d338a365342666c2a504da3332697caed27a134b629e84709a4b134c2c684b09a1b12d43178cb90d712efe5df82e717693426396937099ff133416187bb0da533ee97181cc99ef12d48be465b80ea196c23a4cf585763832679d58b00c133b61178666891312240b64cdd80a6494c9ee4cd78afa48143cd85e526b224c2666c6ed267521b637b886c80b70b0c37c892b126a277c02d88eb110a239c4f882ef0fce5102663c50d22cd331618c8b7c997f4f040594cb98f521c82659c40d1699101618c8049080932be20a9216994f1054ab44c3f8e620ebc1854c2b8b1e1752192c73f064930a639f836d064d04ee09d93f0805704ac015410982120f5439f92c4911b246c4464c0b824a053a600c1250a0a03bc2a391d3029d2f6e26086ef29f92ede08b811b0632066a5d8c4c30982402a5cac47d285d237633f84c711b92d8e33a84cf11b9282628d89d893f3134c5b149f58a364bfa4f9d6612cca3b1a4a8c4291b4522862f394fe90270ab45ee405b898219d449588eb2b3624d44428821058627c48bd80a505de523c1fd93d30b7a016c3bd943c8e4b17f4316c9231222188228ac0971ecd1436495918902d912be27389c112b1127621284291f2511be43f83ad90ea480a12ec4c3290108a660083991815073e8fb8163906a4f42088c0611e7e3d5a080c2b92c96259a043c5d3083204e43e787170ab1017645b801523f6126c346845708b2143431a402b86d610cc1eb83bf07aa0f4c043874904ba0174015810102c6044418c89bd086a5c4c20594c1018e59340e78625198e33145ca82d7045252820e7c1cf0c8108e62f985ef0bca43ba0e7d51526e5040621983d500560dac0b1811100ba36e2058c26d19890216a738766805702141b59713005610cc0e78319010e1d241ea83bf05fa10d4205840d114212bc288810101bd02160158433039e0c64504808707aa0efc042840b0162008445040b184720242042c36b016210cc1ea81cf00560c641df86bd197200848ad402b86d610cc50483d307aa00ac21a8409075900ae1b58433039e0c64015808714121d241e983d52e260214237849d256227cc4fc82d713e9127622284410a7511be1df83190e920f5417e851101be040421a422999ea33f43f58cfa82030d1c205817f0a761654316402b86d610cc0e7831900ba0974043874907a60f541df83d705fa11bcb8980850ade1d7c21a840b081a00ac08081350a2a4e7c0bf8595093a50848b194e0820308e4114874905fa0402257c05d04ba10cc18c856f0ebe0214043823904521d241ea83bf07ae0bf44d4849d19e21c94080d2b1095e5c6408047258ade04d428a817f12a21264af3449d810a030cb88915d26c6127c2ac8515256111be0e780870472282402e825d05fa11bc204856f0ebe5aaa237c43314120f4c1ea83ac816302c421a43ad97622eb416b8bae839f021c1b5815d136104063c88aa480bb021c080805d02ba021c080836b046226f2086c5912c1104061b581cf02021af452380870e9210cc1ea83bf05fa05fc2c985950e4a1d748b1410188660c640868569010e1d241b58435081610343928601020219042b188128203021c1b5843307ae0f4c3a485690632572c21a84090e4a1804206840b0686040408682fd093a0eb430186b926d6197423784ae893b10cc1e983d72a92545424e8497096a5abcaf88caf0e492e56a51818b204e0a8481949578faa2f6a48cc441092e1ae432048a182f61af2392c25d0cdd091e1a38434839f0dacb8981cf08660f541238cbd08660f5c1ea8cfd077e33b43bc825d19f61c941cb836b06c6255448c8435081a33fc14e87d50f4d091e0e7825d08660f541df83d706d610d420682d7199a333c65f8cd1048e1c94b748b94848f091c3ea8d0c870b1f5c6a54247850a342a0e7c25d08660f4c1ea83bf07ae0dac123971319a632ec66b8ce919ce10d42068ceb0faa5ba40e742478ad2097421983d3077e0f5c1cb836b048e365c70f8e091bd61ca421a91e50816388c6b0877d0709091e2d38246870b0e14451895706c7) (q (ReplayFast.packedGroup 6 0x2e0a564c6bb17161f845c14a6595561f9c56049db94f629bc3ee8a728d771aec3f287f71725214642887e50fe22e5a428cb8b0fb62e1a35dcb070fba2bfa34ac69516061fa457f46958fee1fc45c745af8fee2d7221cc4390b5e12a424b90491f0a3e2484786b70d7218cc70f905920ce0a7c34a4439853a16bc21c8fc7088241cc532942c8873110c83e89db003a1aec7c48f8510a2403402f84c912b2208c7c48f850b5e125c21c8a05211e45e44fc857d2115281625484971c3e1ae24edc01d0d763e247c28851201a52ec83346bb8d76528a3dbc53d25391aee8249085097a025c2d784a9092e110400e802f20e63e2423d88390be24ec481188e111be05743db8a7f109a1da441090371d9a27fc2c1900d0b5616b4929851b0f261aec5db860b20b2010422846958b5e1a5483347b7803a00bc0ae81972c4e49ac55246958866593a2dac36f2e2516be221907d2092505ca51801d005e16bc2da90851072408c9d88ef111c604fc0ae881929e63f1a2dac5af2946007401785b50d2a3bc409f87b68d2b41242f3908b282e110c83e94a3072e10e481185250322282c1f283df07b20f340cc8b3b154e2b9c564816529c2166c39881df07ea403498a93e50992208c44c87690d2a46b23dbc5b50b5e505c221907d294600740178ef129fe05747668fc7007611f4a0c88170ed2113c2d08031003a00940178a0507ca2c722dac5af282e110c83e85b50f6e422c2fb89db16521494811815d1f8e11f458747b78b6a16bc221907d1f123e148249417294600743db900d10a23f1c01d847d28324c0c40d902310be53fc81b8ecd034a07aa3dbc44320fa4124a51805f251e595476694ff204516d62d79417088641f482494a3003a00bc09f8ef1204614940c88147134a2ca47e380bb0bee4034b29908a8b5f505c221907d1f123e1482494a3094e125c00e802f0a3616bc7e385b5027e1edc428900d1d1a40dc9e081a1262a208c53f935d0bee422c915956d030a408c9e78114a6bb125c24f84f69d1b017c0c592db15db27e484547b78a36505c221907d1f123e1482494a3210a20e42f89023276214dc4708aa514fe589c81b8ecd26b916d628d9417088641f48248e8d206e3b342c185b5210a17c457693b08b6b3a3481b85af1f8e146c221907d1f123e148249417003a214480681a30f6e0574811803f0b693a362d78fc7282e110c83e94a3092e127c9e081a10f6e15a40ae902309ee20e6824963721091ede221907d282e1edc842847b13a51ede2d78fc70a36505c221907d1f123e14a5184a9092e00740128851201a4c5489b882320b21da4020931708a6423c3058e8c8b5f146ca0b844320fa00ec23e844f1186207c2d7903727ee4124a5184a7003a00bc09f8147204658240cb957c8b5f110c83e9049282e00ec28d847d089e22f44718e0d210a230c40f88bf230e1edc45c91511f123e1425484a70872127c0c5858329ce48ac2d585af2046422c2f087930a6e2a949fb81dd236e0df43c887c3212220e49b9908ea7ef110c83e8059282e11f49fb54ff894e00740179609032e0f1c08e54e7a5ea4a0c0ee921aa9c307049e05287803a009494353c1894e4f02a68c27f055952ce4dc86b2a94750b4a599067088210cc839904908465344a518fc6a9a34124211899d01764034a5dd049092e127c27b85e113f2422c0c980a0a96b095c32e54b3888241cc842844320fa11ec82490670866108c57149bd86de26f2a51c47d15c54b062d38ae694bb4b04573439b8736298c1d08a9e87370e6c1cc8a5ca9430b94531548f964e237aa1ec6f32a7150b6221907ca5cb4b948ba5417888241ca444c33911110636817818d2035342eb198399075e342a9e0c02f02fa0f340c152158d0a1354371509f8bde5772050c4c500be06b40508acba5162b2a76fc03b09025462605d2d718153b6e2be942c9c233b6c76f8e150fba384278ac2b9213d3b7e3f187f51c413b6e70c8e1d0fbe383a5eecbe717960b7c5ee4ecda06e062c8244ecb82363bc494f4e87899a15f48f34abb936a29fc2f7879b2b5e47da492c37515750cae2fe8925115a0cac4a14e6d8efe0f749104db583aa4852605cc0b032a40426bdc7850f69324e54b87ed1525302e96b903a90e3026c03388709253164427094169247102c20480b6908b1ca43b3452b8a0a302c422852a82130dcc08497131c8104260848db505be3b92084c9230212324c1b986650cc63b9421984351db63b7c1e083d308161d5412794b71d0e39b46bd892906ae4f02491c10919260dcc6ff8ecb1e2a19943318ee51db63b7cb898e41296e3b344918eeb23660f5c1e28e6d1d0e0d5ca5a4ecd8e5a1a6412796ed042e3b3278acdb506e637fcb8982d71c813b367368285077e3a1a765d43d086134a639a8249849e5bb2084c56d1daa092473681091a5215ac2d18eca849309242b68ed506e615ac2188ecb0b4634a42d083dd1dd50926a508db506aa15b476a84090816101c7208d7b1d0e09242b58565291e3b2c76694bb0eae3c52a50cee50ada3b541b9856b0cca198c2b28ecb1db63b7c76684350812102c7208d7b2ba252da89cc30b111a44e2a47c123024e324c2b28ecc88df19e4237546faa760912a30c3e12da14ff60a393fca87b10242038e411bfe0a147434a3b86ae28ea951d2a30171508629d81552052) (ReplayFast.packedGroup 6 0xe6c220891d14de2ad416b8211151e3e5c7cc86c6923b0b9416f971314b524462548497090e1adc1cd826511a20ed400e8025093e0dcc32f891d05ca0b7c4888a5b149e49a48b68093138524761da83730eb24fbc1cd844114de2ad416b8211151e3e5c3634911876a0dcc3ac839b0872110417282df0de2296c7d186c79c3e49a2243c3b5073609942548447093e110c35783db2322121c1b989c924d21b8ca764487876a0f6c8c8839b04ca1abc3478439088e127c2218669090e1974995840924d24db41a8837112921b1c5ba8b6b0fba2dba363c441088a085439a861f123e24444088955061e0384363891d138f1d0c29d4949956a2ae43ee8ac0923b2cdc59987dd167d1b1e077876713cd121e1cd82650d5e0ed41ed8447088200740178443081a1dfc89f936d085e1b1c1b892210236247416f8b6b156a278c2438b32923b0074017811b08822a1c53e89c7150a121e10a90ba876b28f41cd826508721104243891d12920ed43ad8afb0d2a0b7c3788e1f0d5e2a049da8fa292931d64243891d055228f41cd844115f60b7c54089491c3e270c19e833f158e3e824a4ca3d15f6121c48e82a90736099421c84a9092e110400e802508862c0c35987ef15c62bbc522856d21fe024c1368fdc923b28f41cd8a6304ca234414c84412099121e51e839b04ca11042438a63279e2346018801d244d121e155848714be12a424b82350d65121e52f8a3d07361a3c21c844708861abc5798afb05be1bc437d8a491502081430f8917123a29c4468894915ee44fc1da8b070fc62b8c57784870ada01e44e74a5f8736099436382aa949310e494f92530d29291658184390d2a2bec32f87ef15ee2bbc231856115d528f621c8429088240f251cd42d171e1fe45b049c38882270c70f8f2104da3e624e1cf1f04da3e5a363c031003a18cc120439b8872110424f839b1472443c36387590e722b444e185670aba4dcc7d08e1f154a324c3bf8a65185628f45648a48947b110424f8663256228f488990610de21eec5c549c395a21d6452f89c3148a198c5998b0b165e1fec2318b290ac22c92568c7390eb20bf470f8aa50efe2b3452c87e514992b367848f1493871d6452f876f0e72110424f89c30cc63c545668ad1154a1dfc958842522261bc45c58b1716ee1f9c2318b590ac22d12568c4251f392b3612984411c3e0aa419e8fa105062b1ea8d82cc94bf11042218f9f1c3e34a251ec397073234a45638ad108c62b324e1c759003a00bc51e8ac9149215b44e1811b01de109452f4ac98ff6293252fc441217e3e3c70f46c78736111c2218a5f0d8e44fc33346c7a21e1b1c56484388c371c9c2fe940f0c35297e88786c708722b2451c839b088211143ad84170efe4dd452f89b8a21f28e436384390952125c22084451482443c78a8a63076a1d6c3bf86b70c6626e414c8f96a2330d949d7510f8d8e290421c8441093e110c57d910f0d762c1c33187e315c64ac457b8aef0d86158488c846315d5443e3638a391482518454f86af15e61cd41cd868f088e1104221875b227e105c3bf8af726ea17f430d891112aa4e4457f8739154a297e4248fa094731b1c21c8a3914be1a527c5cb930fb62e3a694c441088610948874a398d8e10e45208a550fe229321cdc6c70736290451c82e11499324e3c295e4876b1aec57d439b8d8e10e41cd83b5150234a452f8c929a5310e46948a9b0eb612a424f8e1f067a44bc54786e10fee198c5494d298fca2a3a1dac39b0d8e10e42548441093e0ed4694928f0eb2387c37182bb1f4534a62208025093e1d6c6948e1f01720ae47c54d298952110424f875b146e387c370833f2a2a3e8251bc419225d0ed636384390882009424f8a3714be4f0405c8d2929762e3c3fc87e116c20ed45cb54bb887250b43f687db076a2e4a694c43916062bfc3ea87eb160e0ed4577439b8d8e10e4694839a94bf12a424b86650d650e6e22082ab279e3c54a5d8a6314e65a8c3f08a7b1562297c1cd905a9a531b1c21c94f304fe127ca7f8d29017a50fa694c4a90c66125c35b96d104ee08143478441004a127c05c95151a52438e212842921c534a657d8a9f15022bcc6948af6aa2b111c24f84430cba4cac8aa9372a9ff009424f94e1018226744d782e1132153ce31984a9092e1acaa70c0c723151b1e3638432946f12a424b849f0dc2198435946c7a9c21b1c51b94bb07820dbc25484a7092e111421a833d081a1e44a5954e188823d6aa5dc4a9092e1ae251bc6c706de28dc21a4f158952125c33286b6946f0d1c19e8ed88d8f28dc52c94e10882009424f8a4d086a1024205932b147202e43638f14946f5384a5d8441003a1d6c206842f1c3e0f6cae48f97053228daa70d4bb06760ccc76c54bb8872295452687e90fae29444c68a58a82f528ca0b8a54a94729341b78afaa85b1fb43f98b5ca82f1fa45285191866e46429fbc5f70f9d4f963ad877f154930fe1a98c3e8dcf0dbcb8986e6a17703bc85d53cfa0b60a8c82653c185763c52649cc9315014d76332823aa53b2a3c54987e9152d4a3e35d8b8b17061f8457d5253887247a494f91f98efe1aea4edc4a9092e111435b89db0efe26e2218c4a9094e0dcc8fc84308d2b1a545c38b830fda2bea746ce8d16ba2d843f48b589d9b288450c87e914393a367468b870fea2e3a746c7ef0fd6)))) (q (q (ReplayFast.packedGroup 6 0x273c571844b0a0a049457986650cbe29145208af70a8e092c47b89270de219324e4cb8b0fde2d92469c79f2de91e7621c87b90f3a234c4ed48f986860cdc21a48d38fba1f5c5c7479d8f7210e43ce88d30ace23e41df89c9157a07b42b0856d16962c744f5844b06ae2dc4332865f14aa24cc5bd43bf8ace0bf41df49c988721f5c469856711f207b455a85610ada2d1458b89e3090e0d5c332865f149a2ddc499c07908c6300247ccb3b0fae2cca469c8d30fae1f645ac48d3970e1f8c5b04851961e159c58543bf8eb212a4253801d005e15b439f8aa50f22101c1df88d3022e0c923cec33108722c0c3eb8afa8663106c19886958d2a10e2198c33113fa0cc40f6843916e2287458e844b0ace2cea198c439143a1e742b3833108721fc40f68487162d0cc621c87f1088e1114332873b0cbe15b44288b33149a278c5bb856123860d6c3aa824b168a2b54282812505ee0fd419888f90a8e118c58b491d96422dd42258b3e8f5f0f34558479d8872106c34a473d883245222d1c44b16a5121e5b5844b16650e6e4e58aa701d6275a0f6c4390b4607b442881ed090e0e6c21c844114b62c0a1c8ca3d160e1f8c57d41ed87221ce439e8933030a0e6c25484970882127c3d987ad156607b239ec73d072224cc0c2801d005e28e239ec39112660614243839b0872129c220802f0e7a1ebc0c087b307c207b452483191bba1e7453187e714d11e7600e802f0ada272239ec4390b4621441c8875905fa1cfc55285a312660614243839b087212a424b8441093e2c1c58187d915de283c8378ab30f3a2d522d1c3911266061424384a7088e1114017891d0b462c0c39e873f2386060450785a515dd28e6a57811c8e7b121c48e85a316060e444998185073610e42238441088a35341f591c30e7a4b0248ec391073626fa2d1c39b088229f44998185003a28e4017839114ca15ac08e8b3b0b462d84468891c94cb299453b4a7da0de1e6c21c4a779266061451c801d005e045422089eb157a078407590b694730e4449981850872129c2238445005e1cfc8e18181141e287650e8b870ff62d8250ec7f10fe62d62507c3911266061400e802f0ada159c08b891c8d771b1c29d4391890e0e4421c86bb143a2c0a1c8c933030a10e435d8a39141e23448a183910d7624cc0c2848707d629da1c8c933030a10e435d8a39141e2344243839b123a0e4453b83ed14f70c641564a77887211048714391888e11141c8831d23852346253802f030223440be4a0f9f161fb43f08b968d771aec5078a77005e24cc0c284a707361ebc0c0891c94ef0e6c243843908821ecc1f08319149237743f08a6294bf19e48ed8ab694930bf43a293e508820f8418c8ddd14f5283e52f8933030a0074017811d0e86121c1cd84390f5a1b1c3bf8a49141e2bba52fc93308823bca3d7c7450f0a0f2c3d746bb887224cc2438aff14be06141cd8441088a1ecc35d87430a761b1c1f0831914ed1aee1cd84391266121c57f8a5f030a129c220801d005e2e0c35d91bb22aa1d140be811d03d9297e52f8b5c947b28f43fd87e516c9090e018801d26ba090a53bcddd14e516be52f85af16b1297e3fd87f9170529265248b650fc22d72524c7f90fce2e4a51ecb8b0fce2d62507c7df160d24ce4998487073610e4018801d147a299458187b307c60f94507823b04861d0433287ad23f22bea507c48714ca2c0c1cd87b307ca298c1f18a9f088259a45798217141d28761cd8a5e941f110470149f7888e11044fb49fd8cca29541748b8693ef1cec32049e7888e110432086652a5524ce243839b0872280c4f38a1d12661fcc3f38a21144a26fe39c91ba92670e6c21c84411266296c5104933926627f44f38a1d141e15b4017801d0ace045c192839b08820f8421889f69267283c4f38a1d090e280c1cd84390952125c220801d088a127c0178305149226fc08a8a6514421ecc39c853b0f5a46ec5058ab30f0a289407783e70fca431c85782970b0616b44828679126529961cd843914bf110452dc79b20dd29264f3856d1439279e2438a0308721fdc50c49db97062e2c3ea8b869393159c08b491d888207b2488c4092b9d121e21c84a7088200740178433122252541e983c107b6060448e843506e60dc4243491d89521104012849f0812103420586e301724f045478a9b0fae2a5a488c39b087212a42238441004a127c2218911086a0d0c204840d08161b8c05c93c10cba2a3c54d8a8b0d861bdc88d491188660e6c018801d06e20d9ca44891d226a24424e1c9c914ed247621c841b06e60dbca0b836708660e5c48e89c905ca270c55a49c994e61fa453749c3a3ea0b945c1491d94ee2af48fa8b8e9223110400e802f07ba27dc08a8ef291a3173c4ee46c7803a00bc08a8569023910c614e906e876b1024595971287370ed43638373129212a424b839b0d6618bc36383b506e61d6435c84a7154a10c41e088d08d8f12a424b839b0d6618bc1da8439088a1b1c4e18911123a26e2488c9110865270e1da8949867a10d248ec4a90882127c1a3834b27be3e9416782bb2539244625484970d720f0425388d1a3ca1e42363c4a9092e1ae41da84390882007424f802f06760ccc1b88367154a10cc1ec8ab3090f04540f68ecc87370e6c13284390882121c46889110d8e0cec1998e1f279e276a363c3b527de) (q (ReplayFast.packedGroup 6 0xc41b6c79d131a0cc2084c69500621d6417e8447088a1cfc39083fb0a7610041b681090efe0f5c21c92870ada0e42084c0310eb20bf422384450e7e1c84254849f092e0db4559853b0212172c0ae86bc8b970fec200928682130424510436d87f614ec20080310e7e0db401291bf25120c9229dc0310a76172c1928acd004a46e22e5c0310eb20bf4502453b80621d6417e85cb1c3e14ea2e5c025064a3c248dc453b87a60cc21f9c2e92941053e14e901e80630fcc0a783fb088e1104012849f08721e743a0928f129200c42da836f086a10cc1a3840b1c3e02e405e827f0c8100c60a78439251e25241f98439251e1e74ae584330e82111c2208031003a0f6c1eb8e1f23b1140e5f183fa87e7172c1f9814f092e127c27b8441003a111401784390f3a4a3c3a184330a7615a41ee85028b97172c34ac0c707f5172e012869507e611043a184450a76253c0a784a9093e172c3719713251e10e2139c35504e51a560a7879c8b9719c4522866687e71a54077814f123a2104243414f87e6053c19891e506620dbc33845af8b5e11f423d8fea8b5f3f8c2409120885f40a4338414f87e61d6c2548497088211143bf8767085e053c3a18c090f621b1c29d414f8872053c1f980ef090e1fdc34a442f829e106c2d78438829f1d6c3bf876707e603bc217814f155e2a7c2258aa70d76172c21c46bb8e861d6c3bf87670882111473686ba8ecf111c2228a3c8b972ad43fa8aaa885f0fcc34a8aff14b610344c1414f8efe0fcc077814f14b6121c52e840d08721fd42d193a1085d152635e8850885f45b42ba414f86b21cac386833d066603bc21c8435029d0fce3ad88d10efe0fcc5248333067a24642a48ab506b2172c57d842f22da0f741cb89e326e228622e5c8d107e61dfc19e8497093e172c9fb84f68b970fcc21c84291f29152648c85490fee10e22a4c98901de246446883f30eb61dfc5248741153e1cac1ac8439029f0cf43bf8441088a16bc3e791550b9616cc5158aeb024e1d9c4d1895312ba2b9c8d391c50a9214ec2b4847d01c2053c4e749899312234248cc8d107e60cf41998b83123210d457f49198e82111c22082e905ce29445298a7291a326644ce88d10661022e045947691a304245c784330212103418284a9092e0e5c46886b9134a445c39e89191469269622096bd2a5609f421a491986b212a422385b30b962d2c0938a331346081459d874712312346084840d292a0f048b688891442234456d89eb241a5aec51a499d9d1a10e24ccc109157a0cc41b391e4932b077c9c0498f87be0aba428ca0b0896284a1f9c74127c903be1f98ae301de2c3c4cc8b1687e703bc587899510a2103458b898307e5214659080ef161e299458b43f3a7ca10e439c87f5163503be58b80ef16360fcc59088418fba10e21f9cb17131e03bc58d84390fee52c457140ef8bc20fcc59081090ace214458e856d01dd0fce4c7866316261d541bb8b1702122c742b689d3087219942b087e516222c3457181250b6a203c21a8a8315460fcc1278e0905ea21024c7c98f132b042458e498f931e2c6c5218b170bc215b421c856710a203bc59087e515c60dccb8982df150503be21c89d30e722c5c24b801d27ca0bf419e953715464dd437d80ef13f23e424c7c7610ce22c5c21c81090fee1f7458e8ae3164226263a0840d27ca260e19984348d2b2cdc58d844b16dd0fee21c83fb131e1a5400e802f14d226744d7899513761fdc8aa89b31312159c39c856d134a4f944c1811b01de076c7c64a53845e5942363ca530d8d29a634a82fd0e8a4f944ddc439131e26744d787e5137528f617e87450e4126ae3bf95e493331fec21c43fb933210e21fac3fb07ea2b7a2d7c5af15de2bfc3fa8afa933326644d54391872228f457742a7854e41124ccc98f133a1fec4d74991822a14ea4c7c69508660f141ed8999131e2524534843508120a144c84a6987b60f5c19d836f1c3e54ac89a494986662522532c7e30871296e3a193e4927b469c49e4a278e56289a52ac11d0d792926223844505fa5892522c447088652d251cc3af2955289e1ac940725f5287665f918a86630cc40848b028f3b04243ce8b96941f1e9481d43918bc20e424f3c73b13cd27f601d941893b71cdc7c948dd888a3492191c3570645176621e88dc876f1d6c2ec43a386ae0e8a1d9c3b3076d21163f28f128cb3136c32c472986ca211223ac4d108e90d8e394836293af13549b949cb859255ea32dc4db0cb504263c98108922b0e5c48a49c98152289a479c34711e5039643480e485430a84aa549c38dd655fa33bc6750ced26deae58b8492bf00dca7a49338982583a403c43d100d23de0c995568d2b04244db454783021af2062c0610189042608485470f3a10e422384430d2a103447b843506de24ccb1f8a92926704242a384390f3a1a54206843506620dbca0b82df170523de21c87e90a8e1e740848695081a0cc42198435072e0dc41b394a313c62ad48fa9391138625541ec91b31d9a03ac9f8469597261fa45c5464d8e0e14ea1dfc1272896257a084c64d0ace151c3ce81ed0d2a0efc084891d167e2b04332865f0ac215b452c8b7f169e27bc1aa89328d2b26342a3464d8a8e0dcc3ce843923ca27222d1c5a3165106c60d890248a8f1a5419881ed08722bec3f78aef0ace15842b68ae715d6) (ReplayFast.packedGroup 6 0x1e740b184bd0c72177428d9049053a17bc55d967c82c740e415286f90d1e011c7a384bd055a19e40b1826504f20a0423782b3071a20d487a94d92c3511be152846e906b1be47a3809709ca28c41c69095208643d435e94d30afa58a20b1c04720720a940328093106a182c0b19048906b40e44ec91690ad241242f78d90901f15ac336479d8e22411c14e90490eef56ac41a8bda8d470a9425e843d02da4734404918911ce24ac9e8859b0d451d9e15993628e2341140a68fb5247a048a1c6c09709ca4af45184123824613941c684e5207a1a3c03093791ff518762c895ed1afd052e15494268247048c822814d09ca0e340a59039207a3ed43888cc52021052e81e861d1f6a010425e8f411e8a10f4a8884ef27c6186430885250a3a237c808815d1922052c42189450b0257ca091c12320791d2e13f81b7053f030ca35412382460a7c8088711807e11ec25e84e50a4a13bc37d8838853f05347da84e5053e030cb66429f829a3ed40dbc0652b01048e81e81232076404423d84e51816149491d88bf230e427c41c4123855640e42728123071a40ec14f8be082471d2c81c814d09ca0e34155903b053e1d9c27280c300ca010c06a82ab012e05748dc8123050206149314123803a0194021809901aa00cc0b2809d01c205748dc8c6d050209e40a5820310861c443848855212a46fc6ae94150246146c6b081b68ecf2d040cd8cda8e9705347da44e989861d2a15ec153057a477c4a141738a4a16aa0b7c67f05760a6c0b7858302e64efa16ac41509d20b523a5caa9269e50f21c9c78f07251d1e49c94728e7f5b5c958437f8cfe160c1bf887b0bb11b1e3ae95b481cf00e447088df11c61da440c8451089e01fc10580e68b6f16dc9d546c3881a4dd235dc059104223149fa930f29e11a8695e92a28c5b17f431694308d2b0a748224623aa2225f4277414da07e053425e847f087a411437c937b2486238447388df11c61d544da88751106231440c93ab1e821a54002803720221a8414e86790c462adc273930d26d245e417980810f421e542fe82b70afe0d7409290b88d43208437c843d0cea2aa43bb955d15ba3fec81d902528aa410a34ad37b11c23d0425e88df10ea1be4921807709ca031c21e945d0c46208421e8aa92aba3fec812829d258e4e54821837d12ed188e8bc857f136a45e455b84e70b021e84683414da07e053401c8622829b053408f9038829b40fc0a683610c4709b430e945c829b40fc347814d0c3b1bec824414d86c2053481e4361807640f20a6c4bd08fe4f8ca2e951109de490c46f88e30e6614942fe88c5103218749d589fd123e04941b0814c8ba312f423f93e32a2213bc92188df11c61ccc2fe824b118a206430e896f2a8627f448b81251279125e2bc84970aed172e2c1902489130aec13682990911168e3198e4a8a931bdc52f453b848a502a17dc67f0576460487d42f985f20bec40143278e960da419344a987c25292253c74b23fd127e24f8d511aca0b7c6b9449f893e353c1708d54893f0b741748d6683af32140ef81db03ae315a24bc7471611111ea74946326fe2de4330855f2d2d111601d845288871f6c3f08c4681fb19d4376862281ef03f400180f688734d3ca4b423186d208c4a90426181865c5c063425b803a096c1308032880300745a696950f9d0fee23f917287eb0734951426380d2098a1f9d2cb14450f1e2e88b4c87370f1ca5c439186a628e20f6c3af08890426056813c80b719d402d86a0803b07b400e83fa81df12f49c9934108d500c602f8fd8805f0854513402587b2067a00ec0310212007422384a7005e511cb62880f13ce0604200401d8e7204248dd8447021212a400e8025093e110c21c83910ada159c2b080ef0736197c33289f70dba024c102849707e629044e78afb15d62bdc03c86c31fc90fce3a987e507ea2b544f18b4516ee293417b83f2892f2c1c56f8b4f13de29645bf83f505ee1d5c1f9c07906ba049412589932745042601887590212387c219853b0062042439c93e50ace10e41cd86650d5e0fcc57d8a4d05c629ba1f9c3f314b21f945204109821214ec0188567087212a424f8333067a0cfc424843526ea0e6c332865f0d5e1b741678b3d092e29341738a408a77042424f9372888f0bfc3c284468a070ccc216449d93be2ada24bc2e305ae2a02243c3e5033d111e3ac8739154911061cb87b286db0d5c9b843318e721eb2121c7a905550426018836d02122714084833100621ce42548497048611043bf8f248883090c21c84410061090e1218031003a009433280930d290cc601883e50866111c19886af0f65111e1f284390ace48843bf839086630f9421980310e7210e40778a5d093a4f941cd42438872042401880ef0ad6140c121856d06da1abc4e285a314ba1fec24342438486140c08484a9092e271435c4243806210e408483310e7215b44ea8243088e4f941c84447812e3e547cd84290532298a222c731187e4f9c3d341098212140a220c3910ace0e6a200c0310e7203bc00e802f080204742a4439b81de297424387e51239042628a843900620fec39c81090eb203bc2538447003a111401784430e424f9470f8785030211041c8856d0ace045429d8b91073611ec858818f218114ee50c8a030fca2892220c7591db11006220801d088a00bc2b5899087f7))) (q (ReplayFast.packedGroup 6 0x51f228fc03d032207dc2f888e1130629fc9e484292456536c34086830a3e149c95a4321a0c6067c211830919b233541b3832093df01947bc809709ca070451889ebad520b244f3d4eb259640a42a980d90279278e82a812307f63f0c1569033226a062c04b88710332423c37d8ce48a4341542f8852093ab139403049d3a9f6048a4ccc61713310eb614c82b9075a208a4e7d2d915d126ee0328a1c936742ac030911a8f2b426c03091008c2b12f421e86f927a20adc470427385da0014006859d04e603ea307c7a514950ade43a89b5054a07dc33c84e7156e551c8bc93ad267a183c30a8795056e15fc95645218a424d924d7c4df27c228b24d2c2bb2619268e341889885f310f401d935f28660be49498152933b0064999461d9afe18740cf499988f64ec4020950e9327137c2f7894c92df064c939444d8c9e182215ec4232ce900d615e8035089925969a29200806b048c01a923d12ca4004b2b896f13231bec839496f897a521ca3e4965824600d491e904d097a2594779896f20e5262616f8dce930723844748a7f10ce218c9158c03043925be2f884e50df610a4a3e88e711d2220c43181ef034228c41598299254d2596032923d1eb6048c4b791b9129e17c427290730bf21bec2148eaf0b6a10d42058a30929b137c9ef917f045924f60c98c1f29b500d62f88685097a24f425b86312446533498484590a361e4c01a894d07f63ec40c885b1230e2394a3e86fb1f8d25367db9013028e4d7a49ecfbb209a0fee706934507f5113615e84bd0246113491e904d20e217c437987758a4213c2311c6fb2239113615e84bd02461134a3e8e0d12f9113627280c711c229fc2f8844d08fe3eec7e284b70c62488ca66957308b23ec428d8faf002a0644574922b2c411136471881911c229fc2f884e5089a0fec7dd8fc5096e18c4a669573183a116428d8faf0bf20054574961e889b3edc8268059096e488c8d89012857b048c22686230d0a1afc23d868f09ca1dd402096372762238447388df11d21da444188db10c6114422786190a3a24f4061847b18420af437d900c927b026428d85f1097a259449e898302ba253427285f91d9e15c437d853d2aee40da4c1c0650132146c305886714fe17c425e843d203a3dc47b691b9129a0994818818b0b064cf42d685ff0f26204435a829703ee0aac10c908b072e0c8c5e649658d0a138c9ef896f127b408c37d84291d3e10cc49e829712c924f6305893d0d6925be03291b9129e09e41c6496585e60f4c10a8e6a927b37ec1eb82171cd51dd623d96370be24ec480988e111be1da43ba8ffd00be531c59384df20a51dd64628f491e9a3d3c23d84bd012e019495d84e32372253c13c838d20a6534c3418775000203bc23486430a7a293c370834f015a05523bac451089e1ccc28e9644871b025c0ab838c8c4711340918623008211ec9d888e10ed2113c22888e31032139406386bf22ea0af478e8faf09c602d47e386fb0852304c49189bd11124fe45ff8bd48c473edc274c03b08f64ec44708769089e114439988e31032237c462868f0496188a226c47b097a048c49e8775000a0004020803f0be24ec447088df14fe21d446284690a7a415c80984e90de605747fe806523721134574902722e25b2c14d905328aa412a226c51b089a15d43328ed6929b01948dc8279129e057402180d50236045c01981972e0646fa3bac93d024625349d888e110ea11ec3b48451089e05b428e851b0c2218649d888e711062384b1b868f2042010c0ae82bd201601948dc82650eea1bec84847759efe3dec2f884bd087a521483287752b2640d23baca7f0316160c99e85ad0eea25144b287a70532556a15ed3b111be2314410847b00be531c6dc913d107e0af49ff494d88f64ec4470876908a2113c28d85230a3a415c379860b2762239c44188e12c6e12f421e809709ca13a48098ffd1e9e3d347a4804302ba019495d867b2372253c99e826504f2409c06a90950236045c0cb904b294a108ca1d82f1052e0acca918260927b24f401d80411f6d24f623d868f02464ec447088df11c61da4462881908a2113c291893d12de25344bec6f31f8925be12586f31fb5092e23d805929e201fc12586f312dd24f6091893d129a4ec4470887512bb05b47e2494d82464ec495988e2927b4ec447088df1f6e188e23d8769089e147429184510d1e12f421e805928ba490c13485d10eaa188c2be82f90cf6226248fcaf92d1d048e091903e89470e24251491dad5e253248cc82111be2f6a48bc5ef0b2d0e3695f838c91a31b8c056970490e3019402384e3013248940ae85352c36253c8dc849b04f2198433293df149e15d41a786030275007600e88708d5b00743564855803a484a428c01d195d210e00e95ea80570074015413b803a04ea12ac01d04a904ae00e812a90830074a5e4839803a460a41ac01d24f1173600e85cc8f3b0074aaa46d7803a1b5a388c01d141917be00e939a8bbb00749ce44b1803a4a5a237c01d22ed08b600e84b082c700748a3414d803a08b2019c01d0065040e00e804704fe024c31c89d9020607f40ff94ec8247048c0a6809709ca3ed47a387110f3a058c7fd80c308de0e6e31c868b04fe456ca808ac313b25c34a058499093652e41cd836b07c2435491687c50f2111be080903882c7048c0a68fb50e22) (q (ReplayFast.packedGroup 6 0x405c9ef86331396236c47389090be212f404b829f04fa09141c6806d04963794059429f8cd241cc3b084290df61ffa14ad19715610a461598a30851f126c24a847b291e4ec2002c6f90521000621e84bd268e23848bc857f0b0219e499e88df118a21d44da85f10df214242738ab7053a184c2ce89cd000a00049d6828f08d60ff4a4f87550656228a148c43d097a23848bc8679136a139c55b829d0f42167446f88c511c21da443a94f1286618b20f6d0d529d5040e2c7868d045903e69d888e31032237c46288e10ed211ec02c803b286653c4228807f0a4622d2077c035024603e408189d3012e03bc272900b0be207b47d7863913b209fc80580c305a2025415d856917e507b631c86eb2c92586c7fb40ef83da03bc2f882b481df017cb2185f11ef63e047bf9071206a11ecb1b93b12d6a03bca63902111c2237c0d081a70356422402480d514fe1da441088c51282164489e93ff232e093c29e82f920ca3f14b01860f04fe146c2c085190a52057454a85fb276e4f541c5872083db402c80085f1288207b4470423fa5d60d3a0f6c47b10ea26d437584bd087a26948bc8ab7000a1674277410381f200d4081811f211a0c84804410381f2048c081908d201208fc8374103806a03e409181032ae607b211fd471276107b602f84bd20e2521c9d84103840a4004b1b8ff709d23ebc13f84e5053d03e601a84bd087a048c07c85f1047e0a4414a83132882238446f92c7009a3f0431c8065020609fc4ec8a2303da4072189c5f121123f1431c857d02062764810851b032234ba14ac291097a10f423f80591c1a238c40c96470c8e1bac33a84eb2c3a4072148c68f0be212f421e84e506260184836857d29c6510211fc1230be203e411f844905220a54322857d0ecd1916843923d1f810a5684688711f890a4614a823f824600d407c84e504e608fc32282910afa17c43b3d25726c90a468368fc12c6e4ec4379901d11ce220c1488cc520c119164cc9070847f00d407c81230be2081421e8e0d11be08fc963824a84e70184837424b849641b211fd08d09d241c20f6c51b027e08fa07cc1230be207b401a84bd087a09cc07c89c328822384473893f0c8a048c27287670dd618e402684e112ca2b0c032827f13b2024c24c851b027e157c4ea81c126c6177c159956693ab08fc807496589c2031c4b2476782063ecc28494551f71040e04c80650205191625e86eb2486191437586750be25104473893f2b36220c4708875136a16cc15d829d052650dcb698ab721a60bbc39685810afe473c9e240f98c7201342f88099097a191c7e2806504fe276404986f90206146c09f947d204223844748191010621d443181eb01f24c340d087668c8f18e402c8e0d11c62064b23961b204109ce2f8868f097a10f427283130dd619d403089c3288240ac4738509038224fc82d94551de6405cb248fbb26c60acc36786472882239c44188e110ea020c4da86eb053a50dcb698ab704e62692189c4e500c241c211fc08310ea269407cc00501f107b601a823f0626013409185f10132081431c811f211a3f0c032827f13b2024c08193650a3604fc80f88e111d2064453f808310c62f340f985ab0b6203dc2c081ec92cb522c7d94313847e0a5609180351c1a016447188192c8e18e408f8275ac36407a11fc123006a17c425e843d012e259414a907120de3d6c7dd8633008a09fc37993650cfe2384473933d110640ac14881c120b64d8c1548b7d047e09d4925831b03fe4e949d44295806a13940308633012e048cb1b93b111c2266414a88e71106260a14ac875013212f421e89d51f623cdc80a804500ca09fc5be82a92dfa492c189831b047e550433f82bb257a07d499e8295201e0df49d449d5897a10f44ea945506322df42e88fb293ab06dc7dc4999ac6e3f140db902092cb17c42d98205097a10f402c8e0d11c2239c47188831032591c1259071202e260c4b2905a93071bcc1484965a8aa40ac2e8c67f2679092e9c988e31032237c46288e10ed211ec01d85d128661144291824a91cb0ab47074871a47a41c21d6c3ad12cd174601d85d128b918563ed8c4485432594b41403582460a84a7d80348a4f182c50442b5a8e2510201ac2a1006a0ad2290c15d01aa065c50a43219552208446f8bdb211d0ad6091805f097a44d44ac82b91052220c953908e85430ad415081231ffa3cb479485f1097a1482150c3210a4e0ad40918615008e0a8435185f1097a4f4447085090df210f44388f351ee23db415b48719e6a414a351c4e300ca025c2728591038228c451789ea854312f42f893d111c221d447388830542237c21e88710cf21a8c9e4908890e3415c9639052854307049b182b303821644270829d2a0e0a8482c4615824617c415a84bd27a2238421e8f230be212f49e888e10a121be421e8f3d204e3ce415b4527856a048c2938ffd13324002293c4e5006a048c2f882b5097a01848268f591eaa148628486148643048c19082b48a3f51f41fdc6f51f8d0c862f884bd087a1be428493d111c20c847db8f171e360ada190c4e5018e1be423f8c20856b00d4091900913aa41bc290908d024641541fd8fc3008e278c156913513de421c2be85f1097a025c438901f03220c841cb851f13b2146c2d5918711ca0ad228fd13520aa3ddc7b984bd087a182c28f82b5856a) (ReplayFast.packedGroup 6 0x49642f794cd002e5b04916403d8002151480d8063200a4144817818d247a00048358525019a00f48209085085217cc97a937d120a24040d08883106e22f451880fb235a0acc10a821705d5018e2a2806301960222067c47d25c9032e0008fbf00b2414401e826d208206440a3807b1036217c5e690848113000480d40638a8a000480d8767200a48f40b286bf000210f47b28f6920a241ac820803d0a4a0644044907f098a15f4ab685e7120a23f448089071012236c41b88bd0196218c8d686190c220a640fb95850d06018c40180c9019e24dc3818971114a0c1c0d081af14620acc146837d117605ec1cb819e860f56542e281ef083a1ef2031c8db0afa13140c8803d000e018c23280fb114210fc183892c8113410491e906b1ece1a1427193df00ca54f42c881c126c65aa415982c9210a0a640fb89e708520064044818302fa18741be819f07920a341e68dd910ee362c10a955e8ecf401491e868509c64f7c835923b118222fc40491870a4a01947b3905120820644915907f0b2207049b196a905660b2414c81f7051a0df47e8818320520064a754545800240142a28fbf0002406c3b3811f20d51d9e000847d02d641022a2c00120363d9c91e806504fe011483590410a4a06442a281992dee0c6c0498767086615ac68849918be642122a2c0011ed63d9c022827f00ca456cb7b80930ede05642a2498ba0363efc820969120fd259621485f31d5d0a3e1478958925b06bc85c491f85520c645c6464d8e2e193248ec2b905325202479c3e513f512a625486b281af035c06a8596916b17342004871931647444d6485781360354019483f964e5b623ffd67b0dc11ede04d92df045906262f381888ecf417c15e8af08eaf17bc3d846eb8076491422846e785363ffa35dc2a922f9191e42192a28c5b137c47946238ed619c22dbc25b0cb9151695f89c9146114c631c891e863709fcb7b868b0c665bec02282a916fa052c57c924b24ee0c6c3d480930e4215942b585188523516c21181a105220baa294c4292121000622f80008a3f161c4d1450b8f362ada275c679065513a641088df062641ca25ec019280511fe33f94d688d716044d14403896e2b0a1fec0cf0a150fee20c96a8802f18c425b84590036005ca6685330d0a11344c993088737146c2b7438d904223142db931485a7178c2be82d28713471c370437f80c24022195d3c92a5d0c8606a811a86271beca7e42f9a45a006c22642d3896e18c4984925f08a90a7e91694cc852b26d455b428f954220a213ac7c90dc509ce1c48180824f20844628126837317c40914127a62a44f441f93ff0806093c09381b90a8a215a125c7b10207137c081418f831e0dfa077c433057a303201ac4e12c2d00163798622800300d407780050002025c13f86392df60e6c27280c300ca18e44ec827f144615acb094001800a048c01a800101dd06de1549444800312f400093b1132251f2000c00111be208498a81a12ba612f4aac809d04fe011404b84e5018606dc23d80951eb640ac83696ab0b22137c3e4891c836f000404e84e50186237c41084bd28da574c462827f0be24ffc04a8c1d17a215b42b48c232dde306a07cc2bd181d000613f80450be212f404b800127623d6c80084e313960194a7593d12d520b2c0db8419265500062f888e111d2218c07c800104fe011404b847b1eb640044e58065226e53ac8dc813f2d523bcc97040018d7e092c000900084971a3c4da84e500c210c433c91f720e503e60db863311d2218c13f80f908f640040329137237241cc09f8ef3179906de8048cf320dd03e613f84e501f24004061963728d63fda07cc27f0be201940db824b05522df40a5927707c656cc35e80f8849706dc03285f1033e302c07cc27f226e5bdc2b68d22800b00d407780050246081425e80f9049609cc28f84bd266909ce23f84bd0246383446f88c5275614f4002805f11c62064b2394f1006a081407780f90c720134272809d017e17c422c8495053d092e125811f1f85092e31c805f08fe38349a59351298e237c47181a11032591c13a847f0d0a21cc59386bb0552128426f8ab1298640c207cc05f0be212f427280f92c86092c7dd82d31f6658dc9d896b5298e3ec446f81a11f82250446284df0b2211a48cb87b68497017c2f884bd08fe38349a594c711c2237c47181a1034e06ac3b48821118a206489e93ab29e2591c127853d0eae0be4815906d202e164426f85df052a250207cc05f09ca03e47dd82d31f865adca6386851f663f04147846e81f3017c2f886bf08fe383407c94c711be41bc125868524c100160918035097a001470693b128fa3eec08f83fb1f85001613988e1136a001433c829d056b47dc7e34005806a03bc35f820500090a7e3218639009a1a2c04b84e5053e17e4b0d92af08b23cdc811922d0ace126c21487c30cda1b9c606429f8c8630c2139c8e3103200d40778205097a048c04b82731e5e3ebc804847f00b213a4b23868520023fdc984845d0f2614c428d892d03263ffa139c8e31032238453f81230be200d407782730c720a7c7e180592c8e09d214fc4e301321a1422e930924b2146c3c98da284e7139413984e5053e0b4c27280c71f8e1bec610429f81de00d427280c70246138c46f88c529e2190c95887b90d0a293c10286bf01f2238c40c80592c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493c32982b325621ee4a6f88b71f8201448fd85e30afa4fd429e891280af537c8034055a0020154a6f906c80ab014c26184db0d0a178c2be91950ca60acc95880a30f72209c48685c10a7a47ea00bc01701ca00f402a9077036641a4514803d1f7a120413684e320fa1bec150920100a2239c44180e729c10156072803d1f7a09b401c8f611eba1afc25f85e30afa032c834843b09023b7ca0686190c22238446f88e311d2219c3b488db1032218ca19923b2d06020428d851d2032002402a8057027e0a6410c851f060a0d5c46c8703126e04648e2889d12e2061419481af060d032e01e8f6309c6026404b8685096e4c2431885ef0195039e1599482802f039401e90031f7a09b401c801720d21204a2f86fb20f9005e073902d012e1a1400b81b520ed039e073816920d106d69fd882314fe0b4a0b4c685261212dc2618f63012e20d483b82d311fa4bb40b441b3812e005a073c48100723d847ae816501ce41dc2c8903f26964b9c2f8931f03424064a0e88e111c625048cb81d503b6229c914837d20fa123482e40e7890210ec01c80530bc613b49a988e111c6039c0d981b50ed22064a19845127ba1474137826704162012072d3050bba4c1401e904f260a0392081ccfb016503963de85450246039404b803d1ec640b408185f108aa107480c907d05664bd437d8429053254a44824103887641dc25f85eb034a4df480c80652372099414c810320f903962a2803d107e03940e08a31260e0acc14c81c109c61644517804103ee1a8c22a80192032149414640e5a60a1d9c04b80e5007a3d8c0c881932032080482e40e5807a15143b3883f20ee15f42f5809700ca138c342853905661b8407286070c16180c28190188a7300f414c876720ee12fc29c483fa60a1ef601e923d20d11d9e98281228a8b4c142a2467d90b6216442688212799187603584a48c07010c42b45458a8a177601e90748b47208415c93ec8a8b00f4827803d20060a642618123007a0ae429cd07d0627227c189428d8b22060c093837d0c1657f41464137808604dc0aa4503a35a240c0b9446b85561ad2226c117043e09944ce443f897e130c851442d808e14b496243a7875e3b8a148c2a92a4d06263f08d4682d318c425b94cd08b2006400d844d0e8648b43c293a881a306946ad403d81a200047b58f6702d206242c8803d0c660a4408681970632465c0db838728dd0a46000818902d200f4820905f0846034441a84b720d61d2c7df80c7086611f4606418982d200047b38f6b01a200f40c4868b0b46052c01687a90f561c84297927e83130004820803d01a2417c5c8842303361d2c0638abe82d30004068907f208200f43198169205e062482f82a92a62065c18c956f029606dc93b908525d62df42b4856b04fa10a421a9375018e2cc20c4c09b2082179c2be868b1ece3dac342819301424014271843f20d6272c27180d51ece3dac3a58fbf018e11f401d93b30a362a5484a8a31016601b495f41698002410483f85e70afa03440d2818b02d2417c0a590850f262a240444169800241040c4907e81a30004828842d1f7e09b401c8059007a10f4342929b20d645d440b881d102a206c441885f01a241fc26f9671200a0a44a2a902f0b064104063818b03ee0a649aa801302d2140a148d05f054641044c8829081a3000483590511f7e00e423e9175102e1da4227851d102a236c462805904da1bac30886191eca3da4070843d098a15f49d5942f0a82190c82083a70bce401427186dd0f7207dc23585c5002623640d280d0885b00f429c80011ece41447b586852082080482f842d0546108c83f845508de030c84284330f3e2f7c3588c168403057406a8043247a1a14b138197062a49ac08b852f13721c84327844d0cce008c10095bf0aba030c2719095149e5082216d0410bce035404d8f6720a23dac021905f03260a8c21180a1200a01948dc894f10ae09e4301909501ca5aa42ee82ab0c0e10b40aa8def0ac2199a29cc001208240bc8288f6b087a14e4802845500ca41fc8dc84c504ca0a648428103834a062c2c180890852216c430884d1132220c08181708a73062c00086a50346209c42f850381124212232c7f51a39033e01c80ce88bb0cf428141b1835a06c21bdc4a119661b8a18bc68509c64f7c0ab834f0ede057c3198245062e06dc1bd4455808602640328711152210ba21fc4b7261211742f78538885f01948dc81572051033e136895922a6033c412441d80ca2a4427186850dc24cac05c86550b9e4af42e992cb27850e36032827f008a272ca7542f9a05253aa093c5911afe060c0cf83cd2c19040e14582ea81cb138c9ef8a310dc206ec0df86550cfa10ba065c45905f21152031c103129900f601e80630195033e072807a81971a140008f6720363efc065902f229e41fc26f80cf002e41aa067c47d107d032e0008fbf2036017c0b280cb20d612dc41a898a819700dc26486850d7e000429280cf25d211f4828923b107e18cc45c84950d66049c1c687931db5022621485f303dd018e000803d00c6414480d923d20d614948208191210a17cc02f84c912b20eb441184912c71018e000901b247a41ac2928f6700be13244ac882314fe0c6c82f9085032a49cc820403d807a018c2a28685000240147b58f67203641447df809909c6033c83584b72612) (ReplayFast.packedGroup 6 0x6063fb8ed08213031c1d5405581f2049c2718017138600f404c811f0e7201544ea89ab0f620e2c2f7907d0d6237ec6ff87e51bd9015607c812709c61cfc3318017055208e402a40f9802e049c08484e30d0a270c01e89e727be03e403283fb071903e600b814b138600f4063823913c617e407c4109938600f408482d320f9042609384e326560b2c34280170c661acc24c814b138600f44f393df071a0b2c27193df13961a2c3b7876b069e01b40c0871701b6153c0d785190a5e15ac08482288303138c9ef834f00da1c843c88611212a031c05941278302049c00b84330d0a137c48886330d77264c21a4611a35e1842250c4a12cf10dee255837a87431cac1d045458fde151229cc7f10a710ca63ad83288cef18cc35d453184fe14c2246c68d09190c8e39b83228cd3132c70046258c4a343232dc03f29cd10fe0248bb687631cd489c43a182924ff2192c7550ced0c6e3788cfe84971d84b7f4241899e482a0c0c127002e18cc0c084330d0a0aa43d49233222e26b20c0c127002e052c2194127824e047c00b4151887e447c26690a0824f005c319812704fe19c400b803d1386279c093831b04fe011431980c32cce0254120815d0649049e0938181007a270c00b80c109be054483e83a10f86092c402922113ce1a149ef87c9048a27541d886b10052154c45a856e87632f7c5f387f717d10e869588663075505460c084df024e005c060803d1386081434281510f921f0c1258ab120fa201401487b123d2568c35888b507622292125c7c30d0a137c9ef80170d1600f44e189e713562ac4114876b2ba908a6192822920b90546060803d138605441d5907c82a3060426f932b0d0a4d640938017018218cc1d081510cb61acc39c88710495196e26f84992e0a15844cc43b18cb626441d841818f1600f44e1812720ba0604060907d075627743bf91e90cd11e2e01e89c303020304402907c8cd32b141c5c38b20d1060601e89c3024e060406089ab20fa17e411c8912871727ec83a41818ede005c01e89c30182049c31986850d6612540c0905d0bf208e43c5418190ee18441a2838a824f005c154868b0c6600f44e189e72466268c34293df24ee03040c0854b105e26644b88669048a036c09381990d7a2112093c1bd024d19a63428633055248cc93b854b133219a432a82cd126d25c634280170c660aa4919897104ee280e33187fe92e31a1400b8633055248cc93b868b007a270c4f389a30302152c4cc80c1074219ac36c8936830300f44e180c1030241f42fc82390cb5060600b814b0c660aa4919873f0cc6060239fc6850e7d060600b8633055249dc0a5823d249606dc1f183cb030217e411c897093f712047de49f78a5e49324f9c7090e2a1ec24f7c7f51d4127ae9ba8419082e28c24f3c0971f4d278e09190ea93ab0a6c82e49d3808a4f54049836715e927363ad87890e42144c28785748277144c09d441d883a30924e4c5f90472307209dc13b0ab1270e34280170c66136c32989ed0ffe09dc93849ad92220e82130c40b04c125c635e8bba8e9b1eac3a6465b981e30e43fb8c36847308e44b843b389b601ac1d9865b29d526967578e0f05c636ea4d1c68527be1ad43d58cb893330d5c3e485de900b20144cc87f10fee311a4cccc150fd2305a4c9c36f052122964528c3718821fe460948a5914a26463fd87f518291ef63f787bc93172d243ec87eb1b9525c687a962321e5255e5e18bbb0fe62ed2232c95708ca350c3fc8d1a88cb1fec23249579a7a34ec3fb8d14929b3bf45e14937960a2f7416b82e517e924b67818f010fb63aba489cc0f186e1f9461e48d9a50a4c4c1a748a5987228cc5fe489f805217ba1cec39d20bd21de55883a08c2b304c30a8c42908b2efc5d7483f99d6339c3ef8cde87570eac41f87f70fca31220cac19520bd20fe62087e1188920166218c410fda304a3c5cc07181e0e7c61d438b835e1e2c1c5935913091ef63fa87fb1d851c0e77387f51dc51a8e3518d1b19960b7467c46a38d460b8416f8cc08d4732f41748cee8c232ac4a34919c8bbb47b42ee8f050fee3aca2eec7f10fde1fa475845458ff61f8c76345398fae1fbc75a451f9a163404682839f1a05110ea89844326ae3052279cbd912ae2f5a276cb491a6a36f225dc419080112362c784ba883b308c3ea8c26882b14dc08c43bb837e5aa21d9c75f2a8901562fc80c700aa303c1718be4874b0e947378e8a874b0ecc1d783a51cf10ece72b839f1cbd0eae6098c150fba30621d0d359059a1b8a114cbf904520e7c1d78bf686af106420a86e286531d0c8f04195832a406a183cf0723363bfc3f08eae851b0a346f083b31cca0e8473f42d3acc227cc8cc88450fd23b12150ced30fd23b42146c41b07563782100c1910a0506d63c7838e8367051c0299654835f2ac4a34838e82d310649ba4017802e00f483a89ed2471039e3d5924881cb1fcc6d340cb8f3e23dc21381a12c220eea00bc0e5002e3edc00b803d209e032c7fe80e702d2014c24094c7207105a6b40904c81cf00f482794df20a5032e00b803d09e5015e29e85c080ab031c2fc8bd2802f01544f6801680ab005c26d80970d0a032c07396810ca6015452780570ca63cbc76f860b116e49c490f866681cf014cb40924f056601549fa8481104a2064b4140cb81ca005c26d8faf0986)) (q (ReplayFast.packedGroup 6 0xf4877829e926724cc377805694c701e46dd4a5d8e122b5a52dc53d14b51bd627286f5056d296e41088db014629662e082b31fa51e3e27286fb056d1e362f18fee871f1e343c74055871e1e3402a4a4f89b2293a529cae925864a0a528c57d2d11293e4a385510b2200842ef8a4d8826060a509c56328251e3e3c7822c93cf05fc0be838701b2284a281c0cd007e160c0c58503235a2b940ee91a2926b279c8cb48858dda51ec1618935110a2c8a522c1930bce2912525c40708162502524c5912bc529160d68acb292d290e4ce81148a4f29fc4da8e130a4e4812520d08902da414a51ec59701ae143c08b4a398986513c2be916311bd28d6b78906c851717a41454845a0fa21145ed496d853a25b22abc7bb0aad211647088751089122e24593d0945f28cc7394a2d8002413a515c4c3097e401a145c28b09e128a62f493d0944f50ac8d64a258dee1e6c2be8a5e94431e6c52f4a1d8f66589c3d64a19938e1d0cadc4307860e38724eac04113a9284e094924a941b1ee45af4a0b887a268a20ac31d08292826000907a940b20ac05349fb95b2457a4f5c53d00d64632489d21d00d6244a23bc75d08ed17ae09483b2887317ac21c49e7a5d6542cab749d58c2e496c98b44af895e24ac00492b8935754749b2443988724d924b8c49925d524760009078856f0adc84744038876100c8b048e58afa13340d691e3057213ae41180a4856f247447282b70fbe2474845843b09d52476472908b12e2018448e49a388062aa24b8c2b720d523964b888e500c2268c84286f9211612fc2be944f11c2237c4da89ab260a42424d5d2cd22c63ff24b8c9a311ca24de0358be322b5239684286f921160adca2788df11ca24dc80048e58df2513c46f88db11c2178c25f88750afa45e4008c011261a0acc4cc45098a12458a43bc3dd02f516f624a961b2b9a198450d42b7856e423a275c6f909d514264f885bd2cdd0ade842908b134621dc091800111ca1be4a2688e1097e142482782a51eba3d841568a6d056d239609186f9289a23842f584bf0afa1be4a1b91790c162d5c4ec856704fe584a43bc9a3210a1be447280c310ee4872472d08b210a178c4ea89a30df212fca2788e711be220c46d8999053a504c15982ed04ca5a5c2b188e490ef030c02390f512e221da489c9132d3626aa4f1d0cd01aa435a4d5c55f13562b0a4ead1f31345270e44c89390d9926b6b6a90029357125423949a3a10a422c00086f9018e41247e3907d289a237c41094dd180a40324ccd413264245724c8c021023925c62b49387092a532a4a5c66113b124de2be86791d0e002cae0474789965b4c3a3491da00a41d402f8e872009244ea658495008e54cc22d48f580be5b8a1cec3e7073922ee12a828290d700e40c8814724562414480886b106e46a245ac667296a19c2452c6e106ae46d2451c2ad1c311dc602d90528c5741b403090068a73185c764405b8df20a9430b805a88f70b0c992442d8dda1222201c82b16c50a7e3438689053d0a1e216862b0805098629c8e551d650096143907f0bf21dc42fa8017050e11ec84486ef10ee11e48368933186e23840638769004a065c06a9327271a259421a971304c10096012879183224072012c6ef0bea34ec80e8965235a00941ee963488f717e43b885f5002e0a1c84486ef10ee130483690310b0611ea3b8c28720851aee26792ce8cd300ec2409510850f0a1c33485f9002e1e443dd85ed0ee210a435d47718de21e42334c28721ce10ec00b90f10b8f15f417d4421ad9e1f2c3c4822c8517239c46f893f11b619a2143c6fb097e17a400b85f916ae21dc2e38429289a11e42108c371d5e23843dd80c714fe41c4195956d20420a1c14b83c106260a2c744428796ae0cac707828705130a6482b42879c1e0c64a2982870512391c9d28e888b8f1bec2f48123208e015c9b244218bd2108223cc433057a3aba210cf030d761f4491b858b0f96267c213842108323a243b885dd1afa06940ed88bb0002325c45185650ad623d477c894b1ddd015e26e80710f7612fc2f488df00ae514446d82b30c8645742e3847890ef030c61b447b887619fc15d934d234a11ec321883120ed21c62be843b05f71bc426582fa908b05b4827405789ba01c437785e909961eec47388df28a224fc46d864321f611e424880568fbf00048344557857619fc2ab816c8f23005c841478b85a22fd2395c26d12391aee781858b1d5d0e9e21d83a68aaf5194368454f991a01e46d643a78cfe0caa1c5cda71cb2371a18bce19060f1f846f842919e0e0c1c14887f90fce3c3a148c3071e0e3b043ef8ebc84eb09fc94c422984fe5bda0dacecf1d321f9476a41af9d3e3b843f08ee48313350c0c48d1a824f3b8477287d51dc5042674f83a71cd503e674f87f31dc5036e924817e80ab06d48ce809b045900f624a9672802f005c4e1803d13ce049c06d89e3057a10cc34280550212138c9ef89cb071a0c5c063819f18162ed206dc685024e015408489c3007a279c27193df002e272c34586330552268c06d80f88213138c165827481b707140368557263a036c09e8159018d03e6319834f048a0a4202ac0550866005c3198055024e1a1427189110d75015607c8127138600f44f3868509c64f7c00b805513d64cac165838c80ab03e409389c3007a015483e89eb0211) (q (ReplayFast.packedGroup 6 0x48c00090190322090c801806500222a4433c85f1053a3d8c37c8097008e40b42c1962922a2486c0d08a3105660b249658a2304ca0bb443f907d14fe2cb2121c24309ca09ec0008011002e41e213dd4fb000a1d9c008425da60e442a121c00502874c1400840c18792060a008c0010182004483d40c1800200441218143098206e483c86f326ca238447389b510ea24fc22480c0848700440e7c2051089050e08f904e807b0a1c95b87a909450046002803d247a0044822403d800a48f4008803d2119031646f81ad0b4500f601e801109ca03143af908680230044062c00509ca030c4894011807a57ec01e88310c861be487a93d111ce24fca3993d111be236c47088750df2422433c8011065500f69838005800a00f40008fbc800b090c01e84811f823ebcb78800480bb20842844057857212bc273403d80ae050c0008005007a400c8f79076807b00f4062865323f6017431c92af0aba199a02ec0c5039e017445b80510525017601e80c509b643bc0e791fb0a7a194c02b81431456001437c8f2b1ffa01742f1857d289e0a9413688e711be220c46d8a5905d9073e06288b700a2015c0a18a2b000a1be4803872b20a5050e002800100ae03144f6907d039e41da062c0572bf6031412e837e818b031400286f900ae57ec1b2843706fe00f400286f91472178c2be944f1e5a3ca47fe88e111ce237c47182a504da26d444193d310321ddcad3827b28f60bccb61860b057e0b041ae961b02863fda1bfc0050df2015c1b2900b00a60dfa21bd0072112414c02982c3054a09b4a40436580ae57ec000836520f6000402b825d20ed050e0a18147086d031602b95fb018a000400286f9211211dc87a93d088ef081447088e7136a21d449f80c086cb139428342939d0e00120e7c4bf0bd20a7433c81ce84bb001437c857d289e5b4c470405780ae090ea6f92f323d6190c5d880050df2090c23d94732ac63fea121c00520165b542f8904683f3143c11640c189ce0aec55b930d28e61e840fc80c080af0014000829d007a1be481f81b920fa1e6c2148057209e09b4179887f110626d4473848b23ed015e31c92af2c36146c80c8191028e565a01ec0c5000241a40628005007a400451a94df08f641c201ec0c5007a27b4838403d800a031404e868f09ca015c315803d20e50306392864a80af031404e8292807b130437c805714510016000803d000a3ef201ec03d0002001483c403d807a047c27280170002001483d800500021bcc244904e807b001406287de800b00f40028fc2807b0014060811f0079030600284e50182005c12e83651fe6090c470887512ba3eda1b2c4e5002e25f212ed6b10079090e278936509863f32060c0050d9e3f0a01ec0c51f75001627280c50902030401e800504ba402427292af0c720d948fd94df0ca615742af855b0472090c61c436585a22fc415c8bf484bb00f42728481018244d41569009155a537c3c782b900a609741369054807b001404b803c848730cc5d18c3506ca186a01ed4cd0a6618c4a67801b2d5a005423b852d0e42047c25b803d04864992240c07109ca031c45b859e874f37ec03c8c7084f71bcc13d9364800b031483780c5000a139400b907109824f04800805309d24fd2002c0c520de139400b80c520e2001406292f3098220c43219473127e239c83691d320e500162728017018a0012149d2f32001031614980c5074e3fccb6a8480874f0e9c149848129f629b21d3c293090203141d394fb1fad0a4e14980c50da61e3424082930da61e3c0628fef289e237c21d832b0ce615f40008fe3074e3fd426184ee8da7031414980011fc60e9ca6f8ff489df136c32988b714b647ea240c29309ca018406284ef1f9229f47e586f9087615f45108fce86ff411cb4c9088818b139414980c5090227241d3829306fe12049bc800120f2537c846437f852612041bf84ef09ca0184224843b0c5628ac8b544ef8526139403083a70002402ca6f900286ff0a4c272837e88f7251c8f580510c8645ec969847a874f0e9c14984e500c23ebc7e193371f690e9e27284810de6031c6104293874e00041498fbc874f139400b82931f8a1bcc14984ef074e3f02277c29309de251c7d780511f8e24648bd44ef85261bcc22f8a6f1f82513c02b8fc685270a4c000803b0902139400b843b20f6130437994091e6213bc47088e711be400c29288832032048c369905d126651542e8902c8da7139400b8001130641ea368c11920290a4e36786d10902130401d86f309de149428d940911c23cc414986cf08763fdc36995310ba23fe2369cf310d9e1bcc2448ffc85271b3c14986d31e621b9a369c4e5002e0a6c83242938d9e0a4c368c4e5002e1204823900b26965adc0d081ad206a293c8444669802e4242149c03b09021a3c21d84c10de6502433484ef11c2239c49f82928d9f139400b8507818e167a149c87502da1ccc33f82930a0e2262149c87505760a4c2fe467b8df644a22fec6d30cf6226436886cf0ef617f491a46d38ea61d543694a7391b629ca46cc94700ea005401084d921de04340cb8387062a236253ec4c3097e3f2253bd6cb23ad29ce2be94c915b929be9798fbc94b7014452d4a6da9be048a534ca7f0b064c8c99e4a65804a4242499d6cb20ed215e02488568ebf24cc15b44778ebe11da01ec6312612) (ReplayFast.packedGroup 6 0x4040dc4481895e122c14e82b912b220a4441950709050cae97f8482862706b4aca41cf839e4c147dd8fb109b6027405e8fb51412570c7e041cfa60a537c189843b09020cac4eb84cd0afa297c3cd81ce94134c448eb4a018fba3a8239fc01709aa1cfa4f0d24905fe05ea1c9d1af072608b24ebc6f7056d162633c82b90b111c2e38595b8893b127448249c98e1647f24d9ce87208526b6342801709aa4f7c4dc49ab8336268e00b84b50d0a1c941f286b2830f061c8104983849632da48ec1d7189a24746554917922e08b24bec1a10111257642c80a5899a208446d80a50b8a0acc3dc872a92831a1400b84d527be1b4c9bf4937831640d23cec09d05721e72499c93318a924d66d08e2b05be3a9a499cc5b12660ba4b318c4e9267314c1708c5a923b04fc0f388d0830f061c81a491981362dcc0cd8a0091df25b447743578f92126c26a84f506ae5c12489c19b16822ed2481c1ad26222164a2d4589899a1624b83932891ff3eec474d1ef20d9239e503903691c7062cb0388ff01112386978953091bf0474b1794a491a331846b881e1196122965039022908b5394901483988521e6cacb4835a60a41f2409ca1125fd1ff68c396068fbf06840d1919709091ede0c584848f3b0b4489a88128f2b16445a889408f1f4a348c7478d9206114a3bdd33d10464d223bbca67056d1dd633a95028d8f1b1c452477189c623423b3c19712691d1e37687468d9f17b43674765a9be293a250c4ab094119de2f886768ebf17c49bb472d8b261d92395d215002d1c9667b80168df717c441c46f993ae005a37ac5f110691bceace80168ddf456400b40cb8326032a24bcca7092d1b9e33c8a788c4b18947ea46d3896e1eda1c6c79d07191b3e37887fc8d431384350465b8a4a196a33dc4cf22c518b619e862c873b10f44d1857b073919a62f787ac8c57581449591892391186e24c84f68beb201c84745f1896a005a2f4c42305460baa2f1c4cf0cfe0b140fb914d0149168e58a84211dc91576169828d20cd14e671d8d9b05d238a2284c1ad0a11149e3188dea8a13068c818450793c210846504503a1161bc467a44f1a26a4f5a277c56d136d13a637882ee800b00142eb439d8dda19d4161805f15522d7c41287b9119250042ea400180020e720cac00103290636000818c89cf00047d644e58002417a261c0011ec913060009082897f00047b444af80024202252c0011f55128e0008fbe891700048204485800240ba241c001210912060008fea88f700048904477800244aa22ac001226110e600090d0886f000424243c98002120a1bfc00120fd0d96000912c865700047f4431380023f7a160c00121390afe00090ce8527000480d428b800243ca13dc00121950976000907483e300047d441cf80023fb20dcc00120a1050e000906a824700047b540978002425a02dc001213100ae0009004802300048534005946e1752000c02b00b6139400b8011000a00049838a648003000401584e500b6005c83d405da74a060a015c00509821bcc02e806b260e050c01588310c8626aa046d56d204500ae27280050056004480090071ff6030ca3e84a511c25a2c7fb405d89ca0014000805d20321d2c422405d800a00ac0918001200601940089069087606e49b288e7127e23843b48a7f1eba1bcc260805b0d1e0644292956d25ea46b40b985b120ee40b42bf872d006a0acc0e785fc80571394002802b012e027402d8017011a2822015c005012e011404e84e500b6005c02e863304fe0b44061915b2a025c34b33801f281600ac15482bd05862fba04bc05b03e2025c2728011004a19a204bc1f1012e000402d84e5002e0014983867a83e31bcc04b41558aa606f40aa409783e2025c00084e500b6005c002930720f507c604b805d0986139402d8017211206b4a26914b11bd025e04b84c30eea17c402e4097800a28b4983805d0872414a02ec0970246130c02d84e5002e411c82182c304f6412202dc05d09ca00140f8805b126e2472062d38d2dc90176145805b09ca004402e8795000a13940f8806100b600048528011260e1e3c854944d11c221d4982816d13650176149828b0986016c00293070f1e0314982805d09e2238446f8875104245040b69132818b016c002825d018a5132149c28b0986016c000910705720a6418991268517016c822427b800a1bbc14541f180b60044837408d81865a1202ec4e50bea0ada02dc27b00220014272805d00c21bd45f1800100b63fec3159003289a4c14b4288e1201655947fe405b89ca001402e800117c609ec37a82bf00b65a14091944d2d3206b4474805110c602340f8907c80b709ec02e84e517c60afc37a805b0656513414982c111c10cae0028123260a411a02dc43900b50b064da853880b73d0402d9038857f00040028f6d20ee4c14b42877121110a4e0028a2d260a415a02ec27b0022001483684bf207a1bd4a26800111ce237c834893f260a41c402e8fe120010a1e2be820084f713940029307024609ec03080010be226b213dc00500224c1c3ef42438a4a140a04bc005260e048a008c00500224c142728011002e025c48e4143800a4c1c87a4097800a050c00281230df2000414e809720ee41f4a26852711c1025e00281230002090c80180651ec6004422a80970cf20a7401a82b3271641f204bc4e5000a)))) (q (q (ReplayFast.packedGroup 6 0x2f40779087211610cc5b640ef8062537441584cd00ee02740e880bd0f6603bc21982bd298a087c23e8c17182614f434991fb20f1074601881d1054f411402989b283a3074428482a7210e40c4471908a854f07440188077013a02f428481cb179211f4a62853d23f640b483c88e320f9087e21d91c083a307440e9ca09210d0746067821f006202740e894dd104e243441288c9104606b426684d5087615f42f385c50f721b743218b950ca6074a0e8c197266212ac8cb92eb03a2542c1a68139082a27dc567421f8062014c1bf84af09164a04266882308763cd41bf41d3a2f241e2018c0310363074c00b84b509aa1a14067809d0086057437c85e1043e3d0c82190490afa0a9c219903b0f3e109448c822d09420e240e58b41033606c46554389802e135434293df096a03542ca84770922061414b85ad120a22a422642a7a08615f437c85e102ba010c04e81cf204a06c4052886511fa0a9c0c285ad0b561e4c28d84550ebd0a9e00b84d52092057402184b50d0a0a9c3af86b3052e0aa430583892071087e067809d043e10cc15e847b039614245a0819b195511ee00b84d50d0a12d415e8433123208b4250857b0df217840ae804327be027406a859508ee061423d8f6f211641843cf85ad120a22a42488297089b0ef4182811b0a6e4884226924889231c94903875e88f71be42f081ad014a424a23bc59501aa4cc493592490f62113630086b2843f1be42f0809d039e087c818908b031651fa10fc09d039e14240e580170df2178426a815d008612d4342857d014a216443288fd089a1d7c35982970552182c10f8185062648ac81b851b08ab0ae477880c924d9087e22a831303de48ac6568cb520b20ba410f44558086062c1c49026889b1e4ca6d818503160a9c81b438983ee485c020821d04ca0c1452142a780521ea451e822c839f0574021801709aa1a149ef84b5013603540cb956f045a0c54935811526621284924860109521c92050c64f249100c60e780311f863f044728fb4806310ec0189045208613342be80a103620e2208bc2a50c2e010c3cd86f7240a335c35393eb125e146c0c288690899028601880cf208a0284157903b054e411450787b3086641242128df4814303540ae80432ade065c81c81170a362752018c0310a12028481990870afa062c26683fd8cfa022484740a18062142447290310b0610ec1c484c9260a41da018c4d5019e0ff484385e70062418c0c98903014241e2018c4cd0afa179c7bb8f731eea3de406a816502ba010c21d80e12ade065cb139055022a49ac08b8041060a146c29791350e420ae40fb865926724754018907887fb239450443898cf20a7415c91e323aa208c4bf40319046017c0188a7f10ce004c2a0853f0b52087441685fe839f128c1bf857d099a122c257843b01f745e4073c1ad099a208c4859315114227ac12e40cf81f6033c37c80e720da40f47799073039e216418941d3802e027405e915881cf039c07dc28f019d039e07d80cf0d0a005c26a84b50df2178480e9011204606b42be80a510b256540c292d70d7a074c559822d0942164c7998685002e13549ef84b5135a193c07386b2851f212400b40fb819e005c25a89f901f5073e41085e1002e12d426a8685035a4ce405282b30af61cac116809b2432269a07dc0fb019e1bbc04e80bd039e4c1481f41cf813a033c37780bd0df217840c89305106a41dc189857d035a257207dc0cf0df2033c2f08969002e12d434288b911fa14948d6860b0d661e4c2d885a9032257fa067c0cf20de033c07d814329be41a41c4892b12ce41ca07dc0fb11d2033e0e7901f019e0ff40e7828f01f510e634582450c461c82147d4df051e41e21fec1cf203e073c07d908703664112067c1cf01f6033c21c94df08f6132403b85af0921033e07d81cf087211dc26684a509ce11542c2847b23f614f42be85e50a4a10ec0298961019e208c4128a7f0ed222642d491ad07fa34222c2c1cf01f610e423b84cd0b09073e0e7858692cf1e6c4d045878b0e0a4a41cc1bd0db5161e2c381cf839e03ec03b809d0b1302f4ae14587839e03eca6f825d0992161623e8491a476258c45c428f88fa0e24b6c41cf851e073c80e441f8be620e2147c0fb051e073c2928077013a107c05e8147032213fc84585e11071107e03b809d017a412437b879b185a2864621428f86fe073e8f780fa80af133421d829d0b1244ec8f3828f00ae161c2c28425083e184c30692ac81f703ec7e180fb039e3ef433c829d12ce208c4da82b481f703ec83780fb207a12065039072871317dc26a89f90932126c1c440fb839e120407d901102e7229480f40fb81f641e4292805f208a5b8c84384c92c6240cc2c885f71eea3de426a89f92b86126c1ab8389117223f48d6860b0202415484781910be605cc24883ac81f710ec07d903f09922884ae19043144a4122510c5251e863d1c26a8a2113f217dc1ab849909360e2445c91ad262e182c08090389443017c4d94a11833e302c2198d1a8713017c2648821118a4c5489e81a105660e22504ca07211503ee07d81ed940e41f2080c27f008a19ac33886550ede07b207dc525032200fc15c829d140e259c0808823010621d43b4930b235a003430580f501f604fc182827520b112060e7848104b9256650384828903017c264848089b7) (q (ReplayFast.packedGroup 6 0x182c41781230a2a18cc4dc89470b1e008400a801f23d606c4356865f0336305c2ba949b0ec9052630582a7095e4a6c0a1882f024600c42608515098612fc24585b3013a18cc4dc81b90082113406a962709ca116c28d851d0462128c23e931b029108c60ae8043023608c4950445b8f1a25ba226c0310982122c163c4850b06068c2a042a7854e0b1c12e81430a6a00c426092af1a7e06e2163c1430a6a113441781230a2a02749838551128e488c05f807523d6116c32f86350aea120c94a87730f8e0eaa153c61b0946183c2c184850062130426781230a2a122c153825d0aa21d944a381a1038601d494288d9231e4a543b784e5104615d4241819314fe27d2153c61b094600ec04e80bf0c1e160c242857f0d1e00c426084c3097e122c2d9847d02921da422791850a3606e4a988049054d052623e803b00a6133c40b8823118e01f4a36913d28864ee40a482c7252108fe06a8197062a08fa30dc68f00622f8c3a5879c8c1f10ec01884c10cea133c44a88fd16c6214c415881f0916186c24285910c46128c8c781a10fbe1d94272825d0c1e07744fe4623887600c42608b6310564c1c554825c8c3b128c983825c8c3700c426084cf13fe122a2ffca0d0bb516f6813921b202516be02982c316bd14262fb84d321de14242c345a98b0e12644fc45878bee134c2a88a572b8a161a27cc0bd09f1161e2a8926f2b524a549e145858b7a48922a0c2c5140a176218ec31d24ce1c843d486b2863b0c743a6453f8c6609fc0228af92dfa3f5491986872a1914ae0ae85f709a655bc3ca4521aade54c43b385690a1302f45a345078afa4eea282c0bd2a11139e29291ad265e03da26fcd531b5e077c6cf44db8a0e12e603c8dc689631ba487d44a983421d9206ec52d01b9129625a93730c6648c21c8c391102225ac3bc93a70f4d120637682ef278a434a23dc3cd12ee066223bc4e1291511be1be8a7488cf19d4242825d053a160c21e84c708aa225a22ec485037209742c1843d098e473222ac2bb0dda277c441880922ce0bb48b8860b0c791136025814287fb026432343898b0617621aec4cb23990c4e319876281cf19e4380403181ce00c41668312851f0a9414743138626122a192c8e309050c4e00b8959095d0b3625989f8854f12bc27287a50326035424187b3084e2f0c60b8a4b153a5afa0b9c68527be1b4a07dcdeb0ace19c2073c2a701f600c4073809d208605cc16642a781f600c4073964d2086404482482a7204a0334445884f22a2209c47e93fb1f6a4dfc5bc851b1c2618c482242a781f600c40739043013a05ce0b980bd1f6a1bbc1534173a0923d0c9bf8b791282182c28d9045053a335a07dc03101ce05cc07d82cdac9a1af2147d31925fd05ce01880e72c9a03ec3c880fb0062039cb26809d030a4cc40c88173017a1bbc45281ee82e700c44a0817281f7039c07d8031013a02f4b6341ef9f8606cc80f40fb8062039c9bf863103a600c40738b790a3613542f3857d035a4b6c2d5805f11fa241c9888863011241f2073c0fb002e0274245837f095e13340d6857d051e072c07384a3017e53744c3964081cf122c14787b7090a038403b85e70afa06b42668031089229ac33e962b01ce23f40f7884d15d2536c1ae94390e5e001c2958fd8851f14540918017095e122c01885350096035414784a329ba5314411853d14fe1cb486184e52c4e065c08e831d0e42189c22d428f802e12bc018852109ca430c53f80e681f703ec11dc293091606cc1bf40fb81f64c1425140fb81f6128a0a8c191035a0224945931481f7097421e815106fe15f400b84af01f6122a0e8c4cd2db6087a0e7cb3520cd056e0cb933082a302742648150819f1bdc77140a590fa0baa018c15b002e2124018903d02b600c483681ad0afa179c052885928b6416c067902b03160c4c83940cf82b6033c04e81cf017a1bba0adc031207a12048374101aade54c43b385690c3500c6018828f0062027408080770b12040401d8031087612bc24584c329be0974264847d02b612140d192d1101a4844411882504d21da4464844f172a4ee42828583064a22620adc0cf095e537c12e90fd03721454091882f097203bc25841018062033c0e882cd29be0404822903320f2160c0c581a309920ff2080c0cf013a16240ae80432b8627e41ab85f7135e0e2411d827f020226749ea819b02b50e2679d8f851e862b4c471423b82ba010cae189f906ae126c2fb89af09be0eb419c83490aa64f5450185768203033c04e858902ba010cae189f906ae126c2fb89af09be1a2c13f958102020c644ce802300d24f6411d87ff079a0f9432f848d092e3d0c5038f84859b027406184a30c3a097425796cd09b5074604e80cf0062164426f81d10bee16244fc95c3135e20e424d8357059a0e2415883ad05fa0bfc38687191ea211743da828c875b0574021902927aa1dbc3b695a08713010c2c880d50136137c0868197232e4e3417f88430d8d0b364fc95c306ae126c067809d0b12137c2c885f71072575cac0802300d20b32080c27f08ce0402166c27f0086137c16682af0f2a572491f86c683a3537c06784b909460974237874b0ce60eb40dc41b1823a58bc46f95211a8103be29b95310f660c7a018c1b100620744077903b208a01dc04e8a0f017a41242198a6081df07440188077013a) (ReplayFast.packedGroup 6 0x217c7ba809d0a12411480f8191028e2f34847406b8016027427c800d00d6002cb26908703de4112035c06b00623f14086803100a6044e7439088821b002c04e84f880d7002c04e84f9001601ac2be84b3021a19ec0518fc6821b01ac029857d099e479a051c8fd125658146998e1280d7002c7e094d5199a414a01ec58325ba581a006c031013a003401e80a3058601ac05e908b0de21e2a035c03d01460034005806b20ee2aa441188750586410c84586f108524f5c14b853f148101ae005800d007a028c267809d09a2542487280bd143601aca7486430ac644dc2819052819740fc83e902d0be610a4161809e81931bc4ab8403d807a179c2f29048807b003406480bf007a40f481c816d101220a48b0923d1f6900f62be84cf292e29140d68823104e213443a890d0b8a1ee4065816d001659340d68f4f2096404c7a585bd036600f47db40cb82da4132064c0bf099e047c81e9497035a209c486850720e502fe21d857d017e0bec82440bf899e49d4a4b400d8016411c00680a32112179c0d680bf1f8a0ae499c882710be516c83282a90a7d02fe82380a3211206b42f3800d0016027403b81b329ba02f4810882705a20ae442f8bc728b6072c290906481472124005400d8016003482b82990572411c99c88291106028c7e2826d0a520baa051d0470bce15f426681ad05724ce4413890d0b8614f442f945b20ca415c14c882310ea480c339848f14fe07dc051800b096a4dfca74907120f60104ab6805f2042004c021815d1faa032447986b28147415c3189071008210ec30590471efe3dec00582b9053207dc0518453235a148c28e8849211213342be85e7035a4ce48ea8823104e1a0c340886710be25149a1821d28b6221c13586fe81470ae445c88212672003642490888017003406584cf001612bc33a82c30146122a006c0bf095e002e006837f0916032c267800b094608eca6e929b105603d40a1400b801a0dfc2be80cb099e002c93a800d06fe122c0d6966f0195002e005848a817f044c0658675001a0dfc24581ad090a15f4267809d094602fc11d94dd03a2043406a88230286139444c8197130e285491189712a15044e065800d06fe122c0d6857d099e002c5b1882b24f5002e21d8143087a09742c28293001600341bf96551fb25b8c09f853d0a365a5c4a595bc81d319d42584007800e002c26780e9000f160c33a84cf0ef62d8c00388532bb104368618a5111f903d633f821e81e7172c50540a38146002c074c00f241d032e01884c0818711f422840a383464cf4275401fa5aa2aa2006c0cb001a4c1c12e805f0186050c245801f032200c426084cf247a12bc16280a3104629fc19540cb8186050c00680470a3600c426092c5095e27643058149104626d4b028482801b030c0a1848b003e064401884c1099e130c25f85b30946014c01b81472c621214086825d087a032c28d94cd255e12bc0dc80e901ea01ec133826f022606840d581a7001a227407988fb107620cc0a989df10422314401846d0146081c105927c8227133c98a878f1046166440340f5899e122c40b8815010620844af918f03420032074c43d006e014c07480f500f6205c40380130b3a1664107820d0c7d03d633a821504220824401880b125645bc5b140cb80621304251801f0916133c0a38191019600c426084a3003e122c086825d099e014cb188485028e00dc0c8800d01ea4bf4419400d8b220324006818306fa0b1433f914d1551043600f80310982133c24584a300a658c4242814703221d94065c1a10f1e17cc24140c3803e00c426084cf0916149406188171046032c2518053236211f4546918f021a0972065c0c310464c1c065825c8187044c0dc801f007e14942458191013a29fc041884d0ed2196c2278453090a182c0de84a3046204fc0619500846309fc02284e70186599a0dec1230a2a11f40a3825d01ee1d944a38305038606f429d41138226208c43a8031036305b42604113803e149401884c1099e122c065825d260e128c546918f021b12a424240cb80622aa4260401f852600c4260848b0226007c08680cb090a1aec352861c821b0a9c257929b028600c4260848b104610ec26780cb0ba21212065c5912a6204343ef81b906fa178a00fc293003e122c24185f3054e12bc94d8143087600c426084cf098602742728193084e1e7c0a488231052209c53f88a7127e217c4b785ad0a4614742bd8583090a0354061843301960b0c3788c11054617f20a4c03109824584554861c8227122c24180310982146c0a484e512de23f4410848309ca1e7c24584270326146c2f9809d018610ccacb916122f62ed409f84a300a2044c04741498a6e146c00f848b090617cc15384af105e00c42608149094606c424289cf0d7506c609185150b22589c08687df0e420df42f181b903fe392a0a4c0310982122c983825d058e026c02181230a2a164406a819702aa4e34975823f21aa09548dc401f89060a9c257929b028600c426084cf0916182c0a4825d260e128c01d801f0a36111422d88b909ca208435d918f090a16443ef401f8906052412e93070946154424585f3054e12bc41780310982133c0918515003e26e42c7962723d61f7c3db865f2b0e1e3a00fc2a7095e120c0a4825d260e027405f848b09ca064c3cf848309161394213855109b2))) (q (ReplayFast.packedGroup 6 0x27640ac8a230cca58b40ac85530ae901ee89a88a280eb10a4241402b800e00aa035c51d0a462512034c007012e14941604067993e1f5464e405f885217b437b8eae80a71d3c8c9844e80631bc42ab401f8876519a009c68f0f6610cc15e8b69039d00362c787870459002e3dd8dc6800f007c003800d0062014c005907120de41cc83684cf0be61eec2be81ad0b8a243c49f89f08017014c00f800b002601dc006964d29aa111c02f864520f2423c0a8901e80bf002c0098b790a364dfc3058031088e5934033805f20f623d48104067a11640748298191051d017e267800b00262de428d84b32c9a06b402f902311ea41f202fc0a311b6141a029c013260e002c00f8007001a00c4029908d20de41e484794d5058610a437884f080a7007c01880670016004c98385f709a6007c003809d0cea017c839965720d217cc37482c3110a10a45548a0b013e2d7c82d88270af640ac3dc805310be176c779897c80bf0b34005401f800e002c009800d00624114823903d26fe535430590390c564122003c01f000e410c0099307207e00340189047208a03cc0058013001a00c482382c3208a41243749307207e017c2fb84d30cea01a40d080a7104626d414e95aa80d316442ff4007800e0034018908d00cf281c8484007803e003403581d30016004c018809d09a617dc03a8053000e0d0419e871903921f3467840078026002c26985f702ba329c98380430062001c03483490aa6019c0698137226e26a44fc8033093217543e687150405001e005801302ba17dc03a8043001a00c404e800700f6020c16882c5017e516489a40bf99a6374c0f18c648107001c009815d00ea010c00694d1133a29ec08a407b8016004c0ae85f7013a134c03a8053260e003401191370105001e00580130bee0274269807500a6001c03d40838196017c15681f5001617dc0068031013a0b4416291351ba631940ee8240800f004c13f800b0bee0034018809d055a0b4416291351ba617cc8478007206d01ee00580130bee0274269807500a646e4011807b013a004c00584d30bee01d40299307019646e4028802302ba267402184cf001a00c416882c5227a208c3b48083055a0f7c77882750a36182c2298003241e239c8194083a8ae44d46e981e718c901ee0058013260e032c03d85f7001a00c404e82d1058a020c1f29457226a373a041c00d0062027416882c5227a38cc71688230be6166c2fa407b866a002c2fb840d148e33c2034c01300860574018902923724f54034807a80a70574653804301aa0554029815b032e031203ac00b0bee004c0ae800d00621ecc219807502aa020c17e82ff1f0a3d442f983a48107134c2fb805302ba329c983804320524f5419b807b8ede26da03ac433057a00c404e8b410336247416a82c319dd01ae00f806b001a074a035c4cf0876004c006930700d63dcc83c901f05862aa42928191104620a453f8769110624fc8d6908f0de210a42f993d705e216c42d582130f3215fc2fe406b914a004c983806b235a230445c89df10425814554907c80d71834309801f0dda004c98382c3032219d426781ed00be2aa45058b5f104620a42bf85810ea626d40418883127e53dc456829d156e25cc240405383865aca00fc01f001a00c405f88e52119007e2be84cd087600340189045208e19d444c8939058603a482440138016007c26880f5006202740098fc50cea0b0c37680531f8217dc4a38551017a01445a3960116bd014e0358fbb087603d40188fc50cea133c2be8493112e243449f81491f8d004e00f80f500d600c4009907101fa190c8f588fe802703d400980fd0016007c07a8031013a3df40298509208e40840c881470a4a107c848405780ea195c23a405380a600c48448e8701e9004e029801f01ea00c432191eb022619d4005864308ea01d400a84d127b647ac3aa803b0876014c877845f22c20b0c37684030b5e208c41488250af6160c2be857f0b0229fc4da8769110620647b790311eda2c04830823f203a14948d686130c1a2354456892712e6192ca24832d049a4cec178807b0f7e004c34e87e701c616c200fc0f50062054c086864300ae3f147de84cf0cea1bb4161801e80af054c086864301ea00c402b80fd20f5015e0a9803b021a190c264847d172a233440f882b27ba44f416182df00ad054e9f980f500d600c4838867522f6208c4da9073053a47da086d3f3021a00c47e280f50dda068a086d3f301ea00ec0d388151172054c305866b04ca043423e807e821b22e40a9803120f641f4374810c834f00c441081a70992258a0d3d16120f5043633a88b910fa0b0c08685af0fc20bc20d1cfc7034624ac28580f4834700c49288fc482a700c401d80c320f641f48b089c12c09015e9f980f50062002c04e8fc520f6424423e80570bee411c05e85f31839015e01890911efe3dec02b9088821b00ec8b0882912120434227847d20fa4e1481f410da2c220a44848823136a100c2be803b0016112c2ce859919ba1d3c1718801211641f426985f7073903d6035800d006242347e1906f099e00ec8b08823104a1da446480f520f211f40618b9519ba182c32182650cd503d60068fc300624234035906f22c220ac267810d01ea421a0a4c57d0016134426787bb063617943218d2d0b810436005800d1f8600c48469161104e) (q (ReplayFast.packedGroup 6 0x25a03dc4850946007426080450002146c29a811f031a0a4c2578583019a19d4964837f260e097421e84c72d0e124c41988fd109e2ba4a1c81dd01ee0c14233401d894600ac0328123013a0074b54838c803b005c251802b000204440308143095e027433c80830a6a021c091852d008e019400e813301be0eec0e085eb06fe055412e857d0bce5b9a00ec4a30056005c0308143008e0444000812300aa139404e801d0a6a0a4c299851b01320194019954103fa48b403d8485019a4b24065837e80f74924139401d8056000400b811100c2050c29a8047013201940cc83bb003a06ec0ba81290066288c0fe92ca803b00ac0008017022201840a18533008e28c403d801d01b207fcb0a922c813b128c015801700c2050c0008111024614d40238065014e02740cc81750776036451882c905f1027605384a30056005c03081430002044425781b9054a14d404381230a5a019404e8a312d520acc16482ad2596551c6528a2318a2462413281db01490276016802b002e01840a180470132215404e80de814f128c000802b002e01840a18535052606e404384af008e146c04c80650066029c2428199019a160c964837f260e097405f81a1064902fe21e81f5002e12bc0dc82a5005628c415982ad0c0e19e46718cdb08c24752053c4a30056005c0308143008e0264032803303ea000429a8111095e0a9404381230776027451882b305924b2c9868a232312099443e902905da04f42a989d6813b000428d802b034207041bf922b120e218c044848280ab01542514069a2ca07c202ac02b00aa06e404e8069072e14c204ec09d023e027e1cb82ae813b00ac034c14300c2005c04e4055894601a404f820500a9027e01580010a6a050c03080410326146c03291b904ca027c1bf85e7245624144808907110622f443185e908a6516c159860b0342547a04fc02b00ca018400b84c12372048c04c80430e22000410284e1260e253c13c842f257a529cb0c859108b901a62518397033e0a8c0c98001040a0a4c211830900aa33542538cd880ab0e5c15540118056050c0348293002229dc1bf401182860044034829300c21afc04d84e10b220704116868725e6015404f887d117246b491d825d0c1611f415d84a326c602fc88881b90532029c335409f8d7e4bcc0a180610d0e026c8c4825d02da4ba40dc84a30c660aa4022800100ca0c4c04bc5b704fe203c89b4055838213840cf8a4911ae0154063840f26c501a62608143002e00fe030802a8023050c008802b00c2005c2604011890a050c00885e7034a4df414940118526050c01f8011094600ac35f809f0a36019421d837f260e0974263845d0cfe44dc09f818e8023050c03b803b00d2025c0a3884b0282294c2f98fe700224bcc1b240978286068c21d81a7012d01a60a181a30876149403481a784f619fc97982bf2826179c265853d143d068e23e81410525063e2c1863b2505058644b829d08a9056e01985111c8505662f392ef034a27ea0aac68f13ad001e0038ff682a7001c7fd4151800e3fe20a4c0071ffd04de0039002825b001c8054115800e3eba089c007201904360038f2e81fb001c8004097800e025a07ac007201103ce003900680b7001c02d40e9800e3ff2071c0071e55004600380108197019454881c505f10006015809f002e01840008142818b3aec752844b1d5503062418031899600c204fc09f0532122c26082bb02da462443e807509d2120a053c26500ea0baa04fc001013a1394260809f000200ac28a81430916048c0dc80612a620aa41498a7706fe07042c88633014d02fe01580610552048c28a91ad0c16029e5be83130182279a04fc4c10cfe000404e84e50286122c0dc848508761edc2c1809f06fe4c1c12e84c70bb2225441e885311fa196c3a58292813f01142458001028619fc2658a77043e0a4c429831902ba4d84954409d8982027404f837f099605bc242409f85364c1c12e818f090902761cb802b00ca02741bf84e1038200d4524840f274a2ac402a8ae104b2029c301819f133a582a04ec48b0536050c265857d057619fc0158065087629dc8ea81f50c060a4a041c29d095d01ee79f806505960b2409483f280035a34023807b0002276422b92c5092a126c015860b010644d40dc84c1198e12ba043c1910525020e79f80470dc602b49ef812c800301ec20c875b010600ac79f9029005601ec3ad8f3f008e115c24a89bb015a4b14156849913b210640418065144646e49658161136200040e6809d0bf215bc20c87d10766021a04ed135055a106432f9375131a098c0bb802d09ca067c60589148003106401581c10b9e174c4c081990ade2634000407b8056011c032809d08ae4b1424a84990172027c03d825304be288c05f85d70aca19ba05fc02b013a011c22b809f00ca125405c92c500f6094c511825f0ada19ba053c499092a266cb82407b8056125403280b909323d4c16784172e0a177c2b0848314ce44d4156830700f5027e0158065008e027422b849501724b1489a82ad014e0d0c1da87d1013d029e0158065008e027422b849501724b1489a82ad1ea60b3c20b809f856e17e411c8e151bde1f94707409d80560194023809d222a0b24b5480831e7e572c17c409d8056019488a82c909c65aa40418f3f008e115c24d828127be0d3a041c02b00ca) (ReplayFast.packedGroup 6 0xf40894053804e00ac0298073a9aa03f2029c0530aa203cc29e80ca80a701cc01594e9022a134402080f502261e6c014812d0dd200ec23980270146113c02988c111860a5c4ef881f0d3e182caa940a3805613442388643014603cc071810d0a4a16a400340a3808203d40898029025a1ba421d86750afa132c3dd89c280e700ac26880a508e2190c02080f5005204b433a81130dd21e6c05184b301fa01cc07984cb0f761b34066893880e700ac05184b301fa126402080f502261e6c014812d0dd21344052847300e6008c00a80210cea009c071810d0bee161c52b85d5000e104c20c8a271b820914305956b033d028e089802b09a202942388643014627e407940a3808203d43cd8029025a1ba433a84cb0f761b3449c88eb14fe26d40518e130d3e112c07e40a5805602942a880f30a7a033c2f28112819f00a4096804101ea03f40798113099615f43cd87bb0b82242c066ca7f136a56ec70940cb82a6179c014812d099615f402080f502261e6c3dd86cf0b82236c4bc409b8afa1d1a014c02b013617dc079857d017e03f421d804101ea044c3cd80290ac247ec09b84c50a9100a6065802b013617dc079857d017e03f42f08153004e033400382010c1619c4333827f0ca600a2066c0cf019a010407a81130f36054c013820508521bdc75f8433072e0c64517402980520452067c0cd008203d4089879b0dee3c32066c0270056026c2fb80f30226054c26a804101ea1ecc06680cf020205440e581a50dee3602067c0410f6600ac04d85f701e615f405f80fd0bc2054c07a80071432149410081911dea34c434c83e51c0d033602087b3072e00ac04d85f701e615f405f80fd0bc2054c013820514660334003852504020644ab6860b120219c441b827f01ee051c08a40cd80821ecc015809b0bee03cc089815309aa009c080831902a2072c0c581a5195235b41ee87f71ad1032e015809b0bee03cc05f80fd008203d4089879b0bc2054c26a8027040a497400380cb019a1ecc1cb8101063205440e581a51af228cc6b540cd808203d4089879b019d032e04d85e1017e03f402080f502261e6c0a9925d000e00ac2fb80f308761354013856123f604dc26286792b2200f40a4810102a102fe01580a5a9aa009a04dc09b022a0294015941f0936009c13f815309aa010407a80e3021a044c2f986f712ca11e4780944707ae24444e994532595029602080f50f36044a04dc077005602f427f407b8e8619a2020c041025a1a1401584d5096a009c071810d0c661a2c359807b013608b4924873922ae08a405e407b804e0104096802b0cee052431984d502a218440a989ab084610cc4e840618d0a1d7c11786b280bb48244e386b280ab1c6ca144041805621240798027023e03f421d857d05f6044a014c47d026d009e0a980e9005204541368055026e0164015802701fa593400381472d86206c42f8041179a044a020c02b004e03f4b268191000d00a6015802701fa59340038153032212cc561860b16f2146c0748113051e18c407a402780aa04dc015807b096a009c0158115017a11f48ab8c21025a1bc4089402782a600ac03d884901e6179c25a80e90082038c08680270a36029426a86850df2159c089958d0ffe193c014852f0a6e1c8444f86b30c16114c22d88bf0292461cb138060805300ac25a81130d0a1354224800700ba182c359802903f2271a013c0a5005601ec42480f3096a054c02a80e3021a13543428113085202fc305805d000e010c0ae80c10ebe032c11682ab004e3bc2065c15d008612b425086610cbe46e42ba80230275030625a84d5109200a42f786ad13721284289963c817f044c0158849096a054c7ea86b31dda00a42f7822d014e001c021815d01ae3bc48f4811a814f03842928191090e3442052c02b00f62124079857d00aa04dc262843d01d24734096407b81d203d403d9525025901ee07480f5054a185c01584d500f603cc2c495c313f212641ab80a51182277c9028112814b00ac2fb80f5089203a4071810d262e53e428d800702ba0eb42b881390db501ee074861702a6010402a81370bce15f4100800717022304061811502ba045c089406195d2054202ac15300c203f402a811501d201ec07a8617022609b404ec2a52ae901ee282802a80c3015407480bd00565b1ca84812d01ea19d408982a50a1a47da02ac05501d101760a986f90bc20a1a02ac02b09a2286c329812d260e03cc01881128007062c9648003276500763cd85f30dee259469d83dd1e01004643088f70225003e62d8d2700f2332a000c01d094600ac0328001001e004427081c10b2200d402a805d15c258642c8899d149901762c881c109c20194a53961880ab15a42af933e80230dfc00e84c1002203040dc400f8022007425184c1001e0dfc983845c801f12143db801d0982128c000851b24564b2447e800f258d00462518061023e050c02a84e5055200ac03d801d0982011404c80650002575c0ad8293002200b40fe8a7709320dfc0e0805d00690186251802b003a1304000851b00c212bc04181430a6a021c2418097902656aa03dc485003a130425180010a3600ac3db858300f64c1ca09837f0a7a132c91581a50bce4bda03dc4a30e96007402a84e5094600ac03d814300c20aa4242804501320194000829302b6090c01681ff0c16))))) (q (q (q (ReplayFast.packedGroup 6 0x6f662a8079198106eea6a81bd19b206ec6818235038506f6a6a903d282218cc34a41bb800e0c140dd8d112b1653548088119037a070ea08903c837b001c39b8d0f003a0814319822f19820d541878887236629c44aa83631a3a197c2b28d1b1a3220c468984632a2e1bb40d641bba9aa40f42928d1080cf1f5c03341b3804a0a2a0d6d0e908fa43b20d5c24b1a920e146a141a987ea001a0d3ca13000d068e19c92aa831f59dc0034111800e16440e08413022244ba093c127031e3bac3ee8ee6831f1f5c3f48ee882eb553400341738bba1ef40b987f30fd63af20b9c7bd1d7e1fe4786416d84c224b20afc00709c60cc43bf868d0dc505560038339068a06ec9514135800e01b40dd80b281bf001c25a859501bd02c61e2887680ab001c35e81990bee02c405d805481632ef44e4966924122ee202ac04f0bee033435e8199016251d409a80550c9a055424b8d3918b226f468b815b83ce41220aac02b0ede1dac69588ba826b00ac2b88579026a1dbc45d40b1800e00742fb92f30d7a06640aa89c9241259a4058905882ab3324136910921c2440c97490bc82a75ae4b638ae082a311dc00341499aba37b40ed8c6c82834bcc003413d923a075c46881e303ca317209dc29510fd04e61698997080104de16e8db080b7178402d9372826710ec21185e709963fc442d886110b229fc426933d1106236ca6d817123560ea436486c105dd007600e8006822b0b8416e8d92803b3f1c08a8fb100be3f0c33c829d003a3f043cd91f71262461c54c81911f69045602f8fc30cf20a7400e8fc1022a01c40994115803a3f04251964d1f76045400e8fc100be3f0c33c829d116e04ce7de94d312560ad2096c4b30096115a094c4cb1062266432182b30ee9048ea46817a822b04547e3410186760d2c14195ca814f1bdcaad401d82463ed400085f7014e04047e385f30039048e08086f71f8d047e5dd8c0f07ba30ea00ec01d08f1045e0e286da8223060c01094a6821b0cdc1b789b68203017c7e140df8d12044a068c1c112522ac4524405f80be128a05ec43303363452053c0071f6a06440808fb081333af4a4a8d42811317bc43c405f80be4394a8484d108be12d442480bd0132504c4f685610ac6156c2108fc11f8e3f1437887bb1dca3c3c77b8ca1086e5964394405f821a212406684b50056001c7e08fc709ae3ed421480891f7618c414f805f0d661adc7e284211dda0322044c8491f82001c2be8fc7096a3ed421484d7287e5a842f0810d019a045c34286fb0942193c0688fb90866064c3cf95e11712241c43180891fe206a47d992490b2a1c8c31784910d660a5c3a1893d014e472c10282aa81a3045c00386fb094219543278fb51f7a3f04262843d0056043408880d113ba12ec5a68cb3017e5ae41fd849f004206947d9924902f618bc4d140d19f6e001c37d82990942193c3428fc71f6a10a47e0810d0e5602b408f80df0142048c0688fb28247001c37d889f01421abc1f290ad1f66062ca08411f800e02b42be8fb51f8e04344de97130ede19c431792491f66062c0d2959510b636dc35794951305045e7e38fc1022b21c47e241138132135c11641118c66052c33b82a90f56197438d9264821b0d3419d834706961c4c3ac95cb228a18cc1414101830a062c51f8fb281fb1bd4a4540e78f36039a029c053059d03de066851481eb135c04c84b70a4e18c4299875708d5017e02f80f38d0a135c04c84b70c621acc6f5852d122d017eb3f915909ae03a402f817281d312dc22c84b70d0a1acc39283bb00320134155872513460f3c9ba817b015a1caa071c4b511ba52ca050c6f50f56028439f40a38f9a071c05140d989ae0264b4984f50841035e6a28ebf292a386a067c15f10dd033602f89f9096a1c3438c80d680bf001c06c80bb0e3e0d0406689ed0ab2026426a871d0e321c3419e83330e260c0c3e7843500be033c7a18f6f1eea3e147af8f190e561bec21480ad0b2e27840718f5708fa3a5c6b785bf1d49038e342964d10e6121c98440df8d66197c16940cf8e1a1a3c33480ce80bf0ccc19e84350be213d47ba8f431ede017c7c240d9819a1c6438686ef01af1eb47ba80cf86660cf421a8f4316ce3e12066c33d0e321f4c19984351ede3e147a1842901923df202dc0cb0906016c065c4d7000d016e2f2837f0be61384269805a817f105c20040a5a9320e5420880b88147105c05b409780ce3282039cdc71b861f546e2405395c2576a020c265233d00f66408e9903ba35ba015c099000d004623e8010805310a45c44027ad3a022a008c0590dd5001e089804101ea00a409681530022001c0c880270056535407e8525053a025a008c04101ea00a4096867500a604dc21e8153098e004401e8150802301cc08a802b004e05740a98053026e010407a8029025a19d4ab781492b2251ec07989df0a560684008407382a6014c09b843d005204b402080f5004e01cc07980bf01fa11f401d93030146001c0a888ab2b1e22e4470814880e7009c015807300a604dc014812d008203d423e803b0146054406588c70ed2029440340cb814605442c8802b09a617dc0298137005204b402080f508fa054caa1853d02260014b6f40a5805617dc02080272476113c003851b0b3a1664a9887b31da5028e0298137005204b402080f502a6131c21e8675007b) (ReplayFast.packedGroup 6 0x122c000867f098e11f401d8059087a12140cd933d036e205c92a4047807e005c260848b000201dc33f84c7018e11f401d843d008e0724242858302de226c27288bd055207a204ec12501f9011e21e803f002e0dfc26085c7090500e60cf819b00920c8201bc0a902c5009e08280328013011c00e80d904da59340138631006e182c004803901ba027480f8159206503768118159206d00e62598aed006e011c00e80d904da009c318860b096602744fc9086801300dc01c80dd0be6002206ec4b301960334013908b1f1217dc06e8241001a18d201cc047003a036413680390966032cb2680cd004e18c401b860b0bce00247c49023211e5a9c0a38191054a070443586730a36115c00a810103d6068405c82b31089040601c885b02022172004c047003a036413680392c9a009c31894d5006e182c214809d203e051c0c881f310b6217443388192d86002489a821a81b35934a6a8037008e007406c827b050e10a42f69013028e15f43cd819117110a1ea6a905884f7535425989f920a50366013863129aa4152015c02b0975001e06c800684eb00ac1c740a38146001a034c069000d04a60948006817f00ac05f41138226001a08bc117000d0296052800681a3034400340e38056038a044c02b011103f607e8006801b00ac0064273ac16001a137c3fd000d09ae23d800684cf00ac1c942638056245a01ac035000d0986015842084b71dc400342599e4e001a12ac3fb000d040e081800680c700ac031424d80561002125c02b04b5090e3508006848324a4003423fa546001a11dc923000d08c60158850845b00ac12a412b805604aa114c02b1081087e37d8006843b5a940034217ad42001a10ad6a9000d084e99f8006842300ac2e6420f8602001a106d2e3000d082e98e8006841351540034207ab8e001a100c9cb000d07fea09800683f34afc00341f58b3e001a0f8d165000d07be418800683db425400341e1aa9e001a0abc157000d07768ae800683af529c00341d380561b5a0e8d51b000d073e4f68006839700ac2f740b5816a001a0e4c8d7000d071e8c58006837f06fc00341c5a22a001a05cc0b9000d02ae055800680df01bc003406d80da001a0e1c4e3000d0706015822c82c700ac0b141bd8596001a0d1c2c9000d0536015814c817702ec003406580ca001a019c02b006502de05b8006816702cc00341898a02001a0a9c1c1000d04b60e38006815302a400340ad815a001a057c0af000d0496270800682471374003407180e2001a080c867234103ee5d08c0d00f22f3a01bc047003a593480880372092009c30594d50c6240e4822826d10d903d6015866881e710cc15e891281d3001c03782530a0101ee0158007097602fc05b4053805601ea013c4b31bd614cc01380530a5a2d6cb26937f226a0ab4003802b09ae19a406684f70ace03a400381010cce193c5679249022503a60cc86bd19c233946738ce90fd2423a029c007004e12cc22c80150dde27e407480f2804f001c01584d700a604b46f5852d0a6612cc22c801916b65934066937f003a13dc4fc85670ad2036407d8327137a040433380f5245e499412b83972612245c1f283cf050605940bd812306a2009c8249023028e06444994027800e37ac26b84b309ee156c2b48567004e054c0c481a31df632847878e75024a078451d41a38fc239c464e8f0b02ee3a3a0c4cc871d6e398475e8e7b223247c41d1415382a61f743f28eb91912398c73e8177874652b49c7415382a63a047628ebb191a399c1d187271121054e3fb82e11ca5009e0038deb09ae12cc27b8567004e06243f287f71a9503ee00384d7096603ec27b4053800e37ac25984d709ee159c338802b000e12cc22c801509ae06f405c8deb0a6613dc33489f901b2159c096852d00322d6cb2680cd26fe0c9c4de81010cce014c12b8283034605dc0a982b10ab906f600384b31bd6135c27b856716b64dfc33896b915c106ee97c815482f332ec66d807918a105de0038123017206fc0a982ad07da54141f7415380560e3c0bc86050e41048e00380ad04be048a096c0071bd612cc22c801509ae140437e856702a604b43364153800e12cc22c80150a022d6c9bf815280a737ac2b380530ce104b69718a1680a700ac00384b31bd659340cc819f09ae14cc33485670a5a116400a8b5b019a4dfc4de96b9064e0ab401580070eba0fa40bb838f017223c40294027800e37ac25980271a3a159cb5040279a2e37ac5ad937f0376001c3938d0f2c9a12cc00e8449025a340c9c8895b1236233c1e4845f037a3154b4e855f0ad2344c37e941f08c6009c68c8cc10cba08542fd8620837b001c9c8895523660d64393814707421bfc10b839719b203d4158412d825a343a0ddcd0f1bd62d6cb26937f003a06ec681812d825a0c9c0de41bba6fe345c6f58b5b038606ec62a41c3800e00ac25984d70a6615a437e93731a2a009c3348cc11a3e08543f590e08377001c0158d0f096606ec00e84d700f23304b5c8d1b13f2100469087dd209104b68b4836b025a26c46f54047800e011c03284b301762de49de8569011d06ee0dd81c5031e070a0e2c00729aa562c00e903d1a1e11f481f41c3800e562c0dd84d726e6343c00e807108ea504c9e3855f18aa01e466086611a2e346c0e18cd90d3241120e1cd1d040a08ac681809f1465)) (q (ReplayFast.packedGroup 6 0x2405d84b509ea00dc05681090102034c847818113de3a62069c081096a034c00480bb093613d401b80ad0212198c4df81a12cd61bc487b8429036a1f8c752408181a6002405d849b096a13d401b80ad0212020433189bf03421bdc110408184ca002405d84b509ea00dc05681090292034c3d9812306ea02ec09f8081102e1da427a80090dee08848398f891f0a07e401d844f02620e6a0a4c6f72091048e09e803d07ca0b9c0a440d3801202ec25a84f5006e02b4084815b01a60dd401e82e7029209f415640d3817600dc27a80f902b6002425a80ad0212034c84740f981f2577a069c0bb04a6024c0558265093600241108123039e41cc7c2907d02d607e4008829d20461a5c069814d1bf9088625a966a82b7002405d84b509ea00dc0568109056609940ad82211da61fec824422f86d208ac0494221801202ec25a8265006e0acc27a80ad0212056c3f890f903cb1a5c37680bb001240f48238011039e40fa0adc12106c20bac751887f0ed2411481e869708a1048617390450d363a8a084c2b304ca3b3c74f8d7707f2077c0848ee30d2a0d84176887f0ed2490481e410986c20acc13281090d2a37ec17686e528c222047428e6b10320bdc1cc835300fe10ac7a288ae806f13d425a80bb02b63b3c74f8e3b006e0b646fd812103ca50d46934121a09204263fc87e71dc226fc77240379d3e38ec1fb8ecf045e3b843318edd0eaa093c16c8dfb055a3b8c07c8e9f040a08ac1108e6b02120bd41a98c3f110e46cc85988b102420cbc0a2899503ca32446bb8d27006e508a117cecf1c763a7c16c8dfb045e38ec16c8dfb04ee0ab2117c7611dc63a7c117809301160da4149422f840a08ac9238e6a82b713d425a815b1d3238a41248ea10fea0a6c75182db1bda423c34b8e9b045e0ab214dc15b1c520a6c16d8dec8537056c00484b509ea3a641248ea11c521fd414d8e9d04ae518472d82af072e0f94a548e451a1e0814075808b19010a6e362824f05b637b4a308e5b25f6254c53894b70c923a6c2fd822f2921092671486631d3a1b1416d8ded04923a8c4df8ea50fc60a6ca5b86651d350a6e493897527321df415783cf1ced092633182db1bda3a741568205045608bc72d8e9b0e6a1a5c124415b89ea12d41708e3502b638e41738dd105360ab41738dd10ff60814115822f1c4a38dc1a98735053e0ec418586970dda221c8d98e3f14e2224c45889bf1286390419693830bce1f0214fc39707320ebc7138e3f0e7235ea14dc2e71ba233b41568dd082b713d41708e350ff612d412b86631c7a0a6c045815b18e90a6e1738dd1040a08ac71292472952110471f41818ff60602149c1091d3e38ec6488ee31dc2079c1af41378a720a4c09b8e9e85270b7c1708d9e81f303e43fd87ef1d450a3e64580791b5509be6d387f31b89092e5318c96843b04d405a834e83fb048c9d4821d03da092c0d840d5832e53041c391970956007c06680d50346068494a864f082a05f20aad627032e10ec05d80cd1f1241f484584c50afa055405580ad232e530424c8593070e07f482c91cd0b76424484780a1135a4d9a0aacf89032e035406680cb02aa0a3c05c94c1002a0e1c18a826e851f422c7c49627019a02ec0df80a90f9e07f482c85bb22ea423c40a872b2d9642420fec8572ade07f494a428b98e231ac1748c62850f000424541618cf2131c0b0428390ea1da45a14091808a02ec13d8090838f032c03280bb038d0a063788d1a80ef0244492808e809f01dc02740c780ee031a049c07705050076049801c811f023c00e40918122007204ac095003909fe140801c84f309e400e427b84fe00720aec15d0039010e021801c817702ec00e4045808a0072032c065003909aeacf843884bb0e7c1c84143899629ca05ecb41017900fe01f814284b753bc4db411585b20452001c5e700050286050821e843709ac0cf40678f26019a086c373021905f64f0817c800b0494002420f8936096a0fdc1bd0c5903f606a80fc81bb037413040d9824a03620ddc3410375028e09280a283eb0494a9a415586820552088c111133d045e092811683d7070c4884195803e06520c6c01f031907460e193588367032c9b941b183861b820d0c1c30db905be09285da82c7032c27e4159819613ea047c065011d0246032809080bf074402f400d824a0032091c1c327bd043e0a9939e820b007c149409380ca024a081d02b031640f200dc01b06290406a98855f2add03f601080d30205037600680a281b317242e781d3016d01d633886b30ed61584034c4ab249a499a025d2490351011e087949d016d0096065943e803f007c12e8047028200940a1803f000206ca023c025028600fc00b8046804b00940388123003e01a402581ef041e195c2c2961b003a031c330820d17aa308494a80791749011e03b80c703e90096023929b028200942414047839e07fc2a88776803f007cb0e848b000206e400f929b095e011c21684c0808f122c0008077018e02d40dc801f253612bc152826d055a2f2c141836f00ea2f7a00fc143007e122c00f800122ea205c43a80170361007e0a1803f0372005c347848b000211f401d8077087a031c25f84c30982131c319867f0576011c0c280d9032e139414d809d06fe15f4a69801f2602475445c87970f4607ec061806b108d036601f80170982) (q (ReplayFast.packedGroup 6 0x1ec02384b5016a0544156821d069e066403681c9031202cc1198225046102de3b787590032000406680cb0d7a02dc0238151043902de00080cb0d7a04d40478759002e0334082856d016e019404a820d029d02de00080cb010e082435e8135030a1dbc0478759002e03340f380e9045e07b41a783eb081e02da0f3c0010196023c00b81050ada03ee07d8429024507960f281e683930fac4ee80f2811f0dcc08b4019802e021c00080cb0bee086c0e486bd04262eec08b83731299005e043820900020f6c1f280190bee072435e8bb517761f9c3fc8bc51782005c4df40198412021c1e783e507b60004065811f0416126425a815d003257d41d586bd066204d40bf81bf011e03a41bb8984811f000427f856d00123bcc07d842901cd006600080cd019601940e380b300ee006404795f48417056400042098002082401287b28413082c21980870002032c605819f0412084e00085f712ad082e2198c0b033e03ca104c07b096a0aba0f3c61517b20ba460b41e58c2a1fc43eb8c18831b36a41c587dd1b59058e3d984b502c505a601080151d95028e1f083e5041603343ad80170efe028c3d680b50f921d0c3a0834f055a04641ba840482bb1c1438787ac82a310640de80b6823f2ce40b480b6820b041460c8c170fb2303a082c10518961fcc61e41058fb61f9c61d40f3978a2ed43ed8bc2811f06142a3404382ba010c04740dd8f7641c206cc7b92cb61f5c3f28df4813b597418b4087810e2fb404e8bdf0fca2f9a04ec0010196045c085809c810f000406580d9010e01ea06ccbe7000212d406c8bdf0fee1fc45f489bf17d5036600080cb2962045c04ec371173a2f2c5f080790129021e06580dd01b2058a00bc0cb096a037406c86f28003000400b801f013a122c2f98429010e03cc2fc8bbb181e067c2c5811f187a1f5c61b40f3824a05440cc80f3176a0e5c08b810b06ce0dcc5d68bb323ea2f0204ec001002e027400f810502a20634afc41058bf208e45f24001895e0414245879b0dee06442f980010852051c0f9829510b5027604e84af0dee0794109820903ce2adc0e4893109161ff42424213820a0644245409d802e084c0ca818d05520274018421384120a1c0828213024a122c2148147176a2e6411d916c8413007c10d82090427005c1bf84c10062179437884cb0f760aa423f84e5127623b4a49420983ca007c10d818503cf12bc1bf86f7093a2a620f2c79b095d077e19d8246837306e40b687f30fce3c420ecc47d20ed061e8388187282106e60b68ec10fb23afa0dac7e71be10606004906e82df19440f7416b8cba096c320866a82b70e5c085811706e60f4c1ed8b9b174e2e7c5d4826d2245053e13c827f069d05363f48c98826322241da9701017100c6241837f098200c40dc41238012039c81e4121819231fc8624117847610d2085c23b28f104263cd85e50afa10ec26596dd0cea4d6a073c10b024241140849043022e40fc262843b0d2a15f482486f701cd048610f857b0212410c08b903f098a11f47a08f45007610ec2508643285e231c46687691132207c061844f22ea1ccc28e86e6822f073c085d0470212410c43890488213570c2fb8109028240fa084c84908fa042401d9045010619e4090810b1682066c1578cda821711f42dd903900b200ec08b881700fe27f4132810a822f26d408b41218c160524864410b827e00ec08588c113be045e8fb90488217113c91d851b13d24042084cf47019a032c109824102a616440a081170a9640fc23e884913f2411401385bb081a263481c82450ce219bc314959f227e1f0c086823e81df072c19840d3a1b2437c43890dc8107020c0048431053a034c83c8141039e421c8468871211d034e0419135053a3dd47bc809f001210c44b68397040a11f434a816b029e0c6400190870bee0824819818b211e17cc2148e691a463a6451983c31da23a0c1b982852e2638d2001cf79013e3ddc7b98f79040a423c438908d0d16000c81995312c4e03bc9964003898a15f423e803b0876000c0d2818b0a3a148caca885b0ed24cf437380c2813f032c03280bb038e011403b80b28103073c846403d84ea029201bce6114663af2013c4f5093200dc09b80ad013e00f401380d31b3e35bc1728ded01021b946878e7702fe059a069c2e905ce36346a980810dca330c0bf81671b3900f66d782e91d31009e25a809f017600f409084f501f200dc09b80ab015a1264084827105d209b46f68ea301a6009c2d28d0e804f35bc3d78e772aa20ffc1cb83df1cb61cc4185888710220c344b5949f297e16840b28e9b1d2a0ab40cc8227046e009a084c4b51b660794822409f806e02ec09b80ad09ea12d424c8ecf1d3e36c46bb835b05c609b46fd81091dc603e42d28d27013e265445983b9187e263c73541099bf635dc04086e51a4e05fc0b38e84807b00dc27a803d1d9e3a7c0ef8d77015a04da01ec03709ea12d424c803d021203e48474109826e02b426f82e905ca3a646b78ded03b20204687403d8176126427a80370dee04dc05684df007a09c4174826d05ca3a646b78ded03b2343c0408ea301a61ebcaa88e77072e0f7c1ff8e5b0e620c2c443830d293e16840b2810b1d29034e6b78e9902de3a942dc908a81031b941f29550807b020401e8c5f03be323a040c13f007a079c0ed8d74806f) (ReplayFast.packedGroup 6 0x21fc4bd80a7270a09b451741178f361bdc14a40e580ce02bc07d81230106032c05c82b301ca1bdc3cd813b2a0d0396041800d01ca0ab482a826d1b2a365c3f48d9281cb002400681cf0d16035c337913f024d025e0438067015e00342c5807311f2049c03c809706e25c4c06fc1dd136d02be000809981760a1a033c001015a019c0e380fa80cf0034033802b013201cc523840b000202b4444894903be03e409380af039a039439580df0ce204344dc854d03fd039600480818dee1bc404080d781ca41ba057c00109ea27e204cc0670056003404c8079024d02660158a4706e20004056809705be31e463d87d518f900ae00080af0b9e17e427a802a80cf291c1b8800d0002019c08b811f018e0004056841b01ae1fbc3f58e4d05ae386408581e30131035e5238367000202b406b8e5105be3c3206bc433072e106c3fa8e7306da47d406b412b8e061fbc3f58ee0823f291c1b8811700f23b4c5238371022e01e400080ad023e392416f8ee0823f1fa45238371022e01e47674117822e326c64c87e9192d045e08b8ca30fea327a08bc7ef0fd63272033c00d00ce102c1e38a4706e200044448433018e002408b815313ba1f3cb04864d0af1045e0e685d30aed003600680fb850e03e6063800081b30dcc523400f823e06e2006c001001e036407d800d09ea197c071c0cd019617dc2b384a1049a070412a802101c5003607d800f026a00340a88117000202ec06687590cbe06cc07c8217010601e424d8df1190e06c41568237044e0de409581f881f7003c09a80d9001a056410f815b02c63afc0e7816700124e2407c879b01f5059e0068135001e03640ac815b12c9058e0a882dd02c61b6433541639c8e1fcc727415b800213d408986d50cd50566007813501b2003400080bb0012032c24c84ab0f124d9c0ac82110e7a093405f82590ada03cc05a813708521e6c0d64159801e1264a0f415184de36ea0a7c255078e02e206cc135001a06e42b680010176036407987db1dca12e46504135801e24840f58921001e0dcc52382150042033424d8134801b003c066800d06e6248452381eb042a126c0108135842e159c071c4ab0eb21dac2b09582801b003c07e80cd0eb204d49b3821f0d0a197c0d084a1001a038a09ac00f039e003c07e8135000202ec0918429019627e409b80bf016d04d600080bb0dee039400486f720dd03f600084b5004e1bdc0e7818101f7000405d80e588fa41e2007c00f096a021c000800f09ea03ec6dd80fd1b8a263407240fb8002003c25a84f5010603ec05d81351e023b3c03c8c970ad63bbc0a794950b4e34ea0a7c1171d5d04d600784b5000213d404180fb022e12d41578083093204d406b8ebf030a0dcc52383c102fe360c0b38e90826b000425a82af093202ec3ec8135004e01e4643856b0b423a9a09ac373131a291ca4a83c11b0a05fc6a381671d2503ee0438e1b1c1e1fcc3ec8df1131a3872074c0010176002437b86f121ee446c892847d1bf1021e37b86f12119003e00080bb01961d6407d8343042e021c2b381350bee15b42b080e90b1607fc1da840b080e02e4010814f04b60544a4a816902f61af4007969f05be1f5c67e4151800202ec13680cd26d60e9c37b86f12219053e0a78d991b261f5c6cb414f8042000405d949502d205ec35e800f19a21f5c667413581f6085c043813501d3000405d80cb0bee15b413080e8826b000405d80cb076a102c20384330172008400a856d026a2c64023949502f61af400786f70de20aa484641358866558418c83d502f61af40bc40fd9b8e37143ec8dba81f7032c49080a301f603f408fc54502d9045e214810b8002041609180ba81fb248407d80cb014606e206ec00901ba41b207dc0cb0146000449080bb0bee15b4074c0d901d203cc3ed84db1dc903ce64f8ee300f23712074c7f105d21f946e640d9800202ec05a80b70a9e1f5c14740b79d461f5c75240b59d3e321c03c8da68147093400687cc812b0364b2d8df70fe2388a043c29701061ad435c95490e7615b404180cd0eb2499c00080bb019617dc2b085670e5a01a428c81990d7a0084007813105ca0b9c660407bab6e08f2031c2992071005e34280630342180439240018002005c012808280cf262c27640478ada159c08d40178002019c00b856d09fd005e00b80010196019c0478047016e03f4043815909fe12d42b3807b012a046a03dc001002e010c04391bd03ca03a411740478002019c00b80872b861d6406680cb01fa01ec02384b5016a054494a87cf055e0ab4b13843f0ace13fa033c001002e021c06680cb00ce1d6c05180b701fa01ec02384b5016a054494a82af055a0c649ec9495100902deae180008147032c08f85f70146058a033c08700ce3bb41d5409580920ab2033c001002e010c04380cd01961074221823b086623e40ef810b252a03cc2794019822e042c1b88094802f006400b80010012032c05b8067008e05443e787170c9a20140658889022e0dc42ba81cf0ab1019e05b80170002032c221811702160dc42798095083a01e45d48067175503ce03c815b175502de00b8087041200040658759011e1dbc05b814f020a03cc2b683cd033203ec0df820d004256b40c140fb8002032c0cc8135019a0d3c07480fb0129053e05b876f0002032c04787590032005c0438209019a)))) (q (q (ReplayFast.packedGroup 6 0x240019669019603d439c8053014e15e41b881230006032c07a873912a209b405bc009209a4154829810920ad029e0658003000213d40778670812b03e40048003014e001c04a96690282028c19b865d0ede19b2053c84901f1007e066801e812b025442482ac814729740014095824a003c0018849012a0f741eb83c5148e5c4c08780b90106008400a80a3024a000c0fa85f7093220fc0298a548147000c198858f03e9025642481410bee042c0418087885203a46f84067946637ca028ca4700975c4c05c400f800600044cf877f018e003c38487ad096a1a1c10881b2801f000c8978343133e075c038865d0002031c0038849001b00240019669137e19b2003c003000e267c89781d706860cd40498064800f000405780c7001a0ddc003800f06760ccc00187a90f56007c057804b0de206bc028847d00c300240918429109203248364051824610a442480c920ed012e83d8009015e048c838842908fa3a7c5008ea4803f05bca9681fe801f001c006837706ea0da4057800300020a4427a80cb00a60e5c0918429010e39847538ebd190e4f2c191400d815e001c001800101260d241a5833f0686094412b825301f2032c006800f0106007c27a802b83de03a47078df10fce387200fc009000659a4057809306860cfc065834903960cc48a2400f8196000c3d5800f0d52499c8a281b31092159c2b0872d0351003e25a80cb0c4a070438d858d0095003615686b10d561abc3d487ab0382182492487210b1a06a2003c36f11f2024c05740038006001c1b788f9086602bc049814b001a001c001836f0836291c05785b503ba09940008083018e0bcc065800910fe220405c89b510320144abc80d700fe00ec837400d800e23e4219800306de291c05780930b6a0774a5880010dee1bc40a580c70012423436f866301ae049a003c0fb000e000405d8009012a007c001802b01ae042c214800f0cc617cc00695df1d3e038c05b401f800e00340308002800f025400080bb0056042c214800d0012001c033801f014641c40a586f109124132051c001017611f483d89f910e241da04acb670215019e00080bb0056042c214800901ae42343788e9e80c34d9c34281b30cc2068410f93670b921984250402b801a032c001807100460b4c0e7826103ae028a011c66303dd007e00680010176032c0038003001e0ddc33286b526ce0aa40498343014602dc74f400f9d3e3a8c3f48ea0801b000405d800309ea05cc33181ef0012009c25a80d70dee259409140078002003400f800703362d0427a84b5001e397415e814911a6351200fc00d003e13942128195033a00aa003c00d000202ec0cd8b41000e003c15e8122801f345468f87ef1a35001e2fb80070106001c033800d1682066c065800f017e0abc4778cd305c23392007c001001a066c05d800900060b4c04a85670ada08ac08c800f001a2d040cd8a111a3e1f5c69040078002019c0068b41033602ec00480cb00060184003826705a619942b3856d0d6a08ac28f811920c20484007d0e3057a039a006c001001e008c27a800c8047008c2fc800e80571e7c68f400d801e003401580a6801b008c0078067001a029e169876b001e008c16985670ac21cb400186630cca1d6403380cd0196029c0e09267055e020c04a40a78956320c9244097833e00e41118856801b033406589dd000e093405f817504aa1f1419a84ab0942008400a800d0c9e07f418f819e80cf000405d80cb0006019c126807386860cd4049406780060b4c33282ab08d64fa404a4023801e17dc07d400f81a203ec007800302e603344ee875b06ee198c10b84990936008c0f694c280470d0c12981b10fa100364ee87cb0f9e05ec01082548007000404c8003001a008c03380731b921fdc6e240738fda1fc46e14067801a36a46d587e91b4d008e001800d02e6003400182d30eb6000401580f90196002406684f50bee04e400380bf13ba1f1412c827104d209b424f81370ce219bc36a81c100e6008cb7b89b90a26143c033842921b611f486c40679d7a3ab473d89350ea20efc1b140238002003400182d301f213d406585f7000e19bc36a81c10c9e19c405f81390056096409b8255066a0d1406680090eb6019c3a489cd2b4249242a182350045019e03982d313ba019c1cb82af051901ce16f82e91c621fa4719406784da002401b842905ba06b43cd8e4e8047008c58c94571a6e2d04351400380e6000c07d80670bee33c2039c00301f602bc0068001081a45b44fc84f5012e01cc05380d500f20a8206ac00d1b7e1fa46de40a7829a326a04bc00d0256025c3fa87ef1b9201e46514097801a04ac07987eb1b8601e464e407384963b3a001c067000623e400683b501bd000e001868503d645b407d821f196600343af949503560dec15984b526ce182c21982a907a60a5c0338009083602bc0ef81230316064404b82eb10fe1da4039810301aa405a04bc26d2026035481340738076048c0c884450186146c08c81cf2031000e04b80af01f6000c004906d210e1bdc3cd81cf03b23b8a001c433012e020c05780fb00122524006812301ca01c4039906f01ae41e4981901f0006049c338840d185d01ce07d800d0dee1e6c053840d00e602bc219839704da386c78683d3145d029e3cd86f7015e048c2198397111223e40ef93f9022e) (q (ReplayFast.packedGroup 6 0x2ec004812308520a040c3400b83e2007a003c0030002001c07d8009019a0034016821f0d0a1ea43d5872b034202ac0de800b07c20f9432781a10c0e07449f080af0e42143c28b8033012a013a005c04b001a001c01686850342087c9f0857b01f612d400187ab0f52002c0668725002e197c050862500a60a4485685130bc2561c014404b800e0034016872b037a1a1410f93e101f612d400187ab0f5203341ed892122da005c0508625215a144c2ba402d801a001c07d800b00060ab4041801507ba00c46728ceb0e721f7467340158106000c0ae870b019a070c00080530e7203d456784f50342198c07e8e1d036a2692006c00701f60024001800d002a59a44df801b8db2199a00ac0fb0096003600a875b001603ec0668007015e070c001801b043e053c036806f005a4dd419a800d01420662016c68503621eac10f80cd0c9e0eda00dc0150016000407d8009000e02bc0019669137e006ca58807326ea008423284f504221b54333402187a207840cc401b81f6000c4df80092b49005600180150e1603ec06680a306521dfc3d6874500421c8c4df80e10016001c05781c3072e000400d802d07ca065c041805700ba024c1a8810b085237644f28df280bb000c38580cd01460ca44df806f06920d0c0e285730399015e083808b01fe08b2016c0030002119408c9155011601bc05c402180060f74206916d0231006e35183e5010601e200ac75b001603ec0668007015e070c001821f0d0a06c42bd814f00420054036806f003627141f283e31346198431286f90a1e178408d813f00f200a600187930052018a00dc315001b1d6c1a78093081a1a8a005c0fb019a001c001800d043e1a143d487ab27c2015c28787210016193c0d8400b800e03ec001800b001a002410f80570a1e12d4342805d0f564f8406687a90e420214357818516721b640ab860903f200b400d40858d0a193c0d04057800e003410f93e10016000c35787ab0d0a0f3c1f0800101f6033402b80850e5607440de809d01421af204ec185019a025694a8118810b087c0c281c30006053c59c86d90dea0edc35e95b10c11015e0c28021002a02a40bd8a54801b0ab4005c00b0106002c0c2800101f6001c0e18003043e1c9434287ab27c2018c0c5800d0096053c0d88021015218040be8299204d012e00184b513f22ce2006c00701f612d4001821f27c21eac3d486850e4a033400b872b03a2028485681bd0d7a4a54060400b830a001c005800d0096014c02b87250d0a197c0d04057800e03ec02987590002033405781c300061c2c05187ad01ea057c5678785004e02ac0d181a107ce080c3318c290452015a025c00d001603ec066800700061dfc3d6872500961cfc59c866100f301e40428df1022a3752042c2e9131101e66c98d8705c2362a025c725043e000c3bf875b0b1a26e2006c00b030a000407d800700061c1c3a187450e721eac1f3804b00a62774139810b02a600840e285f703461b6409e808b0019014e04e8df71c421fdc70e404b830a070c35e80530149002e0c280fb000e000c1eb800b0d7a012c018874302320dc402880538042005408e404b81f6002c35e81df00060f5c0c280cd000e087c39286850f5207ac8b681190a1e26e2018c1df019a070c001870b0f5a03d4567877f001e07ac490400b81f6077c00183c5030a033400380a10146002c39c80d901b5002e001800701f603340ef83c5030a043c05086c30386003c00580f4801f000427a8e10801703ec00480032cd20f140c2810f0d86059447c81df07ae03341cb87230e86002c0f6835106de0dc40078e211c2e378cafb8d98801f003c0188c6f1bce05dc702403193b6221c8d9830d12aa4e3c63487291bd1003e6eb8ddf010a4e3a005c003078a061408786c302ca0f5c07d8007015e0e5ca6080b10042071410a80510b6a45b41a8800f0062319c6c48d571bb60754076800a806300c46378d8f1abe0754075800a8063276c443888f061a47149c78d591b6a31a2007cd631c16378c6398d9901e20754005c26d2169001e0008099000e02540184007800e003c02980a7012a572c02580030f521eac05a8123085201e4179887f016e002c43a8a40816f0024838847d003e41ea05ac0a700a6001c007809505120a640059052814f014c0258007001e572c3788123051206cc3788009000610a403c907100061eac3d4847d014e362c6cc83dd0fba32ec6ca8191126e03640b280b1003e278a053c0031dda1abc0c68da50ace112c6d040799b3e0f6c6c6405384da01e402986f120ad01e61368009012a034a029c007001e572c02580030f521eac00f826d012a06cc214805300f2029c16b80b507b623e427783a6816b0e5c0018df1016a0f842b68036814f10a400080a71c5e3b0405a80ad01ba158c6b9847d220a3ab2053c8f9021a26dcb89856d18ed014e0018e9f07b604346fd971305ae38ea025c0a30012000cb348007001e0004ae580cd01960254025866b2b4a1ce40298027014e19748888349066e0d0c0d48057143a150a053c0032b4a07fc2b28057855a020c14580791b1636643f28d9280a723e406c892102d610240ee404b800e003c04a804a80a3032c028404b8012000cb3480a7017e032c07a873900a61c2cae580cd024602dca0d856f0aaa015c1368071069e2544205804a817f) (ReplayFast.packedGroup 6 0x11f41548021102e207c3b480c303d2182c0cb89ab206e0e24848402180b2010403f401d80020054006800f000a0af4004801b211e12d4070907320b241f421d803b04da45d423e8011102e182c30c8a7f109a219c02d80251092422c0aa84c50afa40dc14c81f70316069453491b7043209742d6401b800200240a0908b20e6416421d857d039e0d748484015800200240068005057a1a3c00780cd20e63e2401d801720fa016423e90fd20b2012418c80152cd60b9c17482e10402004403f8691102e205414194d304fa422c0ab95c313f20d5c1a740158002003400282bd001e0024839801720fa43f482c831908fa108c20d801b002a00040028423001a038420d8c211cd602b40138e451aee085c77081db0ada324200ac001001e002483990fd20b20c6423e80e1003a06c436f8e6b0936005410b80e31dc10076000800f001241cc23e80cb2122308476e8e3b004e1b2c4fc85a2803700040068005057a003c0049073002e41f487e9059063211f421180e10836006c09b8e6b0cc60054770401b8002190c006800f000a0024839801720fa11f47c480cd0566097c00d9091037a308494a80ad1922076c6bb401b8cea232a00bc00103de05040e786432116026c848401580023912007c0bb0085003600080cd00120014006800f00ca02ec7c4801500be081c847809f00aa185c82c401580023e2481180cb0176019405981c7019a422cab68901117a01dc022905900be53e4847400f8002408c0008005001a003c974814120f9003e0008005001a003c8458001211e023497485e7120a23f483e893f11b6073c0949090801f00040a3843b0a4a4ba483e805b036605040e781ff034e063c84590910a7a3254046814311f90036000800920e5002e0008482800f0004845400580024122001d0670003001c07d8003000a1ecc02d8000800f001c001800501f6032c3d984b50396481c15587248003001400080fb0176048c15e80030016267c08885f70179002e00280fb000202ec09182bd086600340058e98801b001400180fb01961ecc25a81cb2442481c00080bb02460af42198009001a3adc753844b00c241c2006c003000a03ec06587b3096a072c3d887392442481c00080bb02460af421980090de241c406287dd1d51002e00280fb000217dc003800301961ecc25a81cb0f621ce405d8123057a10cc74f8ea10fba3a949ba8b3900e604da003c005000203ec00180cb0f6612d40e591e92442002c05d8123057a17cc00385f701a202f2005c1851682302c0248afc800f000407d80bb024617cc002800301961ecc25a81cb244247a415e8793000e41842be8b89027e051c01c86d0800f000407d80bb0246000c00287b3019612d40e587b10e7248848f49207057a10cc00489f3000e1bc4005826120e23c1ca0888b5034e00e2005c00101f602ec00180050f66048c2f98205019612d40e587b10e7248848f49207057a10cc3c9821f0e4a15ec14b85ad1712241409f88a900720ef41d08d1c800f000407d80bb000600143d98205019612d40e587b10e721c8c91091e9240e048c15e84330d1e3adc7538e611d7a284474f835901c2112c187888d0c3d0016003802b000600141f2800d001610a437b8d1a8017001c01580030016003c3d687410e86001407d800907ca003483784292821001e01580030016003c3d68743000e00540c58191206654c480f40158dee00ac0058007000a000c007833107c200341028397085200da007c00101f602ec091800b01f6000400680cb0006072c01384f5017600240408964800b00340058003000a1d143d6877f001e005407d400f8016001c00180050e8a1eb4041877f0002003c00b803f018e0134957827b0ad6007200bc003000e005c00580050e8a1eb43c187810efe020c1f1831907960bf40ae80010196044c27a801b0d7a56cc0dd817f037e091200dccdf19ca1f8c675400f801a014a002c007002e4e5c0018005001e00a44cf400f8056002c041800101f6001c00b823d001a006c24d84f5001e008c33181a1010d006e07d800d0016020c00180cb03960cc402940058056002c04180fb0196001c00b823d001a000c1028397003600140e583310852019c6ec4005819a000c000849909ea003c1079705000a0ddc096827707e1006e015800b0106000407d80cd0196001c00b9397001a028c001815d0e161dfc4df832903ae1f3400d84f5085237cca128dee80374e5c0eb823d005a006c1ba802122aa17240e980b88037006c1214021971a00841f3813d02a6450a010c021033216440e9402d847a4e5c1288253025e00d4010803d07cd00ae000810501f500a612a9374802f002c00380170c7200fa00bc00b00061d043d680830efe1e043c1800d0002044c27a800f0cbe0684015400d8016028c001815d0e16001c00083dd07ae0f6c1e280fb019603340068017003e1d04044849909ea020c0bf97051c2200c43328b190261007e9cb823d0b6a02e200bc00307b60f5c00580070efe52c403d400d81f60334065800307b60f5c00580a302ba1c2c0038a4701b20dbc041823d0e8202243d6877f001d002e001800b07ae001c154800d13264e5c02880fa801b18cc003400b81f6000c3d487ab0016001c31982a91faa1a1c25a80cd0cee129445a87590ace15b42b09265123e1cb400081990d7a))) (q (ReplayFast.packedGroup 5 0x20c01583110cf2160c0c592a5070601ac4434007809216d42198a470632003402783d913210016000868f00ea0024001802308fa4ba4018805900760054002826904e2002c30586370186230445c88c313be207c03e813f028a003c21988892ade020c01591670cf2160c0c5953f10f6007458f800706fa1e4c41781fb091a0192007c0010d1e01d40048003004611f4018804b009a08140138063007e1e943d0966d063255bc041803d005619e4188858303160e0443d400b80ea0024001802308fa4ba4018800b00820014000868f00ea000c011800925d200c423e800b004e003c00bd66d0f6600fa007c0010d1e01d4001802300124ba4018804908fa10ec18c803d097a00bc022876b008e018c02b8035007e00742cd8160801701242198319047a502c25e83d9062a291cb89804e800b01d4001802300124ba4018847d00b200ec008807f0c16205c3b491dd0a3600e40678433148e5c4c18c940b009d000e00b80018012003c00d80230002000c319800a8003003c030800700b601cc0188001028e064448388630059000e00780530036008c0ff85610ce2018400381cf003a132c2a681a7031e05bc038857d00e6005421d805100ce000c2198193026600140158097239a008200dc01b001e01840038073002a00ec028805908fa4ba4262801100fe00c43058817103a20543b48883118a47745ca84690a36190c29e86670ed601a402e8033052e128401480250d8a007200dc00f00a601cc00a805104ca09b401086332dee159c2b0856d03fe008c9748031036e01b4a02805523d1002e00d800a801b003400f4019801a006203bc00d011d01d6091800a80e7039c0054027804e002a037c091001501a607b806880db03dc03a405b80b6002a02fc05f0015019e07b831c80cb03dc1354063801a03d2000c001011900be000802e80c32124005405d81ee4dba02bd41f00150016002941080ab00340e540538366002a028c4b50015013e00680b8809b00047c3404b80023e0a022c0051d41010e0028bde8083001474d403f800a3a8a01ec0051cb500e60028d9e806f00146064035800a3a62019c00d038100c60009022805b00140f9402b800240da014c00505d5009600282f28047000483e40218002416200ec00121210026004800120e500560008f88801f000484740098012002a006c0cb0015001600084830002003c0a0908b000a0af400e800d03fe040429e854d06320054065908f206e179c25a82a90042242cac490910d0a098c3af4021800a062c2be85e7083629fc42685ad02e21e4c237400f8002003400282bd003a0c6400a800f001241cc847907d0076) (q (ReplayFast.packedGroup 2 0x4102800300ea002401192e908fa00c40028013072e0c645fd8037146601dc611400580021a3c03a800300460024974803108fa016401d800504ca09f4008807f0c16184c30688170ed2477428d8007002e000434780090076000c011876923ba146c018847d0876012c0268075040a0e5c18c9531007a) (ReplayFast.packedGroup 1 0x201bc00180010032017c00182ad0106010a001c0990003001400180010042002487e8022800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38651 : (runProg 6 (evenMask 217) (s38651,get4 s38651 0) p38651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h80 h85 h100 h108 h116 h120 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3290,(R (R Z6891 u6 6) u70 70),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),Z4146,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),(R Z4836 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z5473,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3547,(R (R Z7013 u6 6) u70 70),(R Z166 u8 8)⟩,⟨(R u116 Z1035 116),Z4380,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,(R Z5002 u100 100),Z1831,Z1831⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5662,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z488,Z3745,Z7528,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4546,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2063 u100 100) u120 120),Z5115,(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,⟨(R u57 Z2926 57),(R Z5848 u120 120),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,(R Z3974 u8 8),Z669,Z669⟩,⟨(R u21 Z1461 21),(R Z4710 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5307 u120 120),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z3136 121),(R (R Z6096 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3382,(R (R Z6915 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z910,Z4184,Z910,Z910⟩,⟨Z1616,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1616,Z1616⟩,⟨(R Z2565 u52 52),Z5507,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3591,Z7137,(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1102 21),(R Z4430 u100 100),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1895 101),(R Z5053 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2776 u38 38),(R Z5714 u100 100),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z512,Z3784,Z7773,Z512⟩,⟨Z1354,(R Z4588 u100 100),Z1354,Z1354⟩,⟨Z2126,Z5147,Z2126,Z2126⟩,⟨(R u121 Z2945 121),Z5992,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,(R (R Z4012 u8 8) u100 100),Z724,Z724⟩,⟨Z1505,(R Z4740 u8 8),Z1505,Z1505⟩,⟨(R u46 Z2341 46),Z5364,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u46 Z3175 46),Z6538,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R (R (R Z6938 u6 6) u70 70) u80 80),(R u1 Z45 1)⟩,⟨Z933,Z4272,Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4898 u8 8) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2592,(R Z5550 u100 100),Z2592,Z2592⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3639,Z7239,(R (R Z402 u70 70) u88 88)⟩,⟨(R u24 Z1157 24),Z4468,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1961 37),Z5077,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2808,(R Z5749 u120 120),Z2808,Z2808⟩⟩,⟨⟨Z566,Z3825,Z566,Z566⟩,⟨(R u91 Z1385 91),Z4626,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2188,Z5181,Z2188,Z2188⟩,⟨(R u121 Z2977 121),(R (R (R Z6041 u6 6) u70 70) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z765,Z4058,Z765,Z765⟩,⟨Z1528,(R Z4765 u8 8),Z1528,Z1528⟩,⟨Z2403,Z5402,Z2403,Z2403⟩,⟨Z3236,(R (R Z6726 u6 6) u70 70),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3473,(R (R Z6987 u6 6) u70 70),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z4326,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1771,Z4930,Z1771,Z1771⟩,⟨(R u116 Z2677 116),(R Z5604 u120 120),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z459,Z3690,(R (R Z7410 u80 80) u128 128),Z459⟩,⟨(R u24 Z1210 24),(R Z4514 u100 100),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u101 Z1999 101),Z5096,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2855 u120 120),(R (R Z5783 u100 100) u120 120),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z3866,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),Z4668,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z5220,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3052,(R (R Z6067 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z789,(R Z4106 u120 120),Z789,Z789⟩,⟨Z1544,(R (R Z4803 u8 8) u100 100),Z1544,Z1544⟩,⟨Z2435,Z5441,Z2435,Z2435⟩,⟨Z3271,Z6851,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,(R (R Z6898 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z885,Z4154,Z885,Z885⟩,⟨(R u91 Z1584 91),(R (R Z4845 u8 8) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,Z5479,Z2537,Z2537⟩⟩,⟨⟨Z179,Z3564,(R (R Z7029 u6 6) u70 70),Z179⟩,⟨(R u21 Z1051 21),Z4402,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1879 37),Z5009,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z5689 u120 120),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3750,(R Z7538 u128 128),Z497⟩,⟨Z1324,(R Z4554 u100 100),Z1324,Z1324⟩,⟨(R u57 Z2076 57),Z5129,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2932 121),Z5852,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z674,(R Z3984 u8 8),Z674,Z674⟩,⟨Z1483,(R Z4718 u120 120),Z1483,Z1483⟩,⟨(R u37 Z2291 37),Z5314,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,(R (R Z6921 u6 6) u70 70),(R u65 Z29 65)⟩,⟨Z918,Z4210,Z918,Z918⟩,⟨(R u24 Z1626 24),(R Z4869 u8 8),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u116 Z2571 116),(R Z5532 u100 100),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z331,Z3603,Z7164,Z331⟩,⟨Z1139,Z4442,Z1139,Z1139⟩,⟨(R u101 Z1899 101),Z5060,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,Z5722,Z2784,Z2784⟩⟩,⟨⟨Z534,Z3792,(R Z7796 u128 128),Z534⟩,⟨(R u27 Z1365 27),Z4596,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2137,(R Z5156 u100 100),Z2137,Z2137⟩,⟨(R u57 Z2949 57),(R (R Z6029 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z731,(R Z4022 u8 8),Z731,Z731⟩,⟨Z1509,(R Z4749 u8 8),Z1509,Z1509⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5370,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3193,Z6572,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R (R (R (R Z6945 u6 6) u70 70) u80 80) u128 128),(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z4288,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z4902 u8 8),Z1712,Z1712⟩,⟨(R Z2616 u52 52),Z5569,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z406,Z3645,Z7255,Z406⟩,⟨Z1193,Z4480,Z1193,Z1193⟩,⟨(R u37 Z1971 37),Z5082,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,(R Z5755 u100 100),Z2821,Z2821⟩⟩,⟨⟨Z582,Z3837,Z582,Z582⟩,⟨(R u91 Z1390 91),Z4642,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z5190,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z6045 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4070,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1532,(R (R Z4774 u8 8) u100 100),Z1532,Z1532⟩,⟨Z2411,Z5415,Z2411,Z2411⟩,⟨Z3257,Z6743,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R (R Z6992 u6 6) u70 70),(R u65 Z117 65)⟩,⟨(R u24 Z995 24),Z4344,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1787,Z4954,Z1787,Z1787⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z5610 u100 100),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z469,Z3696,(R Z7450 u80 80),Z469⟩,⟨(R u24 Z1219 24),Z4522,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2028,Z5100,Z2028,Z2028⟩,⟨Z2861,(R Z5787 u100 100),Z2861,Z2861⟩⟩,⟨⟨Z630,Z3875,Z630,Z630⟩,⟨(R u91 Z1422 91),(R Z4678 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2262 108),Z5236,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6071 u6 6) u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4114,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,(R Z4810 u8 8),Z1548,Z1548⟩,⟨Z2443,Z5451,Z2443,Z2443⟩,⟨Z3275,Z6858,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R (R (R Z6902 u6 6) u70 70) u80 80),(R u1 Z17 1)⟩,⟨Z894,Z4166,Z894,Z894⟩,⟨(R u91 Z1591 91),(R Z4853 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,Z5491,Z2551,Z2551⟩⟩,⟨⟨(R Z190 u100 100),Z3570,(R (R (R Z7036 u6 6) u70 70) u128 128),(R Z190 u100 100)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4410,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z5017 u100 100) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2754,(R Z5703 u120 120),Z2754,Z2754⟩⟩,⟨⟨Z501,Z3756,Z7694,Z501⟩,⟨Z1332,(R Z4568 u100 100),Z1332,Z1332⟩,⟨(R u121 Z2100 121),Z5139,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),(R Z5871 u120 120),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 Z684 46),(R Z3996 u8 8),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1496,Z4726,Z1496,Z1496⟩,⟨(R u101 Z2317 101),Z5320,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z6202,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3410,(R (R Z6927 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z924,Z4242,Z924,Z924⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4876 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2579 116),Z5539,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z347,Z3615,Z7179,Z347⟩,⟨(R (R Z1147 u70 70) u88 88),Z4450,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z1904 101),Z5066,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2799,Z5735,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z548 91),Z3814,(R Z7816 u128 128),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z4606 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2152,Z5162,Z2152,Z2152⟩,⟨(R u57 Z2953 57),(R (R Z6033 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,(R Z4038 u8 8),Z739,Z739⟩,⟨Z1514,(R Z4754 u8 8),Z1514,Z1514⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z5378 u100 100) u120 120),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z6714 u6 6) u70 70),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3447,(R (R Z6951 u6 6) u70 70),Z88⟩,⟨(R u91 Z964 91),Z4304,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),Z4906,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2623 116),Z5584,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z429,Z3658,Z7269,Z429⟩,⟨(R (R Z1197 u85 85) u88 88),Z4496,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z5087,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2830,(R Z5771 u100 100),Z2830,Z2830⟩⟩,⟨⟨(R Z590 u44 44),Z3854,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,Z4650,Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z5197,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6058 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4082 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,(R (R Z4789 u8 8) u100 100),Z1536,Z1536⟩,⟨Z2424,(R Z5421 u100 100),Z2424,Z2424⟩,⟨(R Z3262 u128 128),(R Z6784 u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R (R Z6999 u6 6) u70 70),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4358,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1812 u100 100),(R Z4962 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z5647 u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z478,Z3716,(R Z7466 u80 80),Z478⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4530,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5106,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u24 Z2868 24),Z5800,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R Z642 u5 5),Z3882,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),Z4688,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5261,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3105,(R (R Z6083 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z802 u8 8),Z4122,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,(R (R Z4816 u8 8) u100 100),Z1552,Z1552⟩,⟨(R u46 Z2450 46),(R Z5460 u120 120),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3279,Z6876,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R (R Z6908 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z904,(R Z4176 u120 120),Z904,Z904⟩,⟨(R u91 Z1598 91),(R Z4858 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2561,(R Z5503 u120 120),Z2561,Z2561⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3577,(R Z7074 u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4418,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1891 101),Z5039,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2766,(R Z5710 u100 100),Z2766,Z2766⟩⟩,⟨⟨Z508,Z3776,Z7739,Z508⟩,⟨Z1350,(R Z4578 u100 100),Z1350,Z1350⟩,⟨Z2112,Z5143,Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R (R Z5954 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z4004 u8 8),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1501,(R Z4733 u8 8),Z1501,Z1501⟩,⟨(R u46 Z2330 46),Z5326,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u46 Z3170 46),Z6364,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R (R (R Z6932 u6 6) u70 70) u80 80),(R u1 Z38 1)⟩,⟨Z929,Z4260,Z929,Z929⟩,⟨Z1659,(R Z4886 u8 8),Z1659,Z1659⟩,⟨(R u116 Z2583 116),(R Z5546 u100 100),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z352,Z3632,(R Z7197 u80 80),Z352⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4460,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R Z1957 u70 70) u110 110),Z5072,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R Z2803 u120 120),Z5740,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z4614,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2163,Z5172,Z2163,Z2163⟩,⟨(R u121 Z2973 121),(R (R Z6037 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z747,(R Z4046 u8 8),Z747,Z747⟩,⟨Z1519,(R Z4759 u8 8),Z1519,Z1519⟩,⟨Z2392,Z5388,Z2392,Z2392⟩,⟨Z3211,(R (R Z6720 u6 6) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3469,(R (R (R Z6958 u6 6) u70 70) u128 128),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z4312,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1761 u100 100),Z4915,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z5596,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z443 65),Z3666,(R Z7401 u80 80),(R u65 Z443 65)⟩,⟨(R u24 Z1203 24),Z4506,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1995 101),Z5091,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,(R Z5777 u100 100),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z600 108),Z3861,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1398 27),(R Z4660 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,Z5210,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6063 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,Z4090,Z781,Z781⟩,⟨Z1540,(R Z4797 u8 8),Z1540,Z1540⟩,⟨Z2431,Z5432,Z2431,Z2431⟩,⟨Z3267,Z6798,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z161,Z3524,(R (R Z7006 u6 6) u70 70),Z161⟩,⟨(R u116 Z1025 116),Z4366,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1817,Z4976,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5656,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z483,Z3722,(R (R Z7487 u80 80) u128 128),Z483⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4538 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2059 u100 100),(R Z5111 u120 120),(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u24 Z2875 24),(R Z5819 u120 120),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z660,Z3887,Z660,Z660⟩,⟨(R u91 Z1430 91),Z4698,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5274 u100 100),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u57 Z3112 57),(R (R Z6092 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1559 27),(R Z4827 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z5466 u100 100),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3283,(R (R Z6885 u6 6) u70 70),Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R Z6892 u6 6) u70 70),(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z4148,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),(R Z4838 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z5474,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3550,(R (R Z7014 u6 6) u70 70),(R Z167 u8 8)⟩,⟨(R Z1036 u88 88),(R Z4384 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5003,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5665 u100 100),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z489,Z3746,(R Z7530 u128 128),Z489⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4548,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2064,Z5116,Z2064,Z2064⟩,⟨(R u57 Z2929 57),(R Z5849 u120 120),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z670,(R Z3976 u8 8),Z670,Z670⟩,⟨(R u21 Z1467 21),(R Z4712 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5308 u120 120),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3137 121),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,(R (R (R Z6916 u6 6) u70 70) u128 128),(R u65 Z26 65)⟩,⟨Z911,Z4186,Z911,Z911⟩,⟨(R u24 Z1620 24),(R (R Z4865 u8 8) u100 100),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2567 u52 52),Z5508,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3593,Z7140,(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1106 24),(R Z4432 u100 100),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1896 101),Z5054,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2777 u38 38),(R Z5715 u100 100),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R Z7775 u128 128),(R u27 Z518 27)⟩,⟨Z1355,Z4590,Z1355,Z1355⟩,⟨(R u46 Z2134 46),(R Z5150 u100 100),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨Z2946,Z5996,Z2946,Z2946⟩⟩,⟨⟨Z726,(R Z4014 u8 8),Z726,Z726⟩,⟨Z1506,(R Z4744 u8 8),Z1506,Z1506⟩,⟨(R u46 Z2342 46),Z5366,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u46 Z3177 46),Z6562,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R (R (R Z6941 u6 6) u70 70) u80 80),(R u65 Z63 65)⟩,⟨Z934,(R Z4276 u100 100),Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4899 u8 8) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z5552,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3641,Z7243,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u24 Z1158 24),Z4470,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1962 37),(R Z5078 u100 100),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z5750,Z2811,Z2811⟩⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨(R u91 Z1387 91),(R Z4634 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2191 u44 44),(R Z5187 u120 120),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z6042 u6 6) u70 70) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z766,Z4060,Z766,Z766⟩,⟨Z1529,(R Z4766 u8 8),Z1529,Z1529⟩,⟨Z2404,(R Z5412 u120 120),Z2404,Z2404⟩,⟨Z3251,(R (R Z6728 u6 6) u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3475,(R (R Z6989 u6 6) u70 70),(R u1 Z104 1)⟩,⟨Z985,Z4328,Z985,Z985⟩,⟨Z1773,Z4937,Z1773,Z1773⟩,⟨(R u116 Z2682 116),Z5605,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z460,Z3691,(R Z7434 u80 80),Z460⟩,⟨(R u24 Z1212 24),(R Z4516 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2000 101),Z5097,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2856 u120 120),(R (R Z5784 u100 100) u120 120),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3868,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1403 27),Z4670,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z5221,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6068 u6 6) u70 70),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z790,(R Z4108 u120 120),Z790,Z790⟩,⟨Z1545,(R Z4804 u8 8),Z1545,Z1545⟩,⟨(R u46 Z2437 46),Z5442,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3272,Z6853,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R (R Z6899 u6 6) u70 70),(R u1 Z11 1)⟩,⟨Z887,Z4156,Z887,Z887⟩,⟨(R u91 Z1585 91),(R Z4847 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z5480,Z2541,Z2541⟩⟩,⟨⟨Z184,Z3566,(R (R (R Z7030 u6 6) u70 70) u128 128),Z184⟩,⟨(R u21 Z1057 21),Z4404,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1880 37),Z5010,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),Z5691,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3752,Z7558,Z498⟩,⟨Z1329,(R Z4556 u100 100),Z1329,Z1329⟩,⟨Z2086,Z5136,Z2086,Z2086⟩,⟨(R u121 Z2933 121),(R Z5857 u120 120),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z675 46),(R Z3986 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1489,(R Z4720 u120 120),Z1489,Z1489⟩,⟨(R u37 Z2294 37),Z5316,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3144 121),Z6130,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,(R (R Z6922 u6 6) u70 70),(R u65 Z30 65)⟩,⟨Z920,Z4212,Z920,Z920⟩,⟨Z1629,(R Z4870 u8 8),Z1629,Z1629⟩,⟨Z2573,Z5533,Z2573,Z2573⟩⟩,⟨⟨Z332,Z3604,Z7170,Z332⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4444,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z5062,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z5724,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z541 91),Z3810,Z7809,(R u91 Z541 91)⟩,⟨(R u27 Z1368 27),Z4598,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2141 u44 44),Z5158,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z6030 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z732,(R Z4024 u8 8),Z732,Z732⟩,⟨Z1511,(R Z4750 u8 8),Z1511,Z1511⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5371,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3202,Z6617,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3441,(R (R Z6948 u6 6) u70 70),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),(R Z4298 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,(R Z4903 u8 8),Z1726,Z1726⟩,⟨(R Z2618 u52 52),Z5570,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3649,Z7257,(R u1 Z408 1)⟩,⟨Z1194,Z4482,Z1194,Z1194⟩,⟨(R u37 Z1972 37),(R Z5084 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z5760 u100 100),Z2824,Z2824⟩⟩,⟨⟨(R Z587 u44 44),Z3839,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1391 91),Z4644,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2197 108),Z5191,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2982 121),(R (R Z6046 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4072,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1533,(R Z4784 u8 8),Z1533,Z1533⟩,⟨Z2414,Z5416,Z2414,Z2414⟩,⟨(R Z3258 u128 128),Z6745,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R (R Z6993 u6 6) u70 70),(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),(R Z4354 u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1788,Z4955,Z1788,Z1788⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z5613 u100 100) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z471,Z3697,(R Z7453 u80 80),Z471⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4524,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2032 u38 38),Z5101,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2862,(R Z5788 u100 100),Z2862,Z2862⟩⟩,⟨⟨Z634,Z3879,Z634,Z634⟩,⟨(R u91 Z1423 91),(R Z4680 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2265 108),(R Z5237 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6072 u6 6) u70 70),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4116,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R Z4811 u8 8),Z1549,Z1549⟩,⟨Z2444,Z5452,Z2444,Z2444⟩,⟨Z3276,Z6860,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R Z6903 u6 6) u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4168,Z896,Z896⟩,⟨(R u91 Z1592 91),(R (R Z4855 u8 8) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,Z5492,Z2558,Z2558⟩⟩,⟨⟨(R Z191 u100 100),Z3572,Z7037,(R Z191 u100 100)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4412,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5020 u100 100),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2755,(R Z5704 u120 120),Z2755,Z2755⟩⟩,⟨⟨Z503,Z3757,Z7695,Z503⟩,⟨Z1344,(R Z4572 u100 100),Z1344,Z1344⟩,⟨(R u121 Z2102 121),Z5140,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),Z5872,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u46 Z687 46),(R Z3998 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R Z1498 u85 85),Z4728,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2320 101),(R Z5323 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z6306 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R (R Z6929 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z926,Z4246,Z926,Z926⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z4883 u8 8),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2580 116),Z5540,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z348,Z3616,Z7186,Z348⟩,⟨Z1148,(R Z4454 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1932 101),Z5067,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2800 u120 120),Z5736,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3816,Z7846,(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z4608 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z5163,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2954 57),(R (R Z6034 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z742,(R Z4040 u8 8),Z742,Z742⟩,⟨Z1515,(R Z4755 u8 8),Z1515,Z1515⟩,⟨Z2382,(R Z5380 u100 100),Z2382,Z2382⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z6715 u6 6) u70 70),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3449,(R (R Z6954 u6 6) u70 70),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z4306,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z4907,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2626 116),Z5585,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3661,(R Z7297 u80 80),(R u65 Z434 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4498 u120 120),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1986 101),Z5088,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2831,(R Z5772 u100 100),Z2831,Z2831⟩⟩,⟨⟨(R Z591 u44 44),Z3858,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1395 27),Z4652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),(R Z5198 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6060 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z776,(R Z4084 u100 100),Z776,Z776⟩,⟨Z1537,(R Z4792 u8 8),Z1537,Z1537⟩,⟨Z2427,Z5424,Z2427,Z2427⟩,⟨Z3263,(R Z6788 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R (R (R Z7000 u6 6) u70 70) u128 128),(R u65 Z129 65)⟩,⟨(R Z1013 u52 52),Z4360,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1813 u100 100),Z4965,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z5648 u120 120),Z2700,Z2700⟩⟩,⟨⟨Z480,Z3718,(R (R Z7467 u80 80) u128 128),Z480⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4532,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5107,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u24 Z2869 24),Z5805,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R Z643 u5 5),Z3883,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),Z4690,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R Z5264 u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),(R (R Z6089 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4126,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R Z4819 u8 8),Z1553,Z1553⟩,⟨(R u46 Z2451 46),Z5461,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3280,(R Z6877 u128 128),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R (R Z6909 u6 6) u70 70),(R u65 Z22 65)⟩,⟨Z906,Z4178,Z906,Z906⟩,⟨Z1606,(R (R Z4859 u8 8) u100 100),Z1606,Z1606⟩,⟨(R Z2562 u52 52),(R Z5504 u120 120),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3578,Z7092,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4420,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1892 101),Z5040,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2768,(R Z5711 u100 100),Z2768,Z2768⟩⟩,⟨⟨Z509,Z3780,Z7766,Z509⟩,⟨Z1351,(R Z4580 u100 100),Z1351,Z1351⟩,⟨Z2117,(R Z5144 u120 120),Z2117,Z2117⟩,⟨(R u121 Z2942 121),(R (R Z5955 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z4006 u8 8),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1502,(R Z4735 u8 8),Z1502,Z1502⟩,⟨(R u46 Z2332 46),(R Z5330 u100 100),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u46 Z3172 46),Z6370,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R (R (R Z6935 u6 6) u70 70) u80 80),(R u1 Z39 1)⟩,⟨Z930,Z4262,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4887 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,(R (R Z5547 u100 100) u120 120),Z2584,Z2584⟩⟩,⟨⟨Z386,Z3633,Z7205,Z386⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4462,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z1958,Z5073,Z1958,Z1958⟩,⟨Z2804,Z5742,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z558 91),Z3822,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z4616,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2168 u110 110),(R Z5174 u120 120),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2974 121),(R (R Z6038 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z761,(R Z4048 u8 8),Z761,Z761⟩,⟨Z1524,(R Z4761 u8 8),Z1524,Z1524⟩,⟨Z2394,(R Z5399 u120 120),Z2394,Z2394⟩,⟨Z3219,(R (R Z6721 u6 6) u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3470,(R (R Z6982 u6 6) u70 70),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),Z4316,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1762 u100 100),(R Z4917 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2639,(R Z5598 u100 100),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R Z7402 u80 80),(R u65 Z447 65)⟩,⟨(R u24 Z1205 24),Z4508,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u101 Z1996 101),(R Z5092 u100 100),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2852,(R Z5778 u100 100),Z2852,Z2852⟩⟩,⟨⟨Z605,Z3862,Z605,Z605⟩,⟨(R u27 Z1399 27),Z4662,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2250 108),Z5211,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6064 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4096,Z783,Z783⟩,⟨Z1541,(R Z4798 u8 8),Z1541,Z1541⟩,⟨Z2432,Z5434,Z2432,Z2432⟩,⟨Z3268,Z6804,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3525,(R (R Z7007 u6 6) u70 70),(R Z162 u8 8)⟩,⟨Z1029,Z4368,Z1029,Z1029⟩,⟨Z1819,Z4977,Z1819,Z1819⟩,⟨(R u37 Z2712 37),(R Z5659 u120 120),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z484,Z3724,Z7512,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4540 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2060 u100 100) u120 120),Z5112,(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,⟨(R u24 Z2879 24),(R Z5834 u120 120),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z665,Z3888,Z665,Z665⟩,⟨Z1446,Z4704,Z1446,Z1446⟩,⟨Z2276,(R Z5276 u100 100),Z2276,Z2276⟩,⟨(R u57 Z3117 57),(R (R Z6093 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4138,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),(R (R Z4828 u8 8) u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2488,(R (R Z5469 u100 100) u120 120),Z2488,Z2488⟩,⟨Z3284,(R (R (R Z6886 u6 6) u70 70) u80 80),Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R (R Z6893 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z883,(R Z4150 u100 100),Z883,Z883⟩,⟨(R u27 Z1571 27),(R (R Z4839 u8 8) u100 100),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z5475,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z172,Z3551,(R (R (R Z7015 u6 6) u70 70) u128 128),Z172⟩,⟨(R u21 Z1044 21),Z4388,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5005,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u101 Z2729 101),(R (R Z5668 u100 100) u120 120),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z492,Z3747,Z7534,Z492⟩,⟨Z1307,Z4550,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z5125,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z5850,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z671,(R Z3978 u8 8),Z671,Z671⟩,⟨Z1470,(R Z4714 u120 120),Z1470,Z1470⟩,⟨(R u37 Z2287 37),(R Z5309 u120 120),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,(R (R (R Z6917 u6 6) u70 70) u80 80),(R u65 Z27 65)⟩,⟨Z914,Z4188,Z914,Z914⟩,⟨(R u24 Z1621 24),(R (R Z4866 u8 8) u100 100),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2568 116),(R Z5511 u100 100),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3596,Z7142,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1108 24),Z4434,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1897 101),Z5058,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),(R Z5716 u100 100),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3787,Z7794,(R u27 Z522 27)⟩,⟨Z1356,Z4592,Z1356,Z1356⟩,⟨(R u46 Z2135 46),(R Z5151 u100 100),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z2947 57),Z5998,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z728,(R Z4016 u8 8),Z728,Z728⟩,⟨Z1507,(R (R Z4747 u8 8) u120 120),Z1507,Z1507⟩,⟨(R u46 Z2345 46),Z5367,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u46 Z3178 46),Z6564,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R (R Z6943 u6 6) u70 70) u80 80),(R u65 Z64 65)⟩,⟨Z935,Z4280,Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4900 u8 8) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z5557,Z2606,Z2606⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3642,Z7246,(R (R Z404 u80 80) u88 88)⟩,⟨(R u21 Z1164 21),Z4472,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1969 37),Z5079,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z5751,Z2813,Z2813⟩⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,⟨(R u91 Z1388 91),(R Z4636 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),(R Z5188 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z6043 u6 6) u70 70) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z768,Z4062,Z768,Z768⟩,⟨Z1530,(R Z4767 u8 8),Z1530,Z1530⟩,⟨Z2406,(R Z5413 u120 120),Z2406,Z2406⟩,⟨Z3252,(R (R Z6729 u6 6) u70 70),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R (R Z6990 u6 6) u70 70),(R u65 Z115 65)⟩,⟨Z989,(R Z4332 u100 100),Z989,Z989⟩,⟨Z1774,Z4952,Z1774,Z1774⟩,⟨(R u116 Z2688 116),Z5606,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z462,Z3692,(R Z7441 u80 80),Z462⟩,⟨(R u24 Z1214 24),Z4518,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2011,(R Z5098 u120 120),Z2011,Z2011⟩,⟨(R Z2857 u120 120),(R (R Z5785 u100 100) u120 120),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u27 Z1404 27),Z4672,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),Z5224,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3074 u52 52),(R (R Z6069 u6 6) u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z793,Z4110,Z793,Z793⟩,⟨Z1546,(R Z4806 u8 8),Z1546,Z1546⟩,⟨(R u46 Z2438 46),Z5443,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3273,Z6854,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R (R (R Z6900 u6 6) u70 70) u128 128),(R u1 Z15 1)⟩,⟨Z888,Z4158,Z888,Z888⟩,⟨(R u91 Z1586 91),(R (R Z4849 u8 8) u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,Z5488,Z2547,Z2547⟩⟩,⟨⟨Z188,Z3568,(R (R Z7034 u6 6) u70 70),Z188⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4406 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z5011,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),Z5696,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3754,Z7564,Z499⟩,⟨Z1330,(R Z4560 u100 100),Z1330,Z1330⟩,⟨(R u121 Z2093 121),Z5137,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R Z5869 u120 120),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z678 46),(R Z3990 u8 8),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R Z1494 u85 85),Z4722,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2313 101),(R Z5317 u100 100),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),(R Z6174 u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3403,(R (R Z6923 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z921,Z4222,Z921,Z921⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z4872 u8 8) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2577,Z5535,Z2577,Z2577⟩⟩,⟨⟨Z334,Z3613,(R Z7173 u80 80),Z334⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4446,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1902 101),(R Z5063 u100 100),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2796,(R Z5728 u120 120),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R Z7811 u128 128),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z4602,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2145 108),Z5159,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),(R (R Z6031 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,(R (R Z4034 u8 8) u120 120),Z733,Z733⟩,⟨Z1512,(R Z4752 u8 8),Z1512,Z1512⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5372,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6619,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3443,(R (R Z6949 u6 6) u70 70),(R u65 Z71 65)⟩,⟨(R u27 Z951 27),(R Z4300 u120 120),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1732,Z4904,Z1732,Z1732⟩,⟨(R Z2619 u52 52),(R Z5581 u120 120),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3651,Z7263,(R u1 Z411 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4484,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),Z5085,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,(R Z5767 u100 100),Z2827,Z2827⟩⟩,⟨⟨(R Z588 u44 44),Z3840,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1392 91),Z4646,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2198 108),Z5192,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2998,(R (R Z6047 u6 6) u70 70),Z2998,Z2998⟩⟩,⟨⟨(R Z773 u80 80),Z4078,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1534,(R Z4785 u8 8),Z1534,Z1534⟩,⟨Z2416,Z5417,Z2416,Z2416⟩,⟨(R Z3259 u128 128),Z6746,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R (R Z6996 u6 6) u70 70),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R Z4355 u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1791,(R Z4956 u100 100),Z1791,Z1791⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z5616 u100 100),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z472,Z3701,(R Z7458 u80 80),Z472⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4526,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5103,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u24 Z2863 24),Z5796,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z639 u5 5),Z3880,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1424 91),Z4682,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2268 108),(R Z5243 u120 120),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3094 108),(R (R Z6081 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z800,Z4118,Z800,Z800⟩,⟨Z1550,(R Z4812 u8 8),Z1550,Z1550⟩,⟨Z2445,(R Z5454 u100 100),Z2445,Z2445⟩,⟨Z3277,(R Z6862 u128 128),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R (R Z6906 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z898,Z4170,Z898,Z898⟩,⟨(R u91 Z1596 91),(R Z4856 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2559,Z5493,Z2559,Z2559⟩⟩,⟨⟨(R Z192 u100 100),Z3574,(R Z7038 u80 80),(R Z192 u100 100)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4414,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1889 101),(R Z5025 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,(R Z5708 u100 100),Z2758,Z2758⟩⟩,⟨⟨Z506,Z3763,(R Z7696 u128 128),Z506⟩,⟨Z1345,(R (R Z4574 u100 100) u120 120),Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5141,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z5878 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4000 u8 8),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1499 u85 85),Z4730,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2322 101),Z5324,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u46 Z3166 46),(R Z6318 u80 80),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨Z35,Z3413,(R (R Z6930 u6 6) u70 70),Z35⟩,⟨Z927,Z4248,Z927,Z927⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z4884 u8 8),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2581 116),(R Z5544 u100 100),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z349,Z3619,(R Z7188 u80 80),Z349⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4456 u120 120),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1934 101),(R Z5069 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2801 u120 120),Z5737,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R Z7852 u128 128),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z4610,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),Z5165,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2955 57),(R (R Z6035 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z744,(R Z4042 u8 8),Z744,Z744⟩,⟨Z1517,(R Z4757 u8 8),Z1517,Z1517⟩,⟨Z2388,(R Z5381 u100 100),Z2388,Z2388⟩,⟨(R Z3209 u110 110),(R (R (R Z6716 u6 6) u70 70) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R (R Z6956 u6 6) u70 70),(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z4308,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1759 u100 100),Z4910,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2627 116),Z5587,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3663,(R Z7299 u80 80),(R u65 Z437 65)⟩,⟨(R Z1199 u88 88),(R Z4500 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1987 101),Z5089,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2843,(R Z5773 u100 100),Z2843,Z2843⟩⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,⟨(R u27 Z1396 27),(R Z4658 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),(R Z5204 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6061 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,⟨Z1538,(R (R Z4795 u8 8) u120 120),Z1538,Z1538⟩,⟨Z2429,(R Z5427 u120 120),Z2429,Z2429⟩,⟨Z3265,(R Z6790 u80 80),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R (R Z7001 u6 6) u70 70),(R u65 Z130 65)⟩,⟨Z1018,Z4362,Z1018,Z1018⟩,⟨(R Z1814 u100 100),(R Z4969 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u37 Z2703 37),(R Z5649 u120 120),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3719,(R (R Z7482 u80 80) u128 128),Z481⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4534,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2052,Z5108,Z2052,Z2052⟩,⟨Z2873,(R Z5811 u120 120),Z2873,Z2873⟩⟩,⟨⟨Z645,Z3884,Z645,Z645⟩,⟨(R u91 Z1428 91),Z4692,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z5270 u100 100),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z3110 57),(R (R Z6090 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z830,Z4130,Z830,Z830⟩,⟨(R u27 Z1554 27),(R (R Z4822 u8 8) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,Z5462,Z2455,Z2455⟩,⟨Z3281,Z6881,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R (R Z6912 u6 6) u70 70),(R u65 Z23 65)⟩,⟨Z908,Z4180,Z908,Z908⟩,⟨(R u24 Z1614 24),(R (R Z4861 u8 8) u100 100),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2563 u52 52),(R Z5505 u120 120),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z300,Z3579,Z7129,Z300⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4426,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z1893 101),(R Z5051 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,(R Z5712 u100 100),Z2771,Z2771⟩⟩,⟨⟨Z510,Z3782,(R Z7768 u128 128),Z510⟩,⟨Z1352,(R Z4584 u100 100),Z1352,Z1352⟩,⟨(R u46 Z2122 46),Z5145,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2943 121),(R (R Z5956 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4008 u8 8),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1503,(R Z4736 u8 8),Z1503,Z1503⟩,⟨(R u46 Z2335 46),(R Z5353 u100 100),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3173,Z6494,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R (R (R Z6936 u6 6) u70 70) u80 80),(R u1 Z43 1)⟩,⟨Z931,Z4264,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4888 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R Z5548 u100 100),Z2586,Z2586⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3635,(R Z7214 u128 128),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u24 Z1154 24),Z4464,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1959 37),Z5074,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2805 u120 120),(R Z5747 u120 120),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R u91 Z1383 91),Z4618,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z5175,Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R (R Z6039 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z763,Z4050,Z763,Z763⟩,⟨Z1526,(R Z4762 u8 8),Z1526,Z1526⟩,⟨Z2398,Z5400,Z2398,Z2398⟩,⟨Z3233,(R (R Z6722 u6 6) u70 70),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3471,(R (R Z6983 u6 6) u70 70),(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z4320,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1763,Z4926,Z1763,Z1763⟩,⟨Z2646,Z5599,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R Z7406 u80 80),(R u65 Z450 65)⟩,⟨(R u24 Z1206 24),Z4510,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1997 101),Z5093,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2853 u120 120),(R (R Z5779 u100 100) u120 120),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u108 Z606 108),Z3863,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1400 27),Z4664,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),(R Z5212 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6065 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,⟨Z1542,(R Z4799 u8 8),Z1542,Z1542⟩,⟨Z2433,Z5436,Z2433,Z2433⟩,⟨Z3269,Z6839,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3545,(R (R (R Z7008 u6 6) u70 70) u128 128),(R Z163 u8 8)⟩,⟨(R u116 Z1030 116),Z4372,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,Z4978,Z1822,Z1822⟩,⟨(R u37 Z2714 37),Z5660,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z485,Z3742,Z7519,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4542,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2061 u120 120),Z5113,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u57 Z2916 57),Z5841,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z3890,Z666,Z666⟩,⟨Z1447,Z4706,Z1447,Z1447⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z5294 u120 120),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3118 57),(R (R Z6094 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4140,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),(R Z4831 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R Z5471 u100 100),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3288,(R (R Z6887 u6 6) u70 70),Z3288,Z3288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R (R Z6896 u6 6) u70 70),(R u1 Z9 1)⟩,⟨Z884,(R Z4152 u100 100),Z884,Z884⟩,⟨(R u91 Z1580 91),(R Z4842 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z5478,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z178,Z3563,(R (R Z7028 u6 6) u70 70),Z178⟩,⟨(R u21 Z1046 21),Z4400,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5008 u120 120),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u101 Z2732 101),(R Z5671 u100 100),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z496,Z3749,Z7536,Z496⟩,⟨Z1321,Z4552,Z1321,Z1321⟩,⟨(R u57 Z2070 57),Z5127,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z5851,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z672,(R Z3983 u8 8),Z672,Z672⟩,⟨Z1476,(R Z4716 u120 120),Z1476,Z1476⟩,⟨(R u37 Z2290 37),Z5313,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R (R (R Z6099 u6 6) u70 70) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,(R (R Z6918 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z916,Z4202,Z916,Z916⟩,⟨Z1622,(R (R Z4867 u8 8) u100 100),Z1622,Z1622⟩,⟨(R u116 Z2570 116),(R Z5522 u100 100),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3599,(R Z7151 u128 128),(R Z326 u5 5)⟩,⟨(R u24 Z1110 24),Z4436,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1898 101),Z5059,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2779 u38 38),(R Z5721 u120 120),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3789,(R Z7795 u128 128),(R u27 Z531 27)⟩,⟨Z1357,Z4594,Z1357,Z1357⟩,⟨(R u46 Z2136 46),(R (R Z5153 u100 100) u120 120),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z2948 57),Z6000,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z729,(R Z4018 u8 8),Z729,Z729⟩,⟨Z1508,(R Z4748 u8 8),Z1508,Z1508⟩,⟨(R u46 Z2348 46),(R Z5369 u120 120),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3180,Z6570,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R (R (R Z6944 u6 6) u70 70) u80 80),(R u65 Z65 65)⟩,⟨Z936,Z4286,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4901 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,(R Z5568 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3644,Z7254,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1167,(R Z4476 u100 100),Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z5081,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z5752,Z2815,Z2815⟩⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,⟨(R u91 Z1389 91),Z4638,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),(R Z5189 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z6044 u6 6) u70 70) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z770,Z4068,Z770,Z770⟩,⟨Z1531,(R Z4770 u8 8),Z1531,Z1531⟩,⟨Z2407,(R Z5414 u120 120),Z2407,Z2407⟩,⟨Z3253,(R (R (R Z6730 u6 6) u70 70) u128 128),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R (R Z6991 u6 6) u70 70) u128 128),(R u65 Z116 65)⟩,⟨Z992,Z4342,Z992,Z992⟩,⟨Z1786,Z4953,Z1786,Z1786⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z5607,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨Z463,Z3694,(R Z7445 u80 80),Z463⟩,⟨(R u24 Z1216 24),Z4520,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2016,Z5099,Z2016,Z2016⟩,⟨Z2858,(R Z5786 u100 100),Z2858,Z2858⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨(R u91 Z1421 91),Z4674,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2261 108),(R Z5231 u120 120),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6070 u6 6) u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z796,Z4112,Z796,Z796⟩,⟨Z1547,(R (R Z4809 u8 8) u120 120),Z1547,Z1547⟩,⟨(R u46 Z2439 46),Z5445,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3274,(R Z6855 u128 128),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R (R Z6901 u6 6) u70 70),(R u1 Z16 1)⟩,⟨Z892,Z4164,Z892,Z892⟩,⟨(R u91 Z1590 91),(R Z4852 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,(R Z5490 u120 120),Z2548,Z2548⟩⟩,⟨⟨(R Z189 u100 100),Z3569,(R (R (R Z7035 u6 6) u70 70) u128 128),(R Z189 u100 100)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4408 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1883 37),(R Z5014 u100 100),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2753,(R Z5702 u120 120),Z2753,Z2753⟩⟩,⟨⟨Z500,Z3755,Z7688,Z500⟩,⟨Z1331,(R Z4564 u100 100),Z1331,Z1331⟩,⟨(R u121 Z2096 121),(R Z5138 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R Z5870 u120 120),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z681 46),(R Z3992 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1495 u85 85),Z4724,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2316 101),Z5318,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z6194,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3408,(R (R Z6924 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z922,(R Z4238 u120 120),Z922,Z922⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z4874 u8 8),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2578 116),(R Z5538 u120 120),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z335,Z3614,Z7178,Z335⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4448,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z5065,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R Z5734 u120 120),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z546 91),Z3813,Z7815,(R u91 Z546 91)⟩,⟨(R u27 Z1372 27),Z4604,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2147 108),(R Z5161 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2952 57),(R (R Z6032 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z734,(R (R Z4036 u8 8) u120 120),Z734,Z734⟩,⟨Z1513,(R Z4753 u8 8),Z1513,Z1513⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z5375 u100 100),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3206 u128 128),(R (R Z6713 u6 6) u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3446,(R (R Z6950 u6 6) u70 70),(R Z87 u70 70)⟩,⟨(R u27 Z954 27),Z4302,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z4905,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2621 116),(R Z5582 u120 120),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3656,Z7267,(R u1 Z415 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4486,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5086,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,(R (R Z5770 u100 100) u120 120),Z2829,Z2829⟩⟩,⟨⟨(R Z589 u44 44),Z3841,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1393 91),Z4648,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2200 108),Z5194,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2999,(R (R Z6048 u6 6) u70 70),Z2999,Z2999⟩⟩,⟨⟨(R Z774 u80 80),Z4080,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1535,(R Z4788 u8 8),Z1535,Z1535⟩,⟨Z2418,Z5420,Z2418,Z2418⟩,⟨(R Z3260 u128 128),(R Z6747 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R (R Z6998 u6 6) u70 70),(R u65 Z126 65)⟩,⟨Z1003,(R Z4356 u120 120),Z1003,Z1003⟩,⟨Z1811,Z4957,Z1811,Z1811⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z5636,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨Z475,Z3708,(R Z7463 u80 80),Z475⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4528,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5104,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2867,(R Z5798 u120 120),Z2867,Z2867⟩⟩,⟨⟨(R Z640 u5 5),Z3881,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),Z4684,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5258 u100 100),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6082 u6 6) u70 70),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4120,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z4815 u8 8),Z1551,Z1551⟩,⟨(R u46 Z2449 46),Z5457,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3278,Z6875,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z6907 u6 6) u70 70),(R u65 Z20 65)⟩,⟨Z901,(R Z4174 u120 120),Z901,Z901⟩,⟨(R u91 Z1597 91),(R Z4857 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,Z5498,Z2560,Z2560⟩⟩,⟨⟨(R Z193 u100 100),Z3575,Z7045,(R Z193 u100 100)⟩,⟨Z1095,Z4416,Z1095,Z1095⟩,⟨(R u101 Z1890 101),(R Z5038 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2764,(R Z5709 u100 100),Z2764,Z2764⟩⟩,⟨⟨Z507,Z3775,Z7736,Z507⟩,⟨Z1347,(R (R Z4576 u100 100) u120 120),Z1347,Z1347⟩,⟨(R u121 Z2109 121),Z5142,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),(R (R Z5953 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z703,(R Z4002 u8 8),Z703,Z703⟩,⟨Z1500,Z4732,Z1500,Z1500⟩,⟨(R Z2325 u110 110),Z5325,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u46 Z3168 46),Z6362,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R (R (R Z6931 u6 6) u70 70) u128 128),(R u1 Z37 1)⟩,⟨Z928,Z4256,Z928,Z928⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z4885 u8 8) u120 120),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2582 116),(R Z5545 u100 100),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z350,Z3620,(R Z7192 u80 80),Z350⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4458,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1937 101),Z5070,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2802 u120 120),(R Z5739 u120 120),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3818,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z4612,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),Z5171,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2956 57),(R (R Z6036 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z746,(R Z4044 u8 8),Z746,Z746⟩,⟨Z1518,(R (R Z4758 u8 8) u100 100),Z1518,Z1518⟩,⟨Z2389,Z5383,Z2389,Z2389⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z6717 u6 6) u70 70),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R (R Z6957 u6 6) u70 70),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z4310,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u100 100),Z4914,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2630 116),Z5591,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,Z7368,(R u65 Z441 65)⟩,⟨(R u24 Z1202 24),Z4502,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1988 101),Z5090,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2847,(R (R Z5775 u100 100) u120 120),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z595 108),Z3860,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1397 27),(R Z4659 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2209,Z5209,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6062 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4088,Z780,Z780⟩,⟨Z1539,(R Z4796 u8 8),Z1539,Z1539⟩,⟨Z2430,Z5431,Z2430,Z2430⟩,⟨Z3266,(R Z6791 u80 80),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R (R Z7004 u6 6) u70 70),Z141⟩,⟨(R u116 Z1019 116),Z4364,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1815 u100 100),(R Z4975 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2708 37),(R Z5653 u100 100),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z482,Z3721,(R Z7486 u80 80),Z482⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4536,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2058 u100 100) u120 120),Z5109,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨(R u24 Z2874 24),(R Z5813 u120 120),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z647,Z3886,Z647,Z647⟩,⟨(R u91 Z1429 91),(R Z4696 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z5273 u100 100) u120 120),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u57 Z3111 57),(R (R Z6091 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4132,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1558 27),(R Z4826 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2466 108),Z5463,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3282,(R (R Z6884 u6 6) u70 70),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R (R Z6914 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z909,Z4182,Z909,Z909⟩,⟨(R u24 Z1615 24),(R (R Z4862 u8 8) u100 100),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2564 u52 52),Z5506,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3589,Z7135,(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1100 21),Z4428,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1894 101),(R Z5052 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2774 u38 38),(R (R Z5713 u100 100) u120 120),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z511,Z3783,Z7771,Z511⟩,⟨Z1353,(R Z4586 u100 100),Z1353,Z1353⟩,⟨(R u46 Z2124 46),Z5146,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2944 121),Z5990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R (R Z4010 u8 8) u100 100),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1504,(R Z4738 u8 8),Z1504,Z1504⟩,⟨(R u46 Z2339 46),(R Z5363 u100 100),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u46 Z3174 46),Z6534,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R (R (R Z6937 u6 6) u70 70) u80 80),(R u1 Z44 1)⟩,⟨Z932,Z4270,Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4892 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2587,(R Z5549 u100 100),Z2587,Z2587⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3637,Z7238,(R (R Z401 u70 70) u80 80)⟩,⟨(R u24 Z1155 24),Z4466,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1960 37),Z5076,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,(R Z5748 u120 120),Z2806,Z2806⟩⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨(R u91 Z1384 91),Z4620,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2181,Z5177,Z2181,Z2181⟩,⟨(R u121 Z2976 121),(R (R Z6040 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z764,Z4052,Z764,Z764⟩,⟨Z1527,(R (R Z4764 u8 8) u120 120),Z1527,Z1527⟩,⟨Z2401,Z5401,Z2401,Z2401⟩,⟨Z3234,(R (R Z6723 u6 6) u70 70),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3472,(R (R Z6984 u6 6) u70 70),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4324,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,(R Z4927 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2675 116),Z5601,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z455,Z3689,(R Z7409 u80 80),Z455⟩,⟨(R u24 Z1208 24),Z4512,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u101 Z1998 101),Z5095,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2854 u120 120),(R Z5782 u100 100),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3864,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),Z4666,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z5213,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6066 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,⟨Z1543,(R Z4802 u8 8),Z1543,Z1543⟩,⟨Z2434,Z5440,Z2434,Z2434⟩,⟨Z3270,Z6840,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R (R Z7011 u6 6) u70 70),(R Z164 u8 8)⟩,⟨(R u116 Z1031 116),Z4378,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1825,Z4980,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5661,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z486,Z3743,Z7522,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4544,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2062 u100 100) u120 120),Z5114,(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,⟨(R u57 Z2917 57),(R Z5847 u120 120),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z668,Z3891,Z668,Z668⟩,⟨(R u21 Z1455 21),Z4708,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5301,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z3132 121),(R (R Z6095 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4142,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R (R Z4834 u8 8) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2493 57),(R Z5472 u100 100),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3289,(R (R Z6890 u6 6) u70 70),Z3289,Z3289⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38651 ok38651)
