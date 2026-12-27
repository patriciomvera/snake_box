import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s42222 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 864779649745649816) (lf 139651063988320) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 891787497708085256) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 1062963870664622092) (lf 16040911075) (lf 16040911075))) (node (node (lf 221195) (lf 3539287) (lf 221195) (lf 221195)) (node (lf 12685025453) (lf 837768496401563700) (lf 12685025453) (lf 12685025453)) (node (lf 98530627489893313900199942) (lf 846761396367941658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567834702) (lf 6936768493214165762080) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3557007385) (lf 13087408248) (lf 3557007385) (lf 3557007385)) (node (lf 132504104607917) (lf 756690505747988508) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465223) (lf 135805525262396) (lf 5436465223) (lf 5436465223)) (lf 8121131109)) (node (node (lf 33537051025421) (lf 1135014320024813612) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 1134999473396580392) (lf 12416622745) (lf 12416622745)) (node (lf 117661972889752) (lf 8781370829800298774536) (lf 117661972889752) (lf 117661972889752)) (lf 14093884496544902529086))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 6778429481) (lf 774702708455473176) (lf 6778429481) (lf 6778429481)) (node (lf 1581121) (lf 1112467182681440268) (lf 1581121) (lf 1581121)) (node (lf 16175112361) (lf 8781370833098833657870) (lf 16175112361) (lf 16175112361))) (node (node (lf 87420906365063) (lf 3309935) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 105562780729408) (lf 61026049777679) (lf 61026049777679)) (node (lf 1477224663142154248) (lf 806241101060374560) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1974385) (lf 1062958374448578592) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 878307490923020316) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 8855247889082935050268) (lf 1482931) (lf 1482931)) (node (lf 1071971074416623758) (lf 1112503470458011718) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974951)) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7379508373079091216430) (lf 1548349) (lf 1548349)) (node (lf 138553096569036) (lf 7674737322161552801800) (lf 138553096569036) (lf 138553096569036)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 810734804009386014) (lf 15503581351) (lf 15503581351)) (node (lf 12953559225) (lf 129754385711116) (lf 12953559225) (lf 12953559225)) (node (lf 16040943843) (lf 7674737325460087685134) (lf 16040943843) (lf 16040943843))) (node (node (lf 114908697059465) (lf 3473785) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040452239) (lf 9664659552) (lf 16040452239) (lf 16040452239)) (node (lf 13490495625) (lf 1071944680231256096) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 1062963873080541232) (lf 16175177937) (lf 16175177937))) (node (node (lf 88520954929289) (lf 954870333990141982) (lf 88520954929289) (lf 88520954929289)) (node (lf 516153) (lf 9371909845535072895004) (lf 516153) (lf 516153)) (node (lf 1728595) (lf 5239505895649074839560) (lf 1728595) (lf 1728595)) (lf 16980599019)) (node (node (lf 105014032031887) (lf 1135014320964337722) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 1080966172667281466) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932333383710) (lf 6493947545257412608012) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3260685))) (node (node (node (lf 1188989886728962057) (lf 3490121) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524425) (lf 92368641392680) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 1112497969141694478) (lf 1613893) (lf 1613893)) (node (lf 8855504637150434525356) (lf 7674638252865355120666) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638247921714299016) (lf 107212988088350) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124826914795126824) (lf 1134990677303558168) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1925327) (lf 129754183655472) (lf 1925327) (lf 1925327)) (node (lf 2056437) (lf 8781587035567761784900) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 1035935127954047016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 9297969747952281223198) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 1062927586511929352) (lf 16443416773) (lf 16443416773)) (lf 2072827)) (node (node (lf 53330676293657) (lf 1135017070347386952) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 1112467182413004808) (lf 106115557073053) (lf 106115557073053)) (node (lf 1603345245797105732) (lf 7305703363693911605260) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408153)))) (node (node (node (node (lf 9518817198302440800262) (lf 3375401) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 936823494652878856) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 6493947546356924235790) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206988891270258698) (lf 3342687) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906349229) (lf 1026919680751468596) (lf 15906349229) (lf 15906349229)) (node (lf 118211393151111) (lf 1112496870435356698) (lf 118211393151111) (lf 118211393151111)) (node (lf 110621361574202983892762670) (lf 1062946279820492832) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1243022086335823890) (lf 878296495538143256) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 132504104607889) (lf 7379472334386467536924) (lf 132504104607889) (lf 132504104607889)) (node (lf 647239) (lf 1112497972765573188) (lf 647239) (lf 647239)) (lf 8389566549)) (node (node (lf 4093878285) (lf 900827139535339566) (lf 4093878285) (lf 4093878285)) (node (lf 864792845361676440) (lf 7379508371979579588652) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 745555) (lf 7674638242969750470664) (lf 745555) (lf 745555)) (lf 1148555360443678910))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 1315106070263562274) (lf 774704907478728732) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 35738221944865) (lf 806241099718197260) (lf 35738221944865) (lf 35738221944865)) (node (lf 131956832239784) (lf 7674638246268285353998) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702695) (lf 105562780926016) (lf 11879702695) (lf 11879702695)) (node (lf 110514274869385) (lf 882793495881351200) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723467824) (lf 1071986464424575008) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10671546515) (lf 107212853477404) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 837755299040804892) (lf 1482805) (lf 1482805)) (node (lf 1513262256791076936) (lf 1071965574978715718) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2023639)) (node (node (lf 2214846487) (lf 1080971125033140276) (lf 2214846487) (lf 2214846487)) (node (lf 68723839311931) (lf 1080959576134516782) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135026967093543068) (lf 8781587002582412951560) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 1080950781652107294) (lf 2751782921) (lf 2751782921)) (node (lf 106115288670369) (lf 1112519959240359948) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056427) (lf 8781587005880947834894) (lf 2056427) (lf 2056427))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 1144039659342381156) (lf 1450033) (lf 1450033)) (node (lf 1646729) (lf 846773494955343920) (lf 1646729) (lf 1646729)) (node (lf 132507057660081) (lf 7674728343549600366652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780617) (lf 1080971123556745246) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123072213014) (lf 1080949680529866780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698602707) (lf 6936606350433440595976) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 855771900802187406) (lf 1026927930309902400) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 95509714830349899516968988) (lf 9371909869724328706120) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 193520556703776) (lf 7674539165976971395084) (lf 193520556703776) (lf 193520556703776)) (lf 3211535))) (node (node (node (lf 110512261111943) (lf 3293515) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550774947) (lf 900814493138354220) (lf 12550774947) (lf 12550774947)) (node (lf 1459221259681833026) (lf 129751901954062) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1957999) (lf 7674692296060883664922) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 107213927612460) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 6641539521041959993372) (lf 97318524526761) (lf 97318524526761)) (node (lf 1053962173398220994) (lf 1071953475719815216) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056439) (lf 1071986466974711878) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 1144021519011135528) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 7084324435803647606824) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 6936669400828223897608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980598973)) (node (node (lf 10625756967207516209176) (lf 116561319755860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 720650710592782344) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 7231970430594467725324) (lf 16443613413) (lf 16443613413)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1135033563021803622) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 129754385678344) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 7674539167076483022862) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 1144013271063314484) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 936833390257528858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452495) (lf 7674692299359418548256) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1243039680132513816) (lf 107212585041944) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 8855301943827497320592) (lf 774704905868115996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 647183) (lf 129755526881348) (lf 647183) (lf 647183)) (lf 16980549845)) (node (node (lf 103914386186381) (lf 1035935128356700206) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104750433446281242) (lf 9371756731943835041836) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 2056411) (lf 7305757404690416893960) (lf 2056411) (lf 2056411)) (lf 16980517057))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (node (lf 3154452519) (lf 864776900026302492) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779502624) (lf 882803942651101196) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131956697792680) (lf 7305757407988951777294) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 927837191354318991) (lf 3391859) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524477583) (lf 1026930675867746376) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646791) (lf 936836688792412192) (lf 1646791) (lf 1646791)) (node (lf 132507192107185) (lf 1062952877964099632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642887) (lf 107212853674012) (lf 14429642887) (lf 14429642887)) (node (lf 958517) (lf 7379562406379015110684) (lf 958517) (lf 958517)) (node (lf 132505178595473) (lf 129756331696208) (lf 132505178595473) (lf 132505178595473)) (lf 2056315)) (node (node (lf 4228112411) (lf 878307492936286266) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 900818887963639860) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620439) (lf 6493893502061884063756) (lf 8523620439) (lf 8523620439)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 810740301567524904) (lf 3825541129) (lf 3825541129)) (node (lf 7121298999747529801888) (lf 792711603165724686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 7231844337501482516506) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114909770817677) (lf 3441021) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695688745) (lf 6641530511643681980440) (lf 62125695688745) (lf 62125695688745)) (node (lf 876635) (lf 882802291974373424) (lf 876635) (lf 876635)) (node (lf 16174948529) (lf 1062958376327626812) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 878296496611885096) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 6420241643651337650206) (lf 1515671) (lf 1515671)) (node (lf 5704933445) (lf 1062926487000285192) (lf 5704933445) (lf 5704933445)) (lf 2072701)) (node (node (lf 18144022470681) (lf 1135014321366990912) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 135802302988339) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 6936696424625011425292) (lf 15772459235) (lf 15772459235)) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128655344124076) (lf 1080958478233501740) (lf 128655344124076) (lf 128655344124076)) (node (lf 125908377182341) (lf 1112519959374577678) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 1062957274534281242) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 105562780467211) (lf 1812127763) (lf 1812127763)) (node (lf 97318524493969) (lf 711654509474201628) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027432077) (lf 1112496872717058108) (lf 14027432077) (lf 14027432077)) (lf 2056403)) (node (node (lf 981886983818403986) (lf 900827139401121836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 7379508369780556333096) (lf 4362543145) (lf 4362543145)) (node (lf 1108003719927611542) (lf 1062934183581794312) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072813)) (node (node (lf 88521357598865) (lf 1035945575126450262) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697964) (lf 806241099449761800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820260036) (lf 8781496932788888633356) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293467)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 6778363939) (lf 1144046259834699888) (lf 6778363939) (lf 6778363939)) (node (lf 17114325179) (lf 1071955126732570632) (lf 17114325179) (lf 17114325179)) (node (lf 16175128777) (lf 7231844330904412749838) (lf 16175128777) (lf 16175128777))) (node (node (lf 9961593097067773902854) (lf 3457383) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189316623) (lf 1080966174814896186) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 135805524983834) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 7674728328156437577760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910023) (lf 878294296783290396) (lf 1677910023) (lf 1677910023)) (node (lf 434227) (lf 6862999529118679597084) (lf 434227) (lf 434227)) (node (lf 14027448463) (lf 1071964475467087940) (lf 14027448463) (lf 14027448463)) (lf 16443416757)) (node (node (lf 10805813389) (lf 1144021519413788718) (lf 10805813389) (lf 10805813389)) (node (lf 16845873339) (lf 7379562415175108132908) (lf 16845873339) (lf 16845873339)) (node (lf 16980336853) (lf 7305793433487435923464) (lf 16980336853) (lf 16980336853)) (lf 139654890127552))) (node (node (node (lf 4764917767) (lf 3309885) (lf 4764917767) (lf 4764917767)) (node (lf 11745435815) (lf 1134992877669023772) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 891789700019830796) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040960235) (lf 7305793436785970806798) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 11745419407) (lf 1144024266179592264) (lf 11745419407) (lf 11745419407)) (node (lf 14027399365) (lf 129754385874976) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 1062957276010676272) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797321) (lf 878300893987373086) (lf 2214797321) (lf 2214797321)) (node (lf 1098981675520925874) (lf 9298023790048298139676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8855378520966094717072) (lf 1112519963803762768) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523833435)) (node (node (lf 88521357615247) (lf 1026927929907249210) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 1035926878395613236) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523571231) (lf 7674485122781442850828) (lf 8523571231) (lf 8523571231)) (lf 3326217))) (node (node (node (lf 1188972293469052934) (lf 3227975) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11342766217) (lf 92368641196072) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 846775145766289422) (lf 1614019) (lf 1614019)) (node (lf 130307497500845) (lf 8781370839695903424538) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559497) (lf 3441023) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446957) (lf 8412499007516312977432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794253) (lf 936845484885434416) (lf 1794253) (lf 1794253)) (node (lf 1007667) (lf 7674737355146901635140) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 900827139132686376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 6862999530218191224862) (lf 1466519) (lf 1466519)) (node (lf 14295916741) (lf 6936615357632695353352) (lf 14295916741) (lf 14295916741)) (lf 208915598884924)) (node (node (lf 53328528793625) (lf 1026930679290298440) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 806221308240166920) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 1062937482385162252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277077))) (node (node (node (lf 7379454317793767399558) (lf 3162451) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4094042157) (lf 837765197866680366) (lf 4094042157) (lf 4094042157)) (node (lf 8412670172895966150788) (lf 1112477079225761818) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 8781541976481743814682) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 945853788618670227) (lf 13087408224) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751766697) (lf 6641584557038233780252) (lf 106114751766697) (lf 106114751766697)) (node (lf 1941709) (lf 936852088599216188) (lf 1941709) (lf 1941709)) (lf 1728691)) (node (node (lf 18143888236557) (lf 1026927928967725100) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 7084387486198430908456) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 7231844327605877866504) (lf 14295834777) (lf 14295834777)) (lf 139104664527037)) (node (node (lf 106113677893785) (lf 126456924258400) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 846775145363636232) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400242012121219142) (lf 8781532961585907662860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244321))))) (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 864779649745649808) (lf 1035953271707844708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8523358271) (lf 891811141637423112) (lf 8523358271) (lf 8523358271)) (node (lf 15504007367) (lf 8781587004781436207116) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 864790094165835828) (lf 11879686285) (lf 11879686285)) (node (lf 98531217785703672605851654) (lf 846775146571595802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 7231916398394055458848) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704491033) (lf 138551552508028) (lf 5704491033) (lf 5704491033)) (node (lf 132503030833297) (lf 8855193845887406506012) (lf 132503030833297) (lf 132503030833297)) (node (lf 663631) (lf 1071960072789655603) (lf 663631) (lf 663631)) (lf 8121131093)) (node (node (lf 2214830093) (lf 1144021519279570988) (lf 2214830093) (lf 2214830093)) (node (lf 12953526441) (lf 7084333445201925619756) (lf 12953526441) (lf 12953526441)) (node (lf 14362935448) (lf 6936768480020026228744) (lf 14362935448) (lf 14362935448)) (lf 17114816751))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 6778429485) (lf 900803498022076440) (lf 6778429485) (lf 6778429485)) (node (lf 35738356260897) (lf 806229005090111500) (lf 35738356260897) (lf 35738356260897)) (node (lf 15369576617) (lf 6936768483318561112078) (lf 15369576617) (lf 15369576617))) (node (node (lf 96217938927759) (lf 3408241) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585039) (lf 1026926277821235264) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455614661) (lf 1112485875721568288) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856716849) (lf 8781541979780278698016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 900827138327379996) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 810733702887145500) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 129755661099078) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 18144022454287) (lf 107214464090164) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 7896017207143898185774) (lf 35738222026805) (lf 35738222026805)) (node (lf 119860996178076) (lf 1062958372837965832) (lf 119860996178076) (lf 119860996178076)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 900806796556959774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557105825) (lf 135805524869132) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846282987) (lf 1062958373240619022) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773263) (lf 3506553) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403384938639) (lf 138548129792096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712329) (lf 1112519960582537248) (lf 1712329) (lf 1712329)) (node (lf 16175177905) (lf 8781587024572645507120) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 963877533244899358) (lf 10805780631) (lf 10805780631)) (node (lf 417831) (lf 1080949679992864796) (lf 417831) (lf 417831)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 900827140743299136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 1135009369001033786) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12913288357932064948254) (lf 6936669403027247153164) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3293453))) (node (node (node (lf 84122371432583) (lf 3162443) (lf 84122371432583) (lf 84122371432583)) (node (lf 828759099802173576) (lf 783720902826508332) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 936826793187762190) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298240007368015970476) (lf 1062946279417839642) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252850316) (lf 92368640737291) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124835161333678124) (lf 6198817663272125448220) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794243) (lf 129754386006064) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 1071986466840494148) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 1080971124227833896) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 8855337962174994251806) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (lf 16980598973)) (node (node (lf 10625612834976808796184) (lf 1144024269602144328) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 693629112828510216) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676963) (lf 7674638245168773726220) (lf 15906676963) (lf 15906676963)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 1144039662764933220) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 936847137911209992) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 6936669404126758780942) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 1035926880006225972) (lf 15906218125) (lf 15906218125)) (node (lf 8486466157489772093634) (lf 891797393312735258) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507192058031) (lf 8781442900588476366880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1243039678521868306) (lf 878300893584719896) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 7084346957107568115856) (lf 7895981168451274506268) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449731143) (lf 936856486645727300) (lf 7449731143) (lf 7449731143)) (lf 8389566517)) (node (node (lf 88521223397517) (lf 954870335063883822) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 810742497369554988) (lf 1531963) (lf 1531963)) (node (lf 1007707) (lf 1062946278209880072) (lf 1007707) (lf 1007707)) (lf 17114833137))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 1315106070263595042) (lf 783712106733486108) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 35737953509409) (lf 1112485874379390988) (lf 35737953509409) (lf 35737953509409)) (node (lf 1080990369708572840) (lf 1062946278612533262) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 783713206245908614) (lf 3506545) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819243183) (lf 1135012668878323776) (lf 12819243183) (lf 12819243183)) (node (lf 14027399367) (lf 1112496870838009888) (lf 14027399367) (lf 14027399367)) (node (lf 16175194349) (lf 7231970450385677025328) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 1026927927893983260) (lf 14429642899) (lf 14429642899)) (node (lf 4094107701) (lf 8855274910680699322396) (lf 4094107701) (lf 4094107701)) (node (lf 1513271052884099144) (lf 1112519963132674118) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 206716307161204)) (node (node (lf 2214846479) (lf 107214464286772) (lf 2214846479) (lf 2214846479)) (node (lf 33539064504365) (lf 837768493180338228) (lf 33539064504365) (lf 33539064504365)) (node (lf 138552693850268) (lf 1071986462813962248) (lf 138552693850268) (lf 138552693850268)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 1144001176435408926) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 806229005224329230) (lf 12953526449) (lf 12953526449)) (node (lf 132507057873125) (lf 1071986463216615438) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 97316510998665) (lf 3375485) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365801) (lf 131951059992688) (lf 26941189365801) (lf 26941189365801)) (node (lf 647235) (lf 1112492473865175088) (lf 647235) (lf 647235)) (node (lf 1974481) (lf 1062957276815982652) (lf 1974481) (lf 1974481))) (node (node (lf 12416458905) (lf 107212987891742) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 1134992876326813724) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (lf 16846250171)) (node (node (lf 855771900802154638) (lf 1035935129564659776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557187765) (lf 1135039055815180400) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 1062934183850229772) (lf 6913040483) (lf 6913040483)) (lf 3244303))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772115117) (lf 954857688666898476) (lf 15772115117) (lf 15772115117)) (node (lf 1459221260487139394) (lf 129754385727502) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129856929895) (lf 1062952876487704602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 188435) (lf 107214061830190) (lf 188435) (lf 188435)) (node (lf 106114751783085) (lf 7084261378811794538524) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432133) (lf 1071955129416925232) (lf 14027432133) (lf 14027432133)) (node (lf 2023651) (lf 1071986467645800528) (lf 2023651) (lf 2023651))) (node (node (lf 837756402579759250) (lf 878300894926897196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 7379472340983537303592) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 7231817306008113594376) (lf 14430134471) (lf 14430134471)) (lf 16980549869)) (node (node (lf 88521357631641) (lf 1135023667417153620) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 806232303356608520) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676933) (lf 7305757406889440149516) (lf 15906676933) (lf 15906676933)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 1144040762276560998) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 129751499857928) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 1062934183984447502) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828892453732493) (lf 3457381) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304812884109) (lf 864793392700719162) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489704943750) (lf 936847139119169562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 1062952876890357792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 6641611578635998052380) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 7449731087) (lf 129755526389828) (lf 7449731087) (lf 7449731087)) (lf 16980549813)) (node (node (lf 10537361549) (lf 1080971124630487086) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751532957909018) (lf 7084387488397454164012) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794203) (lf 7674692286165279014920) (lf 1794203) (lf 1794203)) (lf 17047716080))) (node (node (node (lf 1543626759) (lf 3195197) (lf 1543626759) (lf 1543626759)) (node (lf 6912548903) (lf 900805697045331996) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238511067168) (lf 1112496869495832588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925227) (lf 7674692289463813898254) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354310790) (lf 3424627) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015240155279) (lf 1035937875122503752) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 936847139521822752) (lf 13490512009) (lf 13490512009)) (node (lf 1974511) (lf 8781496952580097933360) (lf 1974511) (lf 1974511))) (node (node (lf 7895918115861830975622) (lf 1135014318951071772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 7822284264148849655836) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178546321) (lf 135805525426256) (lf 132505178546321) (lf 132505178546321)) (lf 8523849851)) (node (node (lf 2080563215) (lf 900827140340645946) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860061) (lf 8855337974269622157364) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510272543) (lf 6936615359831718608908) (lf 6510272543) (lf 6510272543)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 837761899331797032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 806241099852414990) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 7305631313796454940698) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559501) (lf 3539325) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446959) (lf 8855139800492854706200) (lf 62126769446959) (lf 62126769446959)) (node (lf 12175328519692063621130) (lf 1112496871911751728) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007733) (lf 1062963873885847612) (lf 1007733) (lf 1007733))) (node (node (lf 17044376608787) (lf 878300894658461736) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023609) (lf 6641602572536254922782) (lf 2023609) (lf 2023609)) (node (lf 7852433477) (lf 8781280757807751200776) (lf 7852433477) (lf 7852433477)) (lf 208915598884980)) (node (node (lf 35736342749213) (lf 954873085252239432) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 135803645329459) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789603) (lf 7231844329804901122060) (lf 15369789603) (lf 15369789603)) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 3260753) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344107682) (lf 94567664648236) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670172896167502018) (lf 720660606197432346) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856897071) (lf 8781532969282489057306) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 107215269789760) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849705) (lf 8855148809891132719132) (lf 132503030849705) (lf 132503030849705)) (node (lf 1679557) (lf 891816085010481203) (lf 1679557) (lf 1679557)) (lf 2056371)) (node (node (lf 981886983952621714) (lf 954870334929666092) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 8855247895680004816936) (lf 4362543129) (lf 4362543129)) (node (lf 14430150857) (lf 8781343808202534502408) (lf 14430150857) (lf 14430150857)) (lf 16980484285)) (node (node (lf 106113677910169) (lf 1135024766928781398) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 792708309194244104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455)) (lf 3326235)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 6778429475) (lf 138551552344184) (lf 6778429475) (lf 6778429475)) (node (lf 12819226783) (lf 1071931486091722760) (lf 12819226783) (lf 12819226783)) (node (lf 16175128745) (lf 7305631307199385174030) (lf 16175128745) (lf 16175128745))) (node (node (lf 9961593105863866925062) (lf 3539303) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 1135009370343440442) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120453641) (lf 1071941381091909658) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 1062957274936934432) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080563219) (lf 878297595318222876) (lf 2080563219) (lf 2080563219)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 16040714439) (lf 1112519962998456388) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 12684894365) (lf 878304193998700596) (lf 12684894365) (lf 12684894365)) (node (lf 12819325083) (lf 864785692898099244) (lf 12819325083) (lf 12819325083)) (node (lf 14698586269) (lf 7674728314962298044424) (lf 14698586269) (lf 14698586269)) (lf 17047617728))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 11342766215) (lf 1144000076923781148) (lf 11342766215) (lf 11342766215)) (node (lf 12953575601) (lf 1112497969007476748) (lf 12953575601) (lf 12953575601)) (node (lf 15906726115) (lf 7674728318260832927758) (lf 15906726115) (lf 15906726115))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040452263) (lf 117657408634966) (lf 16040452263) (lf 16040452263)) (node (lf 114912455598217) (lf 129753110470688) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194289) (lf 8781532981377116962864) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825475609) (lf 878304192522305566) (lf 3825475609) (lf 3825475609)) (node (lf 134152768102578) (lf 8855337961075482624028) (lf 134152768102578) (lf 134152768102578)) (node (lf 1080978823360118928) (lf 130857722298419) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 1035935129162006586) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 1080962874669400116) (lf 68723839311917) (lf 68723839311917)) (node (lf 8523538463) (lf 1062927586780364812) (lf 8523538463) (lf 8523538463)) (lf 3178765))) (node (node (node (lf 1188989885655097350) (lf 3342663) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 101716705222793) (lf 1026913083681701928) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 882803942785318926) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 6936768489915630878746) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844690577) (lf 3539327) (lf 114910844690577) (lf 114910844690577)) (node (lf 62126769446953) (lf 8855247886883911794712) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925325) (lf 936847140595564592) (lf 1925325) (lf 1925325)) (node (lf 811059) (lf 1062958376864497732) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 954870334661230632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 7084360459103108497438) (lf 1564839) (lf 1564839)) (node (lf 1745093) (lf 7231763262812585050120) (lf 1745093) (lf 1745093)) (lf 1711436586065756220)) (node (node (lf 53330676293663) (lf 1035937878545055816) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 1112466082901360648) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 8781370831999322030092) (lf 1876069) (lf 1876069)) (lf 3293461))) (node (node (node (lf 7379454317793767399556) (lf 3227987) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288702989) (lf 864786795630952494) (lf 3288702989) (lf 3288702989)) (node (lf 1630279) (lf 792718200235491354) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 1062963871604146202) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1946361875) (lf 125357412974692) (lf 1946361875) (lf 1946361875)) (node (lf 97318390276241) (lf 6862945485923151052828) (lf 97318390276241) (lf 97318390276241)) (node (lf 1679501) (lf 936852084572684348) (lf 1679501) (lf 1679501)) (lf 9224480056518695862450)) (node (node (lf 33537319477275) (lf 1035935128222482476) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 8855274917277769089064) (lf 8120639513) (lf 8120639513)) (node (lf 14363033800) (lf 7305631303900850290696) (lf 14363033800) (lf 14363033800)) (lf 16980549821)) (node (node (lf 106113677893777) (lf 131954482479200) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 846751504722788360) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 7674737324360576057356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277089))))) (node (node (node (node (node (lf 286739) (lf 3260709) (lf 286739) (lf 286739)) (node (lf 864779649745617040) (lf 1080989267981631588) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341791) (lf 891787500996575240) (lf 4228341791) (lf 4228341791)) (node (lf 15504007335) (lf 1071986463082397708) (lf 15504007335) (lf 15504007335))) (node (node (lf 147336437276682) (lf 3211615) (lf 147336437276682) (lf 147336437276682)) (node (lf 15906250925) (lf 900818891184865332) (lf 15906250925) (lf 15906250925)) (node (lf 98531217821735768159698950) (lf 1112492472388780058) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567638062) (lf 7305703374689027883040) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704687641) (lf 139651064135806) (lf 5704687641) (lf 5704687641)) (node (lf 106114751733905) (lf 6641602571436743295004) (lf 106114751733905) (lf 106114751733905)) (node (lf 7449747535) (lf 1071960077420576828) (lf 7449747535) (lf 7449747535)) (lf 8121131061)) (node (node (lf 4093911069) (lf 878300895061114926) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 6862999537914772619308) (lf 12953526425) (lf 12953526425)) (node (lf 14228717720) (lf 7231916385199915925512) (lf 14228717720) (lf 14228717720)) (lf 17114816703))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 1315079681447624738) (lf 711654512695427100) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 35738356162593) (lf 806232303625043980) (lf 35738356162593) (lf 35738356162593)) (node (lf 16174882985) (lf 7231916388498450808846) (lf 16174882985) (lf 16174882985))) (node (node (lf 113810124972175) (lf 3441009) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142112670088899641358) (lf 1035933477075992640) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13490512069) (lf 846764694902824992) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713616) (lf 1062963872006799392) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10268893319) (lf 954870333855924252) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 9297969746852769595420) (lf 1466531) (lf 1466531)) (node (lf 62127843434569) (lf 135805525344326) (lf 62127843434569) (lf 62127843434569)) (lf 2089207)) (node (node (lf 2214846491) (lf 1026927929504596020) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026797) (lf 810743596881182766) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553096568988) (lf 8781541966586139164680) (lf 138553096568988) (lf 138553096568988)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 963857191340261406) (lf 1384489) (lf 1384489)) (node (lf 12953559217) (lf 1071933684510515212) (lf 12953559217) (lf 12953559217)) (node (lf 1958123) (lf 8781541969884674048014) (lf 1958123) (lf 1958123))) (node (node (lf 114909770817679) (lf 3539321) (lf 114909770817679) (lf 114909770817679)) (node (lf 131404458745999) (lf 139647641436256) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399305) (lf 846773490995847216) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 1071986465498316848) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893321) (lf 107212987695134) (lf 10268893321) (lf 10268893321)) (node (lf 417815) (lf 1144000075715575836) (lf 417815) (lf 417815)) (node (lf 102157552558725185994768402) (lf 5903588682303826657288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114816747)) (node (node (lf 720663361889681550) (lf 954870336271843392) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 95509714830349899919687724) (lf 1080966173204283450) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12913288354633530064926) (lf 7231817308207136849932) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468579) (lf 810742500590780460) (lf 11745468579) (lf 11745468579)) (node (lf 11953940565910847266882) (lf 936847138313863182) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298226494919463764140) (lf 7231970438291049119770) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638256168252850312) (lf 92368640958504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124835161333678120) (lf 6346391615862070296604) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1925315) (lf 129754184212528) (lf 1925315) (lf 1925315)) (node (lf 2007251) (lf 1062963874556936262) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 107213658980392) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023575) (lf 1080950779504492574) (lf 2023575) (lf 2023575)) (node (lf 5839151175) (lf 5903651732698609958920) (lf 5839151175) (lf 5839151175)) (lf 16980599021)) (node (node (lf 10625756950164884652056) (lf 116561319559252) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472861) (lf 806229004821676040) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789637) (lf 1062946278478315532) (lf 15369789637) (lf 15369789637)) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 811043) (lf 1080990367493259366) (lf 811043) (lf 811043)) (node (lf 12953575611) (lf 1112503466297262088) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 7231817309306648477710) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 1080962876280012852) (lf 103915728511117) (lf 103915728511117)) (node (lf 7896134315035445444742) (lf 891811142845382682) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735727) (lf 7231970441589584003104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039680132481042) (lf 878307490654584856) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 8855301943827497320616) (lf 774704904257503260) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5302181903) (lf 1112503470323793988) (lf 5302181903) (lf 5302181903)) (lf 7852564565)) (node (node (lf 103914654638235) (lf 963877534318641198) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751533025091634) (lf 810742498980167724) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 745499) (lf 8781442887394336833544) (lf 745499) (lf 745499)) (lf 17114833089))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1543577607) (lf 1543577607)) (node (lf 1315106070263595048) (lf 810733704497758236) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 11806208975238779568176) (lf 846775145632071692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 126459139653800) (lf 8781442890692871716878) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 927828394321764486) (lf 3539313) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702671) (lf 1144019868133081152) (lf 11879702671) (lf 11879702671)) (node (lf 14027399367) (lf 891800691847618592) (lf 14027399367) (lf 14027399367)) (node (lf 16175194349) (lf 7305757426680649449520) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 1035935127148740636) (lf 10671546503) (lf 10671546503)) (node (lf 466997) (lf 837755300651417628) (lf 466997) (lf 466997)) (node (lf 1513271053890756686) (lf 129756331376691) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1693419988264583224)) (node (node (lf 2080595991) (lf 1135014320561684532) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 837768494790950964) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305367) (lf 5682236762817187397644) (lf 6510305367) (lf 6510305367)) (lf 3490055))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (node (lf 3825606697) (lf 774711504548495400) (lf 3825606697) (lf 3825606697)) (node (lf 12953526433) (lf 806232303759261710) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091627) (lf 6493974574551758274586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695688749) (lf 1135039057157390448) (lf 62125695688749) (lf 62125695688749)) (node (lf 745551) (lf 882802288551682096) (lf 745551) (lf 745551)) (node (lf 1974449) (lf 8781532987974186729532) (lf 1974449) (lf 1974449))) (node (node (lf 12416393353) (lf 1135014319085289502) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 756691605259616286) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846119099)) (node (node (lf 855771350710796430) (lf 1080971125838446656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187757) (lf 135800021213210) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 3260687))) (node (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266259734690) (lf 94567664451628) (lf 102266259734690) (lf 102266259734690)) (node (lf 125908377215173) (lf 129751902511118) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826572574827) (lf 7305793443383040573466) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221203) (lf 107214464483380) (lf 221203) (lf 221203)) (node (lf 97318524526737) (lf 7379409283991684235292) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712333) (lf 1112519961656279088) (lf 1712333) (lf 1712333)) (lf 2023603)) (node (node (lf 981871590655615122) (lf 878304193461829676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 6862999535715749363752) (lf 3825639449) (lf 3825639449)) (node (lf 14430134423) (lf 7305604282303086018568) (lf 14430134423) (lf 14430134423)) (lf 2072821)) (node (node (lf 88521357631633) (lf 117660831187030) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905906333) (lf 1112477078017802248) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 7674692288364302270476) (lf 16443547845) (lf 16443547845)) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 3020234787) (lf 131954482544752) (lf 3020234787) (lf 3020234787)) (node (lf 12819325103) (lf 135805524836360) (lf 12819325103) (lf 12819325103)) (node (lf 15504023753) (lf 8781343811501069385742) (lf 15504023753) (lf 15504023753))) (node (node (lf 918828892453707908) (lf 3359079) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877965025420) (lf 102264245846074) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1646665) (lf 1112503467505221658) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 8781496943784004911136) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910035) (lf 107212585238552) (lf 1677910035) (lf 1677910035)) (node (lf 8855301943827363070096) (lf 7084333436405832597532) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14027448519) (lf 135805525327940) (lf 14027448519) (lf 14027448519)) (lf 16443547861)) (node (node (lf 12684861595) (lf 107214061633582) (lf 12684861595) (lf 12684861595)) (node (lf 12819341499) (lf 837764095133827116) (lf 12819341499) (lf 12819341499)) (node (lf 14698569883) (lf 1062952875279745032) (lf 14698569883) (lf 14698569883)) (lf 139654890127552))) (node (node (node (lf 2617368583) (lf 3244349) (lf 2617368583) (lf 2617368583)) (node (lf 6912598055) (lf 85771571429404) (lf 6912598055) (lf 6912598055)) (node (lf 11806208974138999439392) (lf 891789696731340812) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7449960547) (lf 1062952875682398222) (lf 7449960547) (lf 7449960547))) (node (node (lf 79724190736521) (lf 3539315) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458762415) (lf 1080973871396290632) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512009) (lf 1112503467907874848) (lf 13490512009) (lf 13490512009)) (node (lf 16175194321) (lf 7305793455477668479024) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 103366442524850) (lf 864776896805077020) (lf 103366442524850) (lf 103366442524850)) (node (lf 1080978823360118984) (lf 1071971067906097203) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389615675)) (node (node (lf 4228112399) (lf 954870335869190202) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977645) (lf 1080962874132398132) (lf 35738221977645) (lf 35738221977645)) (node (lf 8523620383) (lf 7231763265011608305676) (lf 8523620383) (lf 8523620383)) (lf 3260681))) (node (node (node (lf 22541666164743) (lf 3162439) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318121824393) (lf 864783497096069160) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 1112485874513608718) (lf 581699) (lf 581699)) (node (lf 139104396091565) (lf 7674566195271317061658) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773257) (lf 3359103) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605737) (lf 711652312061558808) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695949) (lf 891811144321777712) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 8781587031169715273788) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 878304193193394216) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 7379472335485979164702) (lf 1564851) (lf 1564851)) (node (lf 1745107) (lf 5903597689503081414664) (lf 1745107) (lf 1745107)) (lf 1711436586065756220)) (node (node (lf 53328528793629) (lf 963880284506996808) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 16577822771) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 7305631306099873546252) (lf 15772475619) (lf 15772475619)) (lf 3195157))) (node (node (node (lf 7379454313395251101828) (lf 3293521) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344124066) (lf 1144008873016803372) (lf 128655344124066) (lf 128655344124066)) (node (lf 7822338331541218279556) (lf 806232304564568090) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574767) (lf 7674737332057157451802) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 109964250185800) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783057) (lf 711654511084814364) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480325) (lf 891816092325429308) (lf 15906480325) (lf 15906480325)) (lf 1859795)) (node (node (lf 1286173) (lf 963877534184423468) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 810740299956912168) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 6493974564656153624584) (lf 14430150809) (lf 14430150809)) (lf 2072765)) (node (node (lf 106113677910161) (lf 1144031966183538774) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 1112485874110955528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029808365639) (lf 7674728317161321299980) (lf 61029808365639) (lf 61029808365639)) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 3557138473) (lf 711652313672171544) (lf 3557138473) (lf 3557138473)) (node (lf 17114325167) (lf 1112519958971924488) (lf 17114325167) (lf 17114325167)) (node (lf 15503794345) (lf 7674566188674247294990) (lf 15503794345) (lf 15503794345))) (node (node (lf 9961593105864873598986) (lf 3162479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123601455) (lf 900825488254632000) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 1071955127940530202) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762097385646) (lf 8781532972581023940640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838725143) (lf 878300893853155356) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 7379508363183486566428) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 936857586157355078) (lf 13893165199) (lf 13893165199)) (lf 991351)) (node (node (lf 12684861581) (lf 878307492533633076) (lf 12684861581) (lf 12684861581)) (node (lf 16845856923) (lf 9298023798844391161900) (lf 16845856923) (lf 16845856923)) (node (lf 16980336797) (lf 1062957273326321672) (lf 16980336797) (lf 16980336797)) (lf 16913400000))) (node (node (node (lf 79187223900077411688054791) (lf 3375425) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503532199) (lf 774706006990356510) (lf 15503532199) (lf 15503532199)) (node (lf 12953575585) (lf 936847138179645452) (lf 12953575585) (lf 12953575585)) (node (lf 16846266603) (lf 1062957273728974862) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3424633) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819226767) (lf 1144031962760986710) (lf 12819226767) (lf 12819226767)) (node (lf 1646789) (lf 135805525032992) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 7674737344151785357360) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410057) (lf 878307491057238046) (lf 3825410057) (lf 3825410057)) (node (lf 134153036538034) (lf 9371846795140289593372) (lf 134153036538034) (lf 134153036538034)) (node (lf 1080978823360086160) (lf 130857722863726) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8255266875)) (node (node (lf 105014166282383) (lf 1080971125435793466) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 9298239976024551850036) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932333449294) (lf 8781289767206029213708) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3195149))) (node (node (node (lf 1188989886728839174) (lf 3375433) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12416589993) (lf 1035920282936459304) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 1112496869630050318) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167116) (lf 7231916395095520575514) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6493974569610265067656) (lf 107212585435160) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11215908654132681343016) (lf 810731503863889944) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695939) (lf 936845487502917680) (lf 1695939) (lf 1695939)) (node (lf 111830139851395718072385586) (lf 8781541999571487998020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 107213658783784) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 7379508364282998194206) (lf 1564823) (lf 1564823)) (node (lf 2007253) (lf 7305550239107557474312) (lf 2007253) (lf 2007253)) (lf 208915598835772)) (node (node (lf 53328528777241) (lf 1080973874818842696) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 639585917299965960) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806341) (lf 6936768482219049484300) (lf 6778806341) (lf 6778806341)) (lf 3227927))) (node (node (node (lf 106507) (lf 3342675) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 95667176079406) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687899719) (lf 806241100657721370) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324271) (lf 8781587012478017601562) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704458259) (lf 126456924602470) (lf 5704458259) (lf 5704458259)) (node (lf 132503030833321) (lf 7084306414808068325404) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906480269) (lf 1112503469786923068) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 1946378253) (lf 1080971124496269356) (lf 1946378253) (lf 1946378253)) (node (lf 12953526453) (lf 837761897721184296) (lf 12953526453) (lf 12953526453)) (node (lf 117661972889752) (lf 7674566185375712411656) (lf 117661972889752) (lf 117661972889752)) (lf 16980484285)) (node (node (lf 106113677861009) (lf 13087211616) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 882803942382665736) (lf 4362592315) (lf 4362592315)) (node (lf 13208400238163494748198) (lf 1062958373106401292) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326241))))) (node (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 864779649611399312) (lf 125357412778084) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8523341883) (lf 1112497968739041288) (lf 8523341883) (lf 8523341883)) (node (lf 16040911047) (lf 5903651735997144842254) (lf 16040911047) (lf 16040911047))) (node (node (lf 147337511018506) (lf 3318163) (lf 147337511018506) (lf 147337511018506)) (node (lf 12684992653) (lf 98965710962740) (lf 12684992653) (lf 12684992653)) (node (lf 127008023060679) (lf 882803943590625306) (lf 127008023060679) (lf 127008023060679)) (node (lf 110621361578709332299202606) (lf 7674638256163890004000) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704687645) (lf 878288798956634136) (lf 5704687645) (lf 5704687645)) (node (lf 132503030800529) (lf 7084324429206577840156) (lf 132503030800529) (lf 132503030800529)) (node (lf 5436465167) (lf 891820490371940420) (lf 5436465167) (lf 5436465167)) (lf 8389566565)) (node (node (lf 33537319477261) (lf 878304193596047406) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 7084360466799689891884) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (lf 17114718399))) (node (node (node (lf 107761535877253) (lf 3506487) (lf 107761535877253) (lf 107761535877253)) (node (lf 1315106069726691362) (lf 756690508969213980) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 35738222010417) (lf 1112477078286237708) (lf 35738222010417) (lf 35738222010417)) (node (lf 131956832239816) (lf 7305703364793423233038) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 113811198713999) (lf 3457393) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142328850567662002214) (lf 1080969473349779520) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512069) (lf 882793492458659872) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713584) (lf 8781587015776552484896) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 62128917192777) (lf 1071965570347876403) (lf 62128917192777) (lf 62128917192777)) (lf 2023655)) (node (node (lf 18144022421519) (lf 1035935128759353396) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 9371756733043346669614) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553096503452) (lf 1062963870396186632) (lf 138553096503452) (lf 138553096503452)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 3288670247) (lf 86871083057182) (lf 3288670247) (lf 3288670247)) (node (lf 12953559201) (lf 1071955127001006092) (lf 12953559201) (lf 12953559201)) (node (lf 1925347) (lf 1062963870798839822) (lf 1925347) (lf 1925347))) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 1080989264559079524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399305) (lf 846775148047990832) (lf 14027399305) (lf 14027399305)) (node (lf 16175177905) (lf 7305793462074738245692) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715631349897) (lf 1026927928028200990) (lf 101715631349897) (lf 101715631349897)) (node (lf 516135) (lf 8855473069064303984668) (lf 516135) (lf 516135)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (lf 17114816731)) (node (node (lf 855771900802187414) (lf 107215269396544) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714816837451367415836) (lf 1135012667535917120) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510223393) (lf 7305604284502109274124) (lf 6510223393) (lf 6510223393)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3260747) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550791341) (lf 864785696119324716) (lf 12550791341) (lf 12550791341)) (node (lf 1459212463588810818) (lf 1112503466699915278) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9298240007367613317292) (lf 7305757414586021543962) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7674638256168252833928) (lf 107213659177000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333661736) (lf 6420178592157042720796) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1925339) (lf 135805525164080) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 8781587036667273412678) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 1135014319756378152) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361316282518) (lf 6641602578033813061672) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839052823) (lf 6493947543058389352456) (lf 5839052823) (lf 5839052823)) (lf 139105067180221)) (node (node (lf 10625756967207516225564) (lf 1080980471888609364) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103915996946589) (lf 1112473779482869768) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681093) (lf 8781442889593360089100) (lf 130307497681093) (lf 130307497681093)) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 126456924405862) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 129751499300872) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 7305604285601620901902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918820095555379332) (lf 3514795) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304812916909) (lf 1135006071808557108) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486430125394151096454) (lf 1112497969947000858) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485287) (lf 7305757417884556427296) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1243039680132513810) (lf 900827138058944536) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8855234388183685070992) (lf 8855211860285916020764) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 909391) (lf 129755525972019) (lf 909391) (lf 909391)) (lf 16980549861)) (node (node (lf 10805813403) (lf 107214061436974) (lf 10805813403) (lf 10805813403)) (node (lf 94905178124558541550665754) (lf 9297969755648862617644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794259) (lf 7231970428395444469768) (lf 1794259) (lf 1794259)) (lf 17114734785))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 837755302262030364) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568160) (lf 1112492471449255948) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131956832010408) (lf 7231970431693979353102) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 927837190414786694) (lf 3359091) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040468655) (lf 109960827240520) (lf 16040468655) (lf 16040468655)) (node (lf 114912455614601) (lf 1112497970349654048) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107217) (lf 7674692308155511570480) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429708439) (lf 1080971123422527516) (lf 14429708439) (lf 14429708439)) (node (lf 499765) (lf 9297996768450533867548) (lf 499765) (lf 499765)) (node (lf 1513271053890756680) (lf 129756332187728) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 206716307161144)) (node (node (lf 2080595983) (lf 1144021519816441908) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 864790090944610356) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305311) (lf 5903597691702104670220) (lf 6510305311) (lf 6510305311)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 3288670217) (lf 783718703803252776) (lf 3288670217) (lf 3288670217)) (node (lf 12953460897) (lf 1112477078420455438) (lf 12953460897) (lf 12953460897)) (node (lf 130307900350637) (lf 6936696432321592819738) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 97317584773261) (lf 3416479) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 6346382606463792283672) (lf 35737416622121) (lf 35737416622121)) (node (lf 647179) (lf 882803945067020336) (lf 647179) (lf 647179)) (node (lf 16174948529) (lf 7674737350748855124028) (lf 16174948529) (lf 16174948529))) (node (node (lf 828750302635278472) (lf 1144021518340046878) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 8855193846986918133790) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 1318945) (lf 107215269593152) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 135801497608240) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779)) (lf 3293455))) (node (node (node (lf 110512261177481) (lf 3211601) (lf 110512261177481) (lf 110512261177481)) (node (lf 128654538801314) (lf 1035922481959714860) (lf 128654538801314) (lf 128654538801314)) (node (lf 125907571875973) (lf 135805524885518) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929839) (lf 7674728324857902694426) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 679955) (lf 107214867136570) (lf 679955) (lf 679955)) (node (lf 106114751783081) (lf 7895918118056491204636) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906513101) (lf 882808893070671932) (lf 15906513101) (lf 15906513101)) (lf 2056419)) (node (node (lf 981886983952629915) (lf 878307491996762156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 7084360464600666636328) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 7674539163777948139528) (lf 14430036119) (lf 14430036119)) (lf 16980549821)) (node (node (lf 106113677910173) (lf 1026938375871692886) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 792708304630841352) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 1062952875548180492) (lf 134706081079493) (lf 134706081079493)) (lf 3277083)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 6778331171) (lf 1135039060579942512) (lf 6778331171) (lf 6778331171)) (node (lf 12819325087) (lf 1071931485487259656) (lf 12819325087) (lf 12819325087)) (node (lf 15504023721) (lf 6493974567954688507918) (lf 15504023721) (lf 15504023721))) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1035930178541109306) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 129754385825818) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 7305793446681575456800) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 7379481341585722294300) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1071964470836232243) (lf 16040730831) (lf 16040730831)) (lf 16443547829)) (node (node (lf 103914654638221) (lf 1135014320159031342) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107355) (lf 9297996777246626889772) (lf 12685107355) (lf 12685107355)) (node (lf 16846119067) (lf 8781496930589865377800) (lf 16846119067) (lf 16846119067)) (lf 17047716032))) (node (node (node (lf 4764852231) (lf 3277117) (lf 4764852231) (lf 4764852231)) (node (lf 11342766243) (lf 1080949682140479516) (lf 11342766243) (lf 11342766243)) (node (lf 12953575613) (lf 891811141905858572) (lf 12953575613) (lf 12953575613)) (node (lf 8255299691) (lf 8781496933888400261134) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417992845) (lf 3252619) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221903) (lf 109960827437128) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399365) (lf 129753109913632) (lf 14027399365) (lf 14027399365)) (node (lf 16175194289) (lf 7674728336952530599984) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797335) (lf 878297595452440606) (lf 2214797335) (lf 2214797335)) (node (lf 1098981675520925874) (lf 8412580074508629049372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 941365585509941392) (lf 1071971072536854608) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833451)) (node (node (lf 88521357615255) (lf 107214866743354) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 1135006070466150452) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107619359) (lf 7305550241306580729868) (lf 6107619359) (lf 6107619359)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 900812294115098664) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 846754799298174990) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 1062937483324686362) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114909770817673) (lf 3383707) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695672361) (lf 6641602569237720039448) (lf 62125695672361) (lf 62125695672361)) (node (lf 1679555) (lf 1112497971423395888) (lf 1679555) (lf 1679555)) (node (lf 1007715) (lf 1071986466303623228) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 878307491728326696) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466535) (lf 8855211861385427648542) (lf 1466535) (lf 1466535)) (node (lf 14295916741) (lf 6493893499862860808200) (lf 14295916741) (lf 14295916741)) (lf 1711436586065756220)) (node (node (lf 35736342749209) (lf 109964249792584) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 135805658841139) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 7674566187574735667212) (lf 15504007331) (lf 15504007331)) (lf 3227925))) (node (node (node (lf 7379454317793297612932) (lf 3342673) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 810743600102408238) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 720660610760835098) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856700463) (lf 1062958374045925402) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161240211) (lf 117660831580246) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 9371657643955939688476) (lf 132503030849681) (lf 132503030849681)) (node (lf 13758931085) (lf 936852081955274803) (lf 13758931085) (lf 13758931085)) (lf 1859763)) (node (node (lf 2214830107) (lf 107213927219244) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 9297969753449839362088) (lf 3825541145) (lf 3825541145)) (node (lf 14430052505) (lf 6936696422425988169736) (lf 14430052505) (lf 14430052505)) (lf 16980549869)) (node (node (lf 88521223381137) (lf 125357412614240) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298010295745849426076) (lf 846751500763291656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029808136231) (lf 1062957273594757132) (lf 61029808136231) (lf 61029808136231)) (lf 3211553)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778363945) (lf 756688309945958424) (lf 6778363945) (lf 6778363945)) (node (lf 17114325151) (lf 806222408020246540) (lf 17114325151) (lf 17114325151)) (node (lf 16175112393) (lf 1062937482519379982) (lf 16175112393) (lf 16175112393))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060943) (lf 963875883037933632) (lf 61026184060943) (lf 61026184060943)) (node (lf 1477220814650114056) (lf 792721498770374688) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9372022478413690945710) (lf 7674737335355692335136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517438318590189256710) (lf 878304192388087836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417811) (lf 810733701276532764) (lf 417811) (lf 417811)) (node (lf 16040714383) (lf 936857582130823238) (lf 16040714383) (lf 16040714383)) (lf 1040503)) (node (node (lf 846764701413228684) (lf 900827139937992756) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9224227824150620029082) (lf 8855337969871575646252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980287645) (lf 8781532959386884407304) (lf 16980287645) (lf 16980287645)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 11745419427) (lf 783713206245113886) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 1112503466565697548) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941739) (lf 8781532962685419290638) (lf 1941739) (lf 1941739))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583343) (lf 131951059927136) (lf 16040583343) (lf 16040583343)) (node (lf 13490495625) (lf 1071944679626792992) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 1062958375522320432) (lf 1974509) (lf 1974509))) (node (node (lf 10330428900450345598984) (lf 900827138461597726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466995) (lf 963856088607408156) (lf 466995) (lf 466995)) (node (lf 1080978823225868432) (lf 135805659873390) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 107214866939962) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 864793389479493690) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913153246644708950046) (lf 5903651734897633214476) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3244301))) (node (node (node (lf 9740205152083657170950) (lf 3457353) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 1080956279210246184) (lf 11879653513) (lf 11879653513)) (node (lf 1859779) (lf 891811142040076302) (lf 1859779) (lf 1859779)) (node (lf 9298240007368016167084) (lf 7305703371390492999706) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674566190327676371080) (lf 107212853870620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 91882494649641645491191848) (lf 837753101628162072) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1794255) (lf 1112503468981616688) (lf 1794255) (lf 1794255)) (node (lf 2023669) (lf 1062963874422718532) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 810734802398773278) (lf 2023615) (lf 2023615)) (node (lf 16443416773) (lf 7674485120582419595272) (lf 16443416773) (lf 16443416773)) (lf 16980599021)) (node (node (lf 53330676293661) (lf 109964249989192) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 806222407751811080) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 7231916387398939181068) (lf 7852564549) (lf 7852564549)) (lf 3375385))) (node (node (node (lf 122891) (lf 3424599) (lf 122891) (lf 122891)) (node (lf 4094009357) (lf 1080959577745129518) (lf 4094009357) (lf 4094009357)) (node (lf 98531217821735768226848834) (lf 1112485875318915098) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438291503) (lf 1071986464021921818) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704491027) (lf 131954482741360) (lf 5704491027) (lf 5704491027)) (node (lf 106114751766673) (lf 7379454319987958022172) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 129754990010428) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 4093878299) (lf 107213927415852) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 9298239969427482083368) (lf 12416622761) (lf 12416622761)) (node (lf 14363033752) (lf 1062937482116726792) (lf 14363033752) (lf 14363033752)) (lf 2089087)) (node (node (lf 725166411895472272) (lf 138551552344160) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4362592303) (lf 1112496869227397128) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012120989734) (lf 8781541968785162420236) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p42222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425a7e5c04306cd3d4e27d8fca902713cc0678f52854f0d2441188bf10260a9a84bc4fb03324256010808ea117125c845852a8f7320ec3dc5093a1164222848c4f31ea5423e09a857ca11b063c5b7508b90de1ef40425089893614aa843c29704dd42160a4807b84be01e603c800b00f5420e32282af04dd3c6e1a486dd1e362082840c4950b0941fe02482c3015d41f60df8366a0f7163c37d4f039e063f727ffc5091ffd41e62648072a0ef09841b35075865e043a414c349108e20a2839c059092a41c609a85848fd723243f5506f870611427fcc6471ff141b61b38049057202ca7a0c5850c623d04313506b8c6218bc2e78610a0d307ec3ce4f8d88b213cc26080231f19419e22c84eb08e941963d887bd91921ef2831c45d09d141862a78584a0bf04e402d505d86463c0a82dc013015941667a282e2a0af0af41b350558f0e0b1434d504d882241340e55053a05a053a1cfc323082e0e7a828c2c11e01413e191839ea09b0d44228504b8fd2042c46387d2a09310a417150478c921bea822c26b09d13f962848fe4912f22fc44b50438c8a09c2820c5470df540fe0468a48916322c436e500785821914803503d85823f5281dd0230df53f6e1608fdaa0730a5c17150378a9e16a281ac7b10fab23243ea5033826a0812818c4c30a7940be365902b89d640aa816c35d08a11ece3d988b7103140ae25b8534a0530e2c1e14f798d963de2813c6b50a69409608787d7916e1f5a445c8bd111521fe45f887ea047117c32384e8a043192480e501f8426007a80ec6470df5406e3658534a0331fa446387f4a02f00fc05a80ae9fbb0b047ee5015807e008405a8074a027064c808c5930b4d403e43b87fd90761ff2806c64109d1402e35987928c83190c32086faa01310a40f3500784ea005405950059f7e1e72801c459004612fc23b5001802a09d27ffc5030a1e3b9a7fec0ed02113fee1c582729ff3084c13a4ff7898e14f27fac45f0df53fce19783c89fdf062c7f7808e906723244194ff1870a11427f7c4d902d93fb600a8fce9fd700340b84fe989ce09d27f3c4ed0a753f962818ee509fe143c7748fe38d72227e2768f78906f227c41b47c590761f127c9c55b0b45133e26784cd1f253f8635987830d351fee44f87fa9fbf191414a82709fbb191434d4fdb8c8a09d400e84e89fb31acc3cd4fd78c8a13a27eac0b1016600fc0734fd3807e02d40564fd1807e02f40564fcf8c8a09d27e6c4fb016e3f2e0cc808e9f93066c1034fc781863f1615b80ae9f870e5c0b747ef82f23ebc0768f8a8edf227c3f747638ec61dbc37d4fc18d661e727dfc43d089a0d9a7dec327064a007a7ddc24f04493ee630384a7091d3ede3ce868d0f2d3ed616080ae903b221c40e4fb3801a3ec627e80949e7b13e479e4faf80fa060c0424fad837606f41b34eed84663bb27d5c4f701290ce6190838106713ea635c853a9f4f016c3e3c7c7118e1eba7d2c351069a0732435c86b09a53e8e425886e9f43021c7cfc5291f3b1f1441d88769f3722dc3d9438f863605541c74f9986360e3a7cbc351069a070a46ac8d711a93e562c681af02b53e4e076815a9f233e140434f8f8f92212e464884a9f1b156c23a4f8b82b63e2678687ba9f0f02142338f858f8a20ec4294f8386c2070a7c0c859116e1f2a7bfc52d1106231c4364f7d8e423bb2422c845108e234a415c8d710553dee2f186fa9ef3130c29a4f77829201ca7bac14904013dce2aa86fa9ee315542d14f6f883a1a627b6c71306753dae6ea8dd3092e375a7b2c3790e3a3d92406c80d04a53da642088bd917e22f27b3c7a711850cf6190833c9ecb094c396880d901a22a446041c986420df419c41c5838a0d740e44f6183ca1ef446487f68f531ea442248af9ec204fa3f1c8bf0fc5226645488988f571eac45786dc903f1eac40f83489ec72104405c8bf1015225646b88949ec31f8c45f8840914f22a445347e586ee094c09f880d11521f927afc71706753d762648f5b829201da3f3c49718051e9e3d387e69eb30c8c39287490df52de639085cb16f10cde190833686770c8419d4f578e6a0e3618d838c9eab132403a4b7988fa17f23ecc89f0fb12dbe2c9816c866b0c8419a4afd95fa2dbc1d68b789ea706647a8c025011d3d3e3c3879a9e9b112c21d8366909b22dc4264eff804a3bfa247c45b091d3d2e01284f701213d2613d80871e8f0b847a2c7bd1192205a7a1c0ad015e01d4039812f08363d061c38f049e7f0abc34c4f3d8c7e13a279dc63909d13ce614586609e6f1b2429d4f3588a611a41158f3390a2201e44388069e631ddc37d4f2f853e026a796c28b0cc53c1e78380869e57145c35a8538810f01f40434f298d821982793c24f1e4b1264791c03100b9026e03f809a9e430ab40574f1f802a003c78ec25f00e93c6e46788b090ab231c42a4f19900223243d84f17852e1a841874f15806e026a789c7bb1e23231c3e34f0f82820d9a786c8c70fd13c2e3f588c90f913c2627880909e0f089c401c7bf0a7f22dc401453d8a7a135429f47098e121d5a446c88f11193c16393823d06cd3c0e20c8749073d3c0628f80b29dff13dc23b4efd8802076c2194efb8e4a1a4c77cc2410c213bde2b881270b093bd604682949de7097412b83669de301342494eef86d20e8c2164eed8b9617ea395c71d0e55) (q (ReplayFast.packedGroup 6 0x1972463c7bb011122666f691591d92231c44c8ecf0a36421c71982c100964592843ced31b2645240ba808911323b3c8438eaf0a3618fc3de85112241421e28d863f0d620abc87448998cd23b4c31f914902ea364c04487bf109a3e6c3dd88551e22126423490871c6622648b18eaea10f364c0188cf719f6143478a90e7210e3c8c02d84830462102408d83770fba1e02463d14902ea364c6f691591d9202243dd8f111da63b544638eaf220a38cc27c9166a1af435c3ce51679bda458c767851d08b63b4c31f8cf919fa13a42ce858f0b223dec3325165815e07b40595163a29205d404487bf22bf3e6c79348c7a29205d404487bb1e1a457c76790c5118e38ca8b0c4190e921e228afced30c7e45240ba8d9301121efc426849908d2176c361915d89f219828adc87d0fc13dee2f48f7aa28f135427086609133030c8a347dd91321f728acced30c7e13d42f591578d7e19828aac53f0f7e02228a4c1992291454e82787430d86198a8a8c84f0fb2043a882c5132209453e076914d8f921fac447514b88a600c424c87a510a6119a89dc639227542fe85f8466a2933c3c7198ded04ee3b4c13d8eaf0c7e0ab4061826f002a02ac0f786c30621451e87086b1056e07bc18850b58aae157c37d4f0f9bda05d485a4147828e3c3a8a2c8530f8a02128a1c7bb010945062338855109144fe24c8f23227b087c234513b8d5a198289cc575092144de20a904ea26b364c7778084a26721543d7513189ea1b0c2f58660a10f00dc22a807d010a1eec788879f01360824843512f8e9a0e7a896c367225704a4096801ea2533c4404c51278ede1f3404c512180561ec43e4809b052e4482892c7150be1448e1419082a2433c9c76786070d661a6288fc6070915447623b84750aae1c542f286faa2370a5c04d51199e16027a88bc22d021e176c2a78478a22b011400f511388ea01cc2ba848c9ff708247fd5033884240ca888d0bf08d1443e076815aa21b1354047510b8932119a884c14900f13d4627b8f50a20f113c102510580563cba881c14909921612880c5630af543fe2db8820a1fb035412f8312a1f7003c13750f9835e3e2a0a0c14104a943de2278fc0a1eb228434150f381da057a878c6dd105e0e32877d0871e29401680290d78ec2435a876c64521d7146c874c6070d31439e6c990e580560262871c2b70161438606182b70a3e02c286fc8a70fb943760a481fea1b700ac86cc1af0131435e3c4879aa1ab086c3cf50d38056026a868c1b9119e39a2867c4e104dd433628e804b1f69432e4228756a127147402580b2a1131f2482ac7bd010d40ee14a826e9fc305242c14fdd8c12090a7dcc29f1e293ea60d7888f1f2b000404c4f878962123a12dc607091d095612a825b06cd3d0e28e804b01593bde2c6815e9ddf00ac3dd8f1101353bb614b88d7849e0b82467c1a1119b16347c548c98a3e401a463c18f1cd203b40ba888e917f0c8c81d48b7807e3d0a45ac07d1f0d1fbe04087ee91671ca477b48b18a02424a454c5012111227628b8fa89127147c82a48918c863f82447c0811f291e063908eec8bfb1c842fe45ff8e4217fa2fcc7210bf117ee39085fa88cf114c233446b88a611aa232c45308c911a6229846887270c6c1c9472f8e3a1cba396c71d0e5915a639185688e3f1c7c3c0448588aa12121c8c31b07210586040816082b302040ac415f8102057a0aec08102b911fe22a847e89071154241415b8102056a04ec07f0139027e03f809e813301fc04c448188aa1202443c3fd1ddd021603e8084811301f404448658a3e3f72423c51b1f7120be423882e907722fc43247ad917e1eb23d2c83b0f491fce41d87f28fa320ec3e8482591922092004c8c9001120064648800807b223c01e4861911e2182441c8a91125217e454885e90fb233c458487b919e233243cc8cf1121204646b88109073221c41c4863916e218a08fc8b7023d1e8e45b87a290b322dc42c4827918e209a410c8c710411e7e463879e90d3231c44e4867918e220a36ec8b50db9219645986dc8a8b21f42a2486390f61512413c8790a89134e43384d2904b2194269482390d2134a410c86309a50d2641383488fbb20941a447ad90460d223d0c8210691047e3ee811e807b1eb401e40098f4200223d2c7a500111e8e3d180088f3f1e7c0044f158a1a01fc78a50c9804611da249c45b0925122e22d848a9de3116c77847898e4a1e222a6c45d0a9911d622c847481f30c9c07c4ef98e4e3be2308c7270c21124622d8490891b116c24645d988be1762239c45908e511e622c847888ef116423b45718e5215c283fc51f20fd3bfe22c8efea18f153c2d150c58186430e025851d1e413e2e03e817d01da3e2c04450c1803209a40b850bf90961ec285ec6030df542ee2c98f92a173146c274507b8b2241ea7c9c4f31f2542de2e9801ea16b063c73487e981da01f404287bb118e1fa47ca50b389aa137c2d14439818606e45b78203002603d421c8449015642c615883669143221c45050af826a15fa856c5e50bda1bea855c4590ab611e2854c51f056e1a627e2c51f1f89426606784fb2131429e06a908589924212852c74304e5428e03f87b10f92016c04c8135034207fa7e5c0411f95428621c909f856a0c4a84ec55b0af9426e06784fb033242661418092a12701f484950978192) (ReplayFast.packedGroup 6 0x176c86891fca41b01ec8f58e90a2433b4c8f19120a41747ac0f292098ff61f32903c5eb08e5481609d81e306d20422901c04f06cd48063dd91ff9e2247ae28891ea899f068c2678098a3fb3b5414f8eaf23f718fc14291f98d8619828fbd1dd0f9147d601b850d23d547ce01b850d034605e48f8c09923df3c4c04251ed9bda00dc286807b1d223ebc3dd8f1123d706ac04c51e3896237b48f18ecea3d312c476751e78056016a8f2d1bb0109478e01b91e3092a01ec74884c920be364a8f1c07b1d221ec48eec7bd1f5d470e03d8e91233b02148c3c7bf097f3e6c82f407b9da612fc03d84fd233a12fc03d8ed309fa476432d91c31b26025c8c391dd092a439c005800f1d9e434431f828b23c309bc1398239082a0b1a8efc5db22ad477676984bf00f6475e27e91d6a3b709bc0078094a3b30084064808ea3873b4c25f807b09fa467403d90971b263b4c25f865b09fa33e467e8097230e12548738ecf22fa476404a800f0c7e09bc33082730cca1aac20a82c70c16470a8ecced3051601ea8ccc6070c55461e76984bf00f6196c75790971b2600ac12784fd2332017476787af1e22461c8ebc28b0129467671980b70516024a8ccc07b212e364c01591990f8e01728ccc45b1da612fc03d865b1d5e425c6c9802b09fa44148ce91988cb713f40678291012501ee32d814900f547563ec87c0a39709ec04351c38c5e1944316407b8cb6472c25f8cf919fa01ec71980bd00f2098412c91c2a39f146c76a829f238d01ee32d91cb00f63abc8e78ecf1bda09ec04387bb1e1a3b4c27c8ded097e33e467e917d236639a42c985a30b4e15742aa91d38eca1bec8dc860323a3084c2ec51cf8cb6472c03d8eaf1bda09ec04387bb1e2200dc8e750d5a1aa043a8e7c4bf1da613e48ce91cd8ee2169a8c3c00d097e143401b8099233a06840b69186a113422478a407b81aa01ea8e5c4c90cb54726154826ea38f14440d7809ca38b1d0c1cf4b49903e1f7c09f4b119692194c58851c39f5a07fa8e0c0bd0a3e41fc7d68fd0a37f02f401f8fb58a3e3ed27e3c51f1f8d46f604391bb9f0a11a28dcc63d0c761bea8dbc719066d46d638b833ca36703b40be888ea36306845b751af8d8e46b63b88662a2ff120c14b85f30d3145d621082e68cb737b46c9917522fe196a8d5c63d0c7642d28bfc4bf1da633e467e84f922fe116c28e804b091e1234301856b235641ec3bb855d0b5546ae27c84e90b4e18f47985195a0f61bec31e84e8a2ff45fc7578ecf232a45ec764517fa18a3b4c76784550062439c8ca917f1d9146a61608274a34f176c23451a588b213d427451a38b2e0e740b851a1843e01728cdcef30c5d3dc614286608cb737b471991751b263b4c7b8865b1d5e09ec04387bb1e2244148cd8ed5052e43a631c851b0d5643a28cfd1050f8e016232dced309f2364c01584bf19f233f4361917d0cb6021c3dd8f11233a168c2d385550aba1d9437d86030c4d46762c98e6921b3144486c519b8a22434a8ccced5232f18e485c4f719bda38cc8ba8d931da63b3c8738f711d5e45e613d824f22f23c8a7b8cf711d9d439e27c849921ce3b227b8cd93232a3b248b98f70a32b44847694f8189063e0478a5175896245d28c9c5910b26413a8c8c27b049e463e043906500b9463631f828504dd462e025851d01863d0c05782b11f5a11240a58206a31306e40595187835e39a28c0c5950df545d66f68d9322ea38cc25e91811d91461606190e1056e41fc0de81bb1f5a3bcc2248312a30713e432e90638eee1d9483d90630df54606767803108aa12548bf917b1d5d45fe67e8cf91da612fc8be84f900fa030c36184391cd203b40be865b119e02240ff87bb0f7e04d43cf8f9b109a017c10b8468a2fb13e42f485e320f6169c2d187651ee545de0be910ea293452404251759d9e12546c98ded097a3b248b9917522ee3b528bdc27b1e4e45e68328086a2ef37b428680971b2600c425f91771d5e038413d9055214545de769850d1b2600c48b98099034212fc1429083003206bc5b78e68a2eb44147b88eaea2e71f243e587bd10963e6c89fd13f010d3dc676986c309f212fc67c8cfd1e2a0a5c31f828504e209bc33086630e86174c2f486fb20f63dc28a4c7bf1f36016a32dc2770c7e198225fced30cb612fc27e802101923c3e1458090897f12fc7878e32a1a3146c12d44bf9bda452425f865b017a43447a1516d850a097c361830e897f196c767916d1c6602f425f8ec91bda45240ba80890f7e21340a48ed30c7e33e467e917300f209641308fad1fa21354830846b0bb61afc44c51738992196a8b8c4850ac6160a8b7c5630af945b68a481751bda02243dd8f110a1a00dc04c81af031e39a28b5c46714460414542516989ea45a225fced30cb613d425f91698bd6432225fc4bf0cb5459e8b182e6a26318fc1429130a2b31ef4044513589f222663b8865c8cb706646c9914902ea3b4c6f688990c7e0a14757824f01121f0c40e91591d9e116c89a851d0096459414b82c1057a0b8416e86a10842459c274865b0f39459e3cd87470f1144d66c98ded1da618fc44c82851d5e4564767914902ea02243dd8f111c66441476a851b0c0e1aac2888699052e44d28b1c421040945668a4817501121efc7cd824f1da63c9c7918ec9092a448627a90e78bd6156c23950878d7e))) (q (ReplayFast.packedGroup 6 0x3b4c57680b51e5f12cc45bc51d008a123c45b848c9da713ec0b24aed9c663b4c5764ed580424882769d2531d9e116c0b28ded004201ec74881930b26023c0658eaf0a2206ac769809d053e3b5428d8fd69da748749258ec896c7144c7974aed9c6637b49298ecf02ca01ec7488e69034612cc0e2922b15da1dbc3e68a43019602348e38eaf16aa0a7c1668ed516c61ab4769525382ca37b4010925324b638cc05a925d89f6064c047525b82ca13ec0b2803724a64874764807b1d22064c2c991eb24971f24425924aa4af0dbc39652559016094a929d21f1c66059427d924f82ca37b405a80210122491e9228164a0f302d401f802120f1487e734807b1d22068c286803701321f243f5922a9bdb37b492780110016059427d92471b2648747648cf919fa125424c8ecf0a3a123c24686030ad6487c734924d8326164c911c74109d1487e927800b243a3b246c984991d9e1254923851d091a158c8688ed500f63a4491587eb110a487a6f6d24f0022491c6f68ecf0a3a488c9238ded1d9e14740b2924f001601ec7488d93027248ac3f68f9b24a537b60b284fb00f63a446c9921d1d9200c482f87b1109637b4926524fa48e493c025851d08b6059427d8cf919fa495473481930b2613a492b8495091e1234301856b0e83169c2d187110e821bea92cc4b121a1495e923816509f649547348193249e164c04a851d08b613a403d8e911b2604e492c806124ae03a41358170a4b3059404780b9049e3aba92bc16509f61ec43ea90c702154956923924f009601ec748925724561fb47cd9255092a434292bd247249e012c28e807b1d223b5491587ed0fd63e6c4429255092a12342b1921ea4ab01ec7488d930272491c927804b0a3a0594929c061049e3abc15680b9015d49463d2885308d1493e767807b1d2248747648d93093200c482f87b110961fac0b284fb2456493673481930b26492e2d192498a9e119a923cd93248e00340058e330a2238cc9258ecf02ca13ec015807b1d2204e467c8cfd249239a40c9859316de05c40d0841721ca1f2c7cd805b092a168c2d381cb0aaa15743a1856f0df6180c248524b805601ec748921d1d9205942868499246a417c73487af03263c445b781a121c9491e0b284fb1b2638cc2889249248e39a2924c07b1d2203b40d1914d21c9491e0b2807b032648ee047923b012949161458ed2a22700fc254851d2225490e06592418522024291fc5db045548f62f385ef0df5438e05c90e2a4770a0c07244cf8056133a91ac02b20be1ec43d787eb1e22133a919c1a321c948c62ad84a508e948b61418094a44f009427b922181960a0c048521d82ca448601284f70ab612f423a4ded81da01ec74887b10fd6485a0b2d1211c66059428e845b244248720b2cded00f63a440c18164a1cf16f43368820a04718048c148bf848a08920b2d1211c66439c03d8cf919fa48740b292271da6164c79e801108ba006c27c90230c7e48dc45f80a302e60e7413386fb0eee17a433248bf8b263cf400e845d0c7e13e47ea8275073a058c45f87770aba16a2913d1211c66439c51ec03f244d05967698ded224238cc28f84e109be4874873803f00f633e467e92310f861efc40e87d7099248cc91a82c9147a02940538165001a01ac0b9839b073a1e24916834f0d7e41aa916c4510c0b1dc435f879882cb132427084df09ba1354916801f04ea059407480f701ea0e6c1ce907700ee04d40a6810b06ce153c12186051e6216a283bc25920ed48b626f8019041e05cc1cd922d247305340a28366a45b083c2648077048a0984916416589c2137400f816504e948b627084df09aa0064104821302e63c1c1cd839d04d2176c1b38665026615b47984a3d80f63a448908e330a3e3b5427090e7099248cc26f8cf919fa48dc006800f147a468c0b8816d073602a43c48a2b147619d435f8a36947b138426f803f147a48b4054817304ce28840a6814520ad48de264803f00e601d40a6814504b2415c1b381c1015528f627084df007e04d403c8073048a0034007922d052e02a416e817303ae099c51e522da45a02aa91ad0e71da644847198eaf22db02fc8b65233a1ce44847198ded04ee09ec75782ad017e3c7c13747ef834a1fba8b6c2ad22d948c66f6807b1f5e3a42858c0ad216202ba8ddd1bb011148be23189c8a45b058c13a521d80f63a4490e8e68a45703b490b50578572415a914c56308fd42c620d90b0a44f02fc79052258f6247a63de8084a1cf37b403d8e910306364c8f490e71d9e116c8908e330096147424685631bda02143dd90d110ce3b5490f92239cd248862c99210a43f143c03d8e91034a16342e2877f1da61afc3b88792a43b37b490dc1a5243316343f75217834a470e2c6815aa1cf470c8738ed2a38737b403d8e91030600c48e1519d8306467290ac2ad04dd484e1628fd4a41b011c0248366a0fb070483e51e9a41a47a2908cf3d1da5483e8dc84e8a41b364c03d8e911bda060c6f68031092a470a8fec7bb1e2247d280cd01903c947b64048252a3c71a6c309869ea24301ec8908ded03063a42890cded22423b2476991ed23c601ec74880850f821fec3df884d0fae1eec7868f1109f23b3c67b8cfb241a00a40008035006600ac28881ab111e02749028e690b2647f423491971daa0a8c40f885d0941465e22d9196a3fb) (q (ReplayFast.packedGroup 6 0x17245804b4796462d2c590c3af0e6a1c2c3aa4b1186f21cb437f870516492b4e202831b07222c445698b21168e1c741bc8117253e08cc6f64b4f82aa2c0c1d983ad17792c0e732930f1b850e465bf8b4f16062dcc5bd87350e160ecc0aa875b072220ac46552f99b8236c407692f8a6270384356930b09b2139c32e858f0bc64a9c83d83590ae24c462648582a61f3e44233530d8a0214aa985c4e709be4c2639387250d2904ce3598132a60700ac02e52ff89ce136404a800f04e53e3e026848e8267080497f92ed0b261644223929d087a11340ff84e709be1e4c34c8725052e0aec98181331f1e09ca97cd2f91bb94c1e7318eb125f238aa7c7c7930e4a16941008447089e11340ff84df052a425c04582631f1e3bc42458fbf0dee18a423685f09f1f139c974907b1f1e1762974c4e306b248160288fbc9f1f16947c784950b053e3e2ed854f0b26156c427c84f01da3e3a427c84f1f1f39dc7388e1308ca3e3c78a507585c63f9440e9204909f4c1c2328849109e3c443ec92e91e2a38d40bf9074a60f3b2c97c8e3ca60b16cc29453038f261c942c98591088e4a74227858f09ce138c981857106b204c4095907b042609cc980801ea6071694227844d09ce137c34c82bb254e15cc131862ea603022c14a52ff8e4e080422385930b224a7497692f325e94bf607692f6a5f703b497cc17f25ef45348e352f59f9e3fe4192907aa5e71a4c3458792a5db080427384df0b321db43c687910d2a4bb42bf52f19e2a46cc646423f98d63c54691413389c6006400a800f026608fa977c00d001604ca976c7270b1e121c1ac92eb8c0241ea974ce77238e390a243c571090e1612941c5910b26136427184df05824a0c803912f1fbe3f3c0078fcca00f080494e9006a5cf035c44e50278a2e409a972c02b225344a43dd52e38342158c2e14f959f2a056a970c021019201ca96fc7bf109a119c96ec54f0b4920464088808a5b700dc24145a58b4a13642d552d989e202ec047523582ee48d296bc4db04e94b560398075047248e2921c02124854b4e28c8536a5a306741468092a59f110c18852cd806e1202889c02322254b2e14592c98c7e09ca963c51f1fa14b162238206a5870e2c13652c19f3a14b295fc7c3010d4af626d84d9072e05c495dc01904e54ae60188480a56f3e8c23344cf827205dc076810b0fa63c4478684ce84d7002c0098593032613a40b8826b01294436010910d202d3d8e1b88f62a56b0e5c0b8524389fa490a959c51f202d199e380872a8cbf197c26d8666a563015c7b2423f803e3ef411f83669ec7094c7b18432a55f045c0ec813ea55b07c405181caa557102c38f52a9835204dc0f252a7896a011486852a5892e14a2951c45909e613a2950c4fb0332168a94fc7050e594a76206904ea537012c28e80ae8e671ccc38f4f679ece1cb294cc403085d4a5e200842ea19313ac86443eb87d60ce21cfc163073d4a56200929386ea1cb4948cf69085d4a3e31c8662a51b034c049528b8d824a262778534a50f033c0495285a2e6434a941c2ad0c8a147c7e390e109d200540dc9281a25e3f3a908d2111151495692a88d0a4ff107c3c451858d6e461221cc18f087149de3619276a4fb139c330527b831e49e62c985a2a4ef113c93ac7710f3949ce27385a2a4e3011c7a6526f8e5a3da4216526d8aaa15748dc52678d86009414885eb24cd49ae9238528a4d3066432d5267812a11e42cf8666a4cb164c0b852638296050c1b35261a2521eba92fc7a30f7d496e2f5913aa4a71dc42d384e70cb9493e894886ca4971f4443b52478f7221da922c031233948ee3b885a0a4232164438520590ea14aa8e7cf9d010d3a46170809d1cd33c4440a4e338a22364e0d5809c8b8b116c2e248db9e6611a210dc8491e2233f20b2c01300ed01ee0b2807b1b26008410d817509f6236a03dc16509f6086c0ba816500f64914049407b9c6601ec748821b02ee39a40ba91cf001a2dbc2c98011014a48428e7c21b02ea236c0b24e339c6601ec7488053043605d40bb8e690b26473c0068b6f02e2105c90284950396048c90ec12f0b05481603d8e9123ff04e4015805b23fe1eba8e7c21b02ea059403d923aa3531c5c19b50f58c8a46a2411d0f5104545a6234885110a6201c3dc822700060172806c743209d3c6678c82269fa717ac25e8efe9da713f47874ec981723b22767c245061d3b2614182ad012202bc26d8eaf802a09ba6f6c829118933f601b850d013133ee2b7848c99f3132403c4cf786c2072a576c4c122d1086e0b28cf919fa37b40108aed092a086c01f80b500ea01cc0a2907709a61354927821a89a73f4c20d90168437059427d8e3304363b3c7698eaf09a639a46f681650042064c46dd2470129171628d900c89a701ec7488ded008a01fc5768495243a3b242298cf719f603b40d18511245616343f68f0d0ede1fac26987d70fea1f344429205239e471c8f5848d053e0a6414d80330ac620a42e288db0e6e1c7a90fc29f0139086e90f8e33006e01fc0b28ded004201ec7488cf919fa064c2c9809523d61f242d185a70a9e15542ae821b01d205c40b68743082e072c37d812d08be430400f421ba43a3b2422987d510960024087821b08d5487e90f8e329e3704dc78d522189c209ca769c1651daa37b2576c1651bda008467c92531d9e) (ReplayFast.packedGroup 6 0x176c0968f63064a139c19182730dce11b416082af052e04d42c985871f16401c62d849d08d2214c3dc8fa7005249646f650078a0e00ac04d87cb1f363e9c6678fa9849e01627d3c49d00b53e2e13b8c65192606bc0768f8b25ee30f40bf8f67850e01ea7b1c6e7064a139c191827308da0b0414b812d0b26161c0a4827717be2f9487c80ed17b24bdc143817f17f12ee6373832308da0abc1ab834b025a2ee40a482629e67141c04d4f038a062dfa778c5071b8700ac7d3809a97732ee424a8bc09773164c096832509ce0c8c13986e708da0abc0aa82c106b20d540e6814909c6137c5dc80291f7a2bcc14a93010332080c6e185a50f221e3434a8607182237b6015803118bd370e2cc857925e618b2579c6e706960c8c0cd8af2977304b419186e708da0554160829717722f063598630977304d4608805b0f5e3c44258823e96fb0aec15f83669697066c535c7750b490fce2f283f282ab1dc40aa43f38c024742134c2bb057e051a096c4d9025a167413486b920d22272134c12d033609a45be82c907e606642ce859b0d661e740fd844d052a228c19a8a6b14420414532426996fa0b241f984df0b261644096819b033209a42ce817516960a5c5b68fde975b3c3478885111f512e063b7887296ff1ef4437852a96fb0fcc096859d21ee3b042c984df0b2204b40cd819904d2167487b83f316da3f7c14b92f902ea02143dd8f1116fa141c04d8001260d2df687b8e2a952314b42da8a9096db417494e879687e70fcc096859d0bd205525afc6ad251d2d1e1bd8f67027d0fce26f84e70b2604b40cd82690b360fcc2368b5f16062d1c139827716d92dee2348b779e6608b25b6c59d0b3606640ba815516be0a5c5b68b77183e2dd25bbc59325fa308c5ba4b6d82aa176c5b685e30bd641ec62d908123c92db60aa8b6d0a22176c14b80890f763c44786809b00522ddc868849523ca164c2f185eb190e41ea5bbc59325e22dd25b6c29716d92dd62f1907a96db471c8ac87c896bf1ca42bf4b4f805600dc6a64b4b9b764bf46e54b4789ce04b40cd819907e62c0c139846d055e0a52595c607096218ba588c12b003d2c0e192821320f511b623692f487e7139c2c98591025a066c0cc859d06464174827929d0f320d7c15f86ad0d7641ec109903a84d30b048b280151f9e0c8c3598f02825b16442c984df025a0b0423682692506401c3b88155225e2b8c97a4269825a04cc2c7859309c6111c3ba8287040e08042d280bd014206ec58187190ac20fcc07c802704d2007a581c7750b4a0a1c160846d25ea09a457ac58f0b26138c2ad80f9004e007a570c76f0f820222236c4e709be1c9c392869e82670b042c7859309ce137c1378271002a084c0578f0103ea44bc3ba83f90b4a1c647ac8796825b164c0998fa5025a2b84096859302663e9427384d904e609c497f800f064a084c14b82af057e2c0c0e686b306ca0cd483d876d251e3edc0fa846d145228840808a6488db11b4451c27b04fe3ac2236d2f9087b09e46f7412d88da164c099812d15ea228c3b6843d1f812bd62c9813308da04b47d284d9001e2b7c7e781cd05760abc1ac836504c647640358207088e0a543b881550bc62b8c83d412d9f4a138c8978417079a09a414081cd040e0d84096812904c601ac00f446d8266164c271846d16222bd420b82692256073257acb1108da04cc57a88a38b26138c45181cd06ca04b409492f504ca007a21ec59309b2138c0fa8447087a113c04781cd06ca04b4094801f04ca0a5497a8ae302a92c4623681330b26139c581912f04e609c41928213057e07341b28afa9607164c27184470eea0fe41fa85a506421c6420b81cd06ca04b4094901f20f511b62c981331f4a139c007846d04e62b8689784470eea0fe42d2884f8e320cea236c00f0266164c2368281055e4a02236c84f0266164c0078adf039a04bc23684470eea081c57086b90f392b8698880e088db11b457081330b26003c56f81cd06ca0d64273912f1f9e1a4c8e88afba0f62bd63b6855d0b49213e2368ae10266164c0078adf039a0d941ac84e701160a1c103912f0f1a3f3c2d292f323a222aa236cae10266164c0078adf039a04bc1b283591f4a139c26f85db15c641ec23685cf0d6617942f18699052e0abc1338af3052a022c103878d0b4a18bc2a78495109d2bce223877506760fca571c76d0e2a1692570c1330b26003c56f81cd06ca0d6427384df0d661a543c9876d25d52b7e20d84171f9d2b561ff82cf04623d8a455c55d20f5228e1af841b25e9027e01b850d013d11b63068ef082674bb42d2855d02650e46283852a82ab139c26c86ad0cb904ce97682010b261644223929d089e11340ff84d9039e04cc356928f05164c2c97a82bb26264b9c13184e709b21ab432e85a5204e11b424a8523066e4a3c13b854f0b2619a497988ab02aa0e4435288a5114622f443d8ad515ba2db45bb873507661bfc3aa4add8e0a495a56acb8116ea2df438583c115a71cd43aa415595a62b8c5708ad515be2b741e0815516052b8e080837717762ee45af8bad0d4a1c841198405022e0c6c86f4ad386f21cbc46088c3114e22343528ad3169e17245e04ad38b922d92455cafb11562bcc5718ad315e92bee5958afb165a2b4e3528b11117a2292455cad30d4a229445188ab117a21ec4468b471622)))) (q (q (ReplayFast.packedGroup 6 0xc4280849b14ae017431087af0c362adc558885515661c042e592b90bc2158c43c85830af622ec1c3872d109e0dbc54241d38d9a3ae412786a101763b7c0e98edb0062126c02e8f9b10e2171c2974f7f870e098a5a6d2470a5d074e05d8edf0096116c52c85030b8e1474246856b0ac6123c2f984fb0d9a3ae412786a105ca2d342df81a1034a02cc0e98e71052e1a2c40a85931dc621a427486330d052d3676f85030d423dfa580c7610df50b9627d8d111a2a161c2c684e91ce217540c9874083a71b3475c86a101660a5c17082e504f2186c7658b4d033a074c5804a1f8272287a9b8c51d00963d0c24681a10ac616fa9b6c36104c5296624a862514b2130c76f936d1bee1b3475c824f092a4dcc71e93710b8e3a6c7e68ae109f606640058a2726ee137c85985a70af21e441035377815a06e4738817f26eb0a1c76553738d9a3ae412786a126a94dc605b936f8b8e3a6a9b6c6cd1d723b7c3508f039e06472a52cc62514b14dae1c0833494b312543668eb9049e1a8452c853326d529663668eb9049e29629b5cedf0a5e21c47cd805d006212c476d48d78d9a3ae4350827711ad47768ee886ea3d314b48f4886e8d031a040608edf017a02d49b5469f8c8a1a7a9b5ce9b0b8e37dc7d787bd10de1a849a34681809614746888d1525363d0c20d84b3091a123c2b7824106ce48e413080788b7b012c43a85bd114213443405369808a01d29b3c39b04d94d9607e80089d930a0c76441a78066069c04c5261a4c2016a9b1c1a1026a08029b0c1491d354d7e21081e6a6bb142c993535b808a123a02fc05f206a04229acc26d003205c29abc13500c14d56283802b0a56491c02e5353893622a49238f229e13008478453519f5a02aa7a3cf4701113f262218fc8a69f13ec0c99094836f03d40db816ca69b2994526934b86fe0cd29a4c04b21a116f628e887510da228443385c10b7a06842b180b309260a5c2f98686a68f140c29653458a0614aa93ec4d924f94d0e18d840510514d06119933f8b9617f299ec1ab08794cee1cb8270a673117407b859502da13a40d084ff013145fe36084ef0a7143ee282852aa19f00dc788885522fe026a764c0b9055a3b24048800b001e433c0574ec9855a135426d90fb1d91454e13782730556454a99bc4fd0526024a99ac42905cd4cce0c38088a663127423352d5807e02d480bd01709a7134c96a532f897a156c57a532d80564682995c4ed0a69193627c84e70c9a16a2994c515095614da993c03109054c960ba90c6a06f1d4481b532389da3de2990d26304094c7e365853c894713ac2518474a63b036c29e531b9f12021298cc7730cbd4c5e27c923aa62b13c484a5313803203d456f81caa4070134901530789ee11d27cec0851f3a4c3293cc19324f14c060368387029d4be65d687baa5eb14542b850af8ac642ba5bfc6a116fd4bce2c2857b024e3d04318834d00da053a978c32f04f22c12976c18903063a4a975c181175911e60128478a5cf00ac283926ba4d6016a94fc8b30af54a0e018849900b54a062858480a4af0bd41374f9f9f3e0212895c6452173116c85c511f830606146f750f7865e2b4286fc02b0a0e43943e38fa6a10305e4042504f809614742464b378a36447a599c3050c612cc65988b3308c62cda81dc8791175407e2528472a00f12742944fd98d9e18c27b1c4b10c612ee628286a30a552e762c992a0972f068c0ac4b938a1a4b325c7c5070a512e16001822496fb06240424b6d84fe022257ac4f308e52b8627d819901252276381872c88df13ec0ce809488db29b42938a68887b00ac930805c857f03b4570815e84d3228c21e426591463792099c76d0f3904b60cd83f4824b04945ce8b8f07462e5a092c12517260ebc5c3412587520ee45c241218ae215ea045c1250eea1db4134808b0b3a1dc409685910b26139c14a813302420994581836506be4c2c0e686b90406052407042698b26139c26f82af0d7611b482e869a84cb2ee413741218eda1dd42c8859309ce1e4494e930b160609ca045c1250eea16442c9808b253a41747ec408b824a1db4237812d08da0aec04587270d261a2c80f879a8117164c09681250eda11b416082bf113a167497f826508de139c26f82690d661a543c68203011604847b1489d824607321f9d1111f4d09a6359930a824b11bc09685910b2613641f9859b200e0494427826916da22740fe808f001e3f3c15d81431f7e1c94805489d87e6166c09285930b22401c427826916da3edc2ae846c84d3111c57a4125824a05562238fc0824b401c1f9812508de04b42c8859316da2274356815526161c5497a8b0304d22df40138120913b04b487b85930b222db444e846f1fbe0aec359930b203f050c7df5007829604b257ac28707f104962ad812507e716940cc8af4824b11bc3b683f28243138c0928121003d3d8e0a58b7c87e7139c35983f3261641ea5dcc2af057e0a54827827295eb2d2c09685910b26169487b8b6d03f222763ce8fb70d5a3f7a237c12d02922274373832308da0abc19284e704e6136426f846f094a156c9188b4b0016009414a848f0ee24bca237c89d0dce0c8c23682c1055e0c94273827306ae0d642c7857100a24ba40128af3052a2bd40aa846f0af5227637386f7025a13645dc86b31ec622740fe879d1f171dc42f84f639772) (q (ReplayFast.packedGroup 6 0x13b496953f38b2606542d44141a7e601cc0a08074a7e7010c0208255828e095403c53f185020e54155826ca7df18fc1ca8270a7db13b499453eb853e3d229f4d23900ed443601f80bd1eed3c7601184c11e39134e01f8021011e443426a84d2a7cf4ecc5c0922aa7cb007413753e385163c2298ac0cd26294f860b684df01594f7e05b828b15c13cde2778f36a493492485953dd89861ae29edd06500c14f6601590a2a7af13e42d153d58c7e45729e9c54f261d4f460259258a767140c9d952d9805647aa7fac45d1fe941160c9859309e2146405d92d901260034008904502e148ae0bb922aa79f02e47e253cd849e4d4a9e5c003044d3b3e14b8ece9e7f191435b8f3ea793176c23953c78b26063c7c953c58bd64cba9e1c4b925154efe27a84b9277d4f0627a8495277f17ac23b520789ea129490353bd8c7e09ba9ddc0d115c14ee62f58af4a46313cc91853b79092214c4268f110f7221c404d927980ba0b44295512f89f649e20b4c169225d4a36278828325194ed61279354a767171c29452cd89324b329d8c0250ab64c1a9d7c51101314eb6367853ca75700fc05f8fc4a75309ec044520b8356482a34ec0ed013d1a5e34e84e10d2d4e7e383939ea74f1c6419c53a5846a19cc7be53a38e024e861bc872ca73f1cd41d88754a73b04bc0e648af822e0dcc45792969eaf20ac7ab526f8e0a49ba9cdc05704a54e6637f872ca72f1c4c19b53958246070a9c9c50725cb4b9404253918e5a4e3e3ab938d90f622ea401c80304554a4e37f9292a717497c04353898eea169a912c02b244a01729c3c37f1ebd4e162ed91e4899b00cc01a87ac8233046426650cf8a1a433a46bc8370f81133608b88d7099a02629c1c29706254e0638c81c8a6ff3e6c02c53758212475404452b38efa198a8f7c8f9003d414e1c281f920a53fbe0dc818b1fde023c00984d501593c260668f088483090416341d38d96074a04fc1af111e3c2c04f4e69813a39a4171510985824aca6c9c1a302f247bc04e41d38d663b7c77181d3221121a6170837105c51a06765827d1bed074e3668eb903a6367428286a11b263a6c84b8df726ea14b45dc868110bb1eec8e546818d9a3ae40e98d9d0d0238f414f847b0a0a1a84788886916c6027401a85b5093e1a14343885d0c6a22542fe537583a6367484b8df70d9a3ae49b0cfc310dd364e3668eb903a636743408e3d053e141435085c70a5a21b47888d92a2133b7c7718edb221238f49b09374a6ef0a1c237504984f241229b0d36103a636740648e9b0a0a00dc3668eb9053e026c788886d26ed4df60c98094a6eb3b7c77186cd1db6442471e8505006e3ae414f809b0f921ef49ba537b8a8e15c29b0c505006e1b3475c829f01361f3c40e87c90f7a4d849bad1cb1bed4d863668eb9053e1a849b08e9b26f609dc171842926e94dee0e98d9d26df008427d8090a6c3074c84b8d9ca213074c6ce803f221237dc01080b522724d840e98d9d0992074c6ce8021007e02d403a9139070e344468a92d509aa42542e3819d1d960cd48b3c32f150d40ee81d85e0a27301cc3128070a21314140e98d9d0d9a3ae43509139102e21bc5dc852d092a09ec9bd85852622151c9b781d31b3a1b3475c86a1017a15c4884812f048a459a9bdc1d31b3a05249b751398d9a3ae47e1c7bd2395074e3668eb90d42074c6fb86cb1dbe44e476d88a9116221bc0ba87bd010e09dc13e8fc31d9639c43ba8593257a169a89cc6b303a637dc3668eb904f644e295ac59325694dde35085c70a5944e63658edf1dc6141436681d31bee3ae43508d111a2a021c3e187bb0f7a2284788886f220a2ee42968e3d092a1474025848f091a17cc30586030ade15ac2e38e9b1f7e44e414b86870efe1e5c9b9c76d160144e6025851d016606840dc88cd1ce13f0e0e9817d1bed3ea62c981951f852966127827b05cd235e078811702b52066025801e8d73031496941d38d9a3ae40e98e3d0056296474d86b91f52206235cd1391dc6296474d86b91ce21b3475c86a1049e235c14b8645266a3b2c143933aa66b09e499a48d78d9a074c71e86cb1dbe141c52c805301ca1ae4738802b0136235c9bb8ecb03224af404951398d9a074c52c8e9b1c7a00ac75c91050f963ea67cd81391f51296635c8e710d9a3ae40e98e3d0d42062c89c84f101a2024c13b824f14b23b8c795d105053e298252cca591e5544e60e98e3d1dbe4dcc0e98e3d1dbe141c35c8e71031600ac9bd91390342026427d85a70eea3b2c9bbc6cd1d7209e49bb537b8d72164c73851399dbe126c76d84950d7239c40c58d111a2a05b40b7801301ee13ec2d385a30eda1d0c3c886fb0402180c89c46b983a638f435c8ecb26f305fc8a7d14f21b7144486d53778f9e20743668eb90d42093c170829f0d663b8a530ce6905c1296e0688a57850e024a35cc19d03a638f43ba86b91d364b7426746b98eea074c71e86b9033a13ec22385a70b0e06bc87287c90fd603b40b0838b050e04b2472c4f101a2023a35cc5130a0e3b8c35c8ede91c744cc82f42e58936417a0e9c6cd1d721a8452c81d3049e13ec9698edf14ae3b6c22d851d00964a6c247848d052e1a2c2f9856b1dc6140c172861b0c26238c4728a6114b61c043338823118218d444185e083a702dc0e98e9a94af1b3475c824f14b2295c9698ede94af) (ReplayFast.packedGroup 6 0x18fc12a8c8109f22f44229807f063e0c5c18e82850d86198433185db0e1e178c3b286fb0eb62fdc01587a317ae1f2c0ba93388eb71b0c12a875b179b33cc0a0c4b502811d6e229807f063e0c7401b879f109211a424a849700f6036429e46db81b63cda2d5c179030232920a0c1410eb616ac36d81830312329236dc097224e05043ad85ab00a611ec0418345063e0d0c18e8319010a28ac3e187bf100e1f5c0848bcd0db63294071827f05921f941124bcd810a1ef44378bcd08c64eca5e6c0850f7a21bc3e087fb0f763c443e188070a0e0c7418c85c7035614b404e81e70d420a5c21082d3045208ac122827704fe0c3466245ab8a0e16ac0ba8195010a31cc3dd87c10f7a3c443fd886f0b8e06ac296809d03ce1a8414b842105a631ec147940a8b571df427c8bcd030628ac2a785aa979b1df427c901118e51d6e853804500a60c5c3ad8d3b179a13e43be819b0b56169c2ae84df09ce0a2483d848f0b9e199269dc18d09f21df4808475b839e1d6c5e9c4f915131dc43f0c593031e169a3adc345067e0c7c36c86d506360c6463d8c8116fa062413e87c30f7e20e43eb83c7021204fc3a9887b0fc11b6e0298345067e0c7c1a186db0632021451587bf0fae21340848135027e01e43ef87e1112a21ec3ad916b08c617f4544861715151d6e36c86d506360dfc19a8f6d07421d6c51c83d315350506893814094570c7c18c90250109050681b8cd90282324412ad1b302fa4c6a0a0c4f917a60c5c2c98a2b052e0aa415581410f921ef40428faf02ea32c40db80d504a928ae142863f063a0c6499d807b16fa09fc3e188071a7505062888bd3062e02740d081ab1f5232c403d80d5031e42340c48a2b001a0aac0a0503789f2116c18f831b063247e427f84df0a36128c7e1829f0f9202748e381a103563244658818f1f5201ec5be818904fa1f0c3df88390fae0f1c81b810ea3f33cf42c38593192209ec87c5155881e0b1a893c515251541c63be93f29edf18fc3be86649a7708ac2ed91f89a6b472c13d8d278f86201c91f4d1789f21df431f86629a071b1429e4ce9872e4aec0b54c9b8cde026a622c27d2801305e157831097af0c7c18e925f010912a67b7869489472f5c68b84530946311403f831f063a326c04287bb0f3e00dc69384a91a6a00ac60b87bf0fae12bc18f8319021e04242a79070993705d42518c45095234d40c4817d1a06326c27685931a76169a5ebcbd71f1a305a5ebc02b0946311418f831b19d232fc5eb85870b26326c0be815f0a2206bc8934ce983064e2c3ec87c11f5d2f5e2518c45095234d47c981750336340c2ad84b715ea176c13f9155247d12a65eb8ce90952500c68b44a9895232fc2518c4517ae33a4a0394050f7621245be808508ce340c0ba854f281150165eb8ce9095232fc229807f063e0c743cf802b280912a62518c4517ae33a428384a91f5e060c3dd87bf0f821ef478887d70ff621bc9c58c170b8e06ac29681e7013a1a8421082972817097c18654098b4a34ee3be8d3aa80f1274a02d0a7182d500e8988d3aa6eb156c2bd523f863a0c641154bd7894631142838bd728061f0c3de880710de14b429486a1092a09ec18e831926ea091491f8630a807128c8e58c44a04b40943df532588ce4c94042523b88a622d25ebcd3b094631145eb85c7197e13e45a5923b1a06161c2c9827d21f2326a5ebcd3b09522f5c18b84f927ff15542ae877123724dbe35f866289971b1433144a3894634d4283831f0636132c0ba936f0326066464d8cbf0346449c0ac536f89964ffc3fb802b182e00840ba936f19d2128c69a84a908de064c0cc8d03193632fc21481a30b8e079a9ffc4cb02ea0c7c18d87eb0326066464d8b97197d132e25484cb00564ffa265c4a31a6a12a47d58d1708a6141c9b78ce900fe0c7c18e879f0f461ebc43687cb0136132c9ffcc17004249e627d80948997127493c44a3a6de33a4254807f063e0c7478484f1182e00ac2518fab0126345c0688453197e1e7c09c824f0f5e0162251c4a91e12305c015936f19d201fc18f831b063205d49ff84530996115468b8d27004a3d2c25180d10a9e32fc08784cf02721f6c3e987d9193620e478887b50322026c02c8d03059e0b2c1e1536f895201fc9b78d351e12034c2788c171e96024c0158d1708a64ffa9b7c4a9280600ac9b754038952500c9b7cc1701964dbaa01c507095201fca01817527fe114c68b8f4b019e32fc9c587d31e2248cc0c98c9aa7ff0c7c18e879f0fa64ffaa01c507095201fc18f831d1f56345c229849d0f3e00243d7905f197e033c8514fab804a3eaa9ffc1752716066465f538b863e0c64864c139021112a6254938b19d112ee25d90c8a7170a1469d44a989520a2c69d44a984ee31142548c17257e09dc4038fbb863a0c647dd44a9988a12a468182891a7512a613b92bf04ee12a4693803708aa01fc18f831d27154dd618e8319044912a613b9375100e0c7418c804527fe345c01184a9117f22fc03b5375863e0c6409a818926e94ffe13b8839100e4ffc69a8507063e0c6c18e8319010e1efc3de87d710de08ac1128189021e0f0c23182db0a554ffe13b93fea8030c6c18c818727f54ffe03f831f063a4ffc6938455006e4e2a9ffc4af0a2a4a2c69d53fd8b2248f29fdc42907854fe60188fa6a7ef140424d9326a7eb))) (q (ReplayFast.packedGroup 6 0x36541438763088206441cb83f4a447161c2c692231ae14e2e20b81c6a44713ec0c992228b7b147424a90171bca0cce28e90170096123c30586030be612342b193491bb238142b7856b0a0a1a8c2e3915d10de21d443685bd0fd62074433877f27163f5414b82bd20ae412491c90771bde01dc220800d24560e246e58333072e1bec2cb8172a71706842df85870b1a372c83e814d0b0a157437d8649073a1d843a7536f882211429a3c1a12125405e01f80b50042405a81bc4fb206d4cf645585a30ef641ea455c5a71156169299cc18703cd4c4e15980b108220c42983c13900c10fe622183f8a5c713642738662a1630124858523f8186012c7a181bb2161465639387290096124a8bfc1b902dd193627c865f0c9a19927c2c0891f0a119a89bc0c3056606f40555087851e4c62812d1cf0a553dc631f8f709f7714142808ea29a6b1c9c2494cad851e1d4a64fc4f92329315e28e82970cea012c24692e32125314627c865d09ce16825f4c4d519592f5e81293b2945748ac6b748d78a0616ae2c68820867f04d41228060863704e482f8001021105762c681a502b9056631f82ad04e10506193832302e100f60ac8277067e021c3e18839028200f418d83190c7e0a2462b8d350bb606241e387510d7e13e432e4345892e14aa19fc03d02b205041428c50807b00f428c833f018a44da19fc159007a0cfc14488d6867f16ac0ac8345067d16ae0ac803d0512146436d8a2a868b056401e82891f76061c5eb433f850a327a01ec03d0ee20cfa1a1c49726190cfe27c863f1a6a176c843403d82b245fc01e8285145500f60ac8277010e1f0c41c917f06360c647dd9313007a164c19f8751078e16ac0c38c72867f05647dd803d09ce09dc04387c3100e48fc2ed84f90cba1a841429306807b056413b80870f860c6418e8343067e0d140a0845300fa0c7c3dd879f007a153c41c84f906362fa43a883c702ea168a989c28519b12fa60ac8277010e114c03e831d063e1eec3cf8141068a0cfc1a1831917d200f27ddc28519892fa62a784f90b41203e31f865c807b021c3df884d0f86201c9879331092e00f440782530449235e0ac8277010e1f0c4038fbb17d2235c8088bf697af056413b80870f8620e4277831b063218fc1428cc5078e1d445eb86c10cb946060d0877f0b8145fe1448158a0b7063c0dc905b16dd44de3628fe69e5313bc7944be997d24046060917e82b305648088c08979f1c5c19c43178b2e46020accc090bb634d40ac422982fa02120acc159181208a418b8bcf033645f20accc0902b240462ed82291a6a2f5a0accc090efa13e42ed82291a6a056263dc77d09f231160ca901082b3327c6228c7b034a0562622d3f30a9e31125ebc5db17ae331277bc273226e09ba515c4f9063e0c6c6628a2b18f6060404287bb1e1a3bda515c18f0b2606248638a2aa60f331464f8187010a1ef4437915ca5a3153c98b515d8b8e4d1a674c63f19d13dbe00c816a98c713e47b74c45993e060c5154c098d7e4f525eec4d909ce199246bc27d188a235c04342298d8608a40a08c0918ae18fc5ee8c6309de19842ed8bd697bb05041148c0918ae4c1c5ee849d27aa176c0c491e482b30c7c18d817926360562658c4d509c21992652c5550b513246394812f06cd2f8e3938628845318fc156826f002a1b0c11480af09aa46b2114c63f055a1b0c06380c304524c1c5f1915d0bb62f5c6528bf7093a060c8f24be399624b4403d48db8d864f52114c63f260e4cec98c85db088a0c34122831d0632236c1148cb11922201c0bc87c30109236e18e83190452236c403849d0f862fa48408be291b70c7418c88daa5a3061c96848db91b608a28bfc519098e45fa983c6c3028245b46048c5703124b42974c51914794b6e24b902526194b4604287c310720c6c18c827f17ae0f1c2ed87510cbd4a162869284a23b12f488e48af83ae22ba966c51126794aee98981c484d713ec13543f3893a0fca87cc58d21f10afe0be82bea52b1bfc94a52b38a1a4b32956c7010e59499e1ab92e8a4bf13f4933482788364ab222bc457104d151622b854490c7115c4314fdb8a3e3f6a92ac28927dd3fbe05b8feea4a7143496d51f989f64b42871c51f21c547461ee9380a2d70094983447989ee11e2427c64723a10e061c0884e87d71c4c1f54cad89c2198a645c289181318fc3618752828305045e6c2890c7e13e45c0c77d26dd0586785816090bb2e04296475ba04a14aa3a9c4f925651b5606a84430629050627c8f6d0eb60954229808300fe025c18f831d179a05048b58277010e21743e187bb08b6207440388391e221e7c0158bef17c61b542c98be9232e3cf40c784a309fe145414f80e11812027435181a105c61084101414180a62f343ad825522d609dc04387c3100e20e436a814104ee13e46458cad0b26063c91f85db0db219542d346d989f2494a36ac33f0db20d0c36a831b063a0c640c38c45078e089492a8752a2d718fc27c875b04fe021c3e1880704fe477c91f50378b2642e2812cfa308d13db61428d3a90bb114c03f831f063a3004015885c9a7713e4693c6c319e718fc8d64c81899218c25ebc27f1a4e021a5e6c75b08a601fc18f831d006e21763cf87bb16f91d6e3ad8cc510ba00ac5fb8255006e2f325e8c12303952176229807f063e0c743cf885c8eb7) (q (ReplayFast.packedGroup 6 0x123c2e385630ad6180c2df8e6319c6339c9264739823e3a2439c8d8aa11f047c7448d8b211e488e9e88ebea11f4ecc018850110de21b4438884b10aa3e6c234932700ba3f6e2ed8b3b8be60914847411f9fb6047c59d8bb91d52488c9e88ea0a4472cec5dc8ea90a023c9c3d887af10962154998846925724c9c2a785db0ac617cc847857f070e098c8c0c361029d2cee12788711f363c9c02e8ea100522cec3519180967721c47cd8f271d421474127805d0052000c030886f10964cc4400824f020a040c112827909623a4c247819d1676186c57f5181a4b23aa2847c6b30c51405e28f82c110ca46040594fdb823e4ecc4388f9b02722ac25eaca9d1dad2ad619782249563093c0304aaf8ea21692556d2b9215e4fe2552c76d0b412a7e46b93d11ced2a7692c8ed0823f35fc54f8dab177221bc425846708d2177c2ee8875103a20cc3f587d50d46304c6078551153a365413c8429030a0cbc99a904907860f241268247053a1cd443e87a101d6047a54ecfeb15392a7e9d984fb10de20cc3f582c10c8a476c6ca82790852061419783c3071623247ed81a10b0e164ca038d70953b48ac6b848f181fa1e7a39cc031097f12fc9d9471b8852299a33cc08111ad17d612180e70b7a37646a88de5049e17d47028bb910e23e6c98345f59bca3544160929b1bfa3c9c2b3cf9b0acd150e25885c7155d12fe25f88708487090c69982430b7a2ac46738021016a46542298d250a021a7c69f86a3177221b49bb8d3f17aa32f4392871b06be0d4c39387291a0211442148a9f11e22a9c5548aad153a2a9430f86250cf217d45518a5510421c049d185430e721eac45c4ab19886090a34fc51f0e4a1c9c160869e8487090c7008021016a34bc01f84c92825134e20883e108a10cce1bf83e70669090e12183330b7a134c75085011d1232e401080b5007e132480a8073202e096491c84d50a3e024475482770d462ac2269c243156a338c01080b5007e132403984d3026a05d4911819d1cc63ac491580ed065e1fb455bc7d702112ad62de8243004202d401f84c9202a01cc84788f504b213fc26a851f1f7a48e4048827724462ac435193e71cfd2ac6122852b156a21d4310861b103a2ac455b8ab305c2199c2e58297046a22e40558895083e17ec33f8ab8a45314142808ee8a11f008405a803f202e23d47de42438b7a3764121884d0acf21c49d942439bb216f4233854f0486159c2648de51c0a2ee443787eb2456372ca158fa91bde0a5419a8279065e2e222b3c03f20a1090e2de8de51bb231049148e05177221bc3f5824304c2096483e8566848737642de83331bfa48a42e38de51c0a2ee443b87fd10da21540d084670a9e140401f942d06c20d6c15c820f038e090c2f9847f0ac6132484781e5246e447aa16c54f1bca38145dc886f0fd631049158dcb285641f2914c2c10b7a119c2a784690bb60ccc6fe8dd90a02171c9d9886f10da1fac264922904b2182431652298992219c42a851f007e02bc6208dd924520984036907d1b9645bc2df52298992147c6208dd92456372c829862d0b0217cc9144567a456372a08fc137021100e60758039026e159c08f542b899205342c248638b12218a880c54f0bb618b42f9910108fd4fa626493e8a8530694a115427830a4022199c03f08b60ccc05a80211f7a3cba199cc411bca12d41995425a0ae424aa11c17b20115086436915ca81b50348498411083e1e5aa06c41d081e1e5a2dec5bd281a4654a0fd41f181a1264690541f893a125c60351958a3a4652a06c5bd1a661ca43938495007e124424b8d24a7f70cbc9fd540782ee443aa02c51f05823f5401f9407038206fc14a9077072e09d4007820f28092176351915c8b7b16f4697849d092e3044691803f08b63ef40108c408b7b16f442e940d1dca12646d351db89f6067414391daa83b153c897541b800a043aa0cc01309f6064c5b780a1011d4fbe9f787610eda3dcc8975417824603d45b7541589f64df2a06c85d092a00fca0680b50042504e2698073026a05d49118ea51cf603b491587ed0fae0424197819d00f55046786922aa81f083c7ee540d90ba3802a05c89324721612a03c03f0a3e0b043228f0104de06fc0e0800f041e41dca02d05300ed4dce12c86090c5d48de0ca8a6a90bb125c24e85bd10ba368a909c1930b2616a242ec5bd2426125480b851f09fe125c9118ebf092e3a847748e770b8e1a8c42e922aa447008405a9236a427125c2de8dfca0a7053491c907d242516f62de92231c02147424a804b091e180c246934908b615aca028e7b1b4e3a9424a845326e61a84829904b8a9e412a9b9c4fb1cf63b041278ea51dd6143c435863309d241ec2ae940704f24dcaa03d07b0aba39ec7528ec1280e01ec21482e7102e50263f5922aa09704e4915817701da412aa02c04b092a1474246856b08b649322dfc1a50b1a16fa9b9d40500f521ae040858d10d61fcc9154feb850e0e5c0c892bd25fe3fac04a50538b0a4dcc27d88ab0f3a0674829540789f650160ce933ca49b13ec9265403832650062c9816ea7df13ec0c988aaa44716f428e8495202e38022d5c0810b5516f624e85bd1aa2362c24e851d092a012c2478603091a158c9a4845b1afe36ac2b7856b0a0a1a8c2e3915d10ea21b440e8867244616fc0d081a5016635c414b90572092) (ReplayFast.packedGroup 6 0x17cc2e3915d10ea21b445088670d0613449b840ef809209ec0774457a3ba4572077c5bd0092021c3de886f1e061414024852f0b7a021c3de886f0b5a3c0c24a851d007e123c3058603091a15ac2b791950f7e21343eb87c3100e1eec24e852d0b8e32e4077846b0a9e16140a690572126068483e88cd1cad03be65b8cbb1972158c22984630bbe177422b8e93065e0624088810f026a001408a80ef090e08942ae824d0df604fc398915a88af32dc65d8cb91e1a0e847ef8e57023e1634076863722ee0afc22b883b036220b41c64fdf8b2600fc0ca83971f5205c483e81c1001a09849f44f03a2ba3aa22d6c049010e1ef4437852f092e16b22dec52f092e012413d80870f7a21bc9e885ada2ba3a8219fc585067e18c2297c0490a5e3c0c2de85ac9563473c98645ad8a06362c55886a119c6339c2d68ebf009614749e890cc8b5b2ac403e84531fbe3b14a198529155a48a49b08469109221549fb92b90cd616b4410522980fa114c3d887af10aa4fdc95c866b0b5a2092556c087261e1eec3df854f15593f7e55886a10a3e3f7c9ab8469245221229e9c6450d314d5e9e993570f7e3e6c9b053d390a61ee49b0c21f1e454d5e28f913f0f5e48a6160864510aa1a642f993f69fbf021c3dd87bf10aa3e6c42693f71e463f6c2344ab195623b14282852b204a21bc43887bd10963e6c042846708d2087c08180609563488c2808ab09e07012429794049d5f066c2d2452f809216f42978eaf009614749e88f03049e3e1c25891cb04f612343df930f0ade15ac7cd854f26ae121a781cdab26c22ee2757cf0324523abc13d90249e073c0c350808304f64c3c2a78b4b052a0b0432288651fbe09bc82e8019286143367c384b10c1612342b78fbf0f3a1e6c39f878924fe10748494fd5888e4b12558c52b10de212c23387bd010a21c47cd943a8a5f01242de808301ce14bc866827b010e4f4c3de86a310de4ecc754452f956214bc757c6a31dd245ec6d5452f8a5e472a558cfd5156209dc7da82c10c8a3aba558c0870f7e3e6c558917b287b04e47504fd59b4635fc2808fd48a5f1f0c3df87bd103a3e6c437930d0a5e368c7508ab103c22962a1dc10327f14f4e28190249f9b060c6bf45bda7a63f340248ce319ce052405e808308a6132488680791446003412c82611f5a423473181ff02fa066c45a88a3052a04142de53d380923f340a484c9260f09ec9e985849f9b0124a0280491f9a50ec35193071d5150ee78180489f9b4f440248fcd280950be7f78086a80b3a2490ec18324393f360248fcd280a3a8477491dd177150167e6922900923d9c3518fd51d513f360248fcd1d424c1e9b093b29f9b3f3402480830a021a7c160864509924c1ca0293e186460c947e753079cae3f5613d8ab69f9b147c024808305823f547e68ea102f248760428fef8f7a21bc9d94fcd82a23d9c3508865083e13240e3814524393d9e9b0930c956f171c7d04823831e08023f8d3e11fdd047e28785aa8093047c41180b7009234bc6998fcd00161fc40d080ab033250bc0ff47f18092047c4118fcd27c239ec05b858d15c2066413b8f6701da05fc197815b0fe21fb409a8ab69f9b047c7e688239c02012608f8049260e1274a1d8fcd0016004401093e1093a50f428180b7092e12542298dab1ae2368c6088c150d4602042c68f870c16180c28e8f43253612342f98fad03760a5c2b5814b104618cc27d8199115613a42cc8486a87f4f446d15307823e0124a2093071f9a002c9f08e630b1a338c67380b715c2066413b8287287e3ac2983d43d016e3f3400593e1288a1a8c73f8ae10332163413b82871dae05fc19787f1145a052c98354458a0614ac437887510962074998854f016e2b840cc90b304ee3bb4057510f82fe443a9f0c00b001a02dc0dc818b27c1510608f9441009150eea1d8d8aa88715c42c15441a876305460880b71f9a2b840cc800d001609dca188d710b1a0a1c6ca943f82fe0cbc3f8814b02864c1c82b8b1d015e15e485947f182fe03b40ff8207034210840ad87f10fda20e43eb83c9021e4b763a892dca87b02dc7e6800b1f6950ee010942d89924432024c11f0092125424e8497285950e683b814700f150b66218c411aa237f405e814900f23d0c94d82612859416e0c790b320b5090e2a790ae809337941218049023d50de9318584a86721b4437884b2662153c4388aad9f3621545564f878a3a3e1a024cc431882140ca1980470092012c6fe93cd0d421a8c7028fbf0f361e1c9318f270f621ebc425885526624ae42a785630afd50cea1986a31c0a0b04702851f0d423c0405781b903ea3f043cd8775286b41747ef54338a0614ac437887110963e6c998854f049e3c9c0308dfd285704d4a15424384863542a18c1b9211950be0a5814320ad50b60dd9056a85712c42c2541382ea42ca983d3a7066e1c4c2d252c58eea1e722fac6f10f11090e08f80bd0292090c14a8def04f20cbc2dec4c900f22e2413083348487052405e819b2589047e2de8243023e17d49838ec09ffb05ec09c832f1ff94c1e7528da7049e04e403087b10faa1fac400922b1cf63fac03d8279065e061411280050211493630a84928beb380408fc2430b7a047c2fa508fa83a4cc239cc2970d2d047e08f908f1d121ce475f93b30a3a012c22d8ec50a0a21b443384b1091a))))) (q (q (q (ReplayFast.packedGroup 6 0x409280dc2070246080a802c6d12639183628d855d0aaa190434d86990f06183437d4fdd8d9a146c3038fdd1f1e0ad47794ff9965a1e727efc54f16953f763668ad89ee70c5c0b94eed8bb611aa62bc54f17834adc2954b91896a4da2596c8f10e1e18c256cc6070c5d0ad615a87870d2d2a7e93f820091e318c431785cf0be1232639f841d0f11218e28d86071e7d1eae3de884b26491a2612293828d071b3431bc0db206116e626e84d70a7516b62ae8f728b1713b481345418b42169c2a781751f0914be365863089a310840f4447f89da406a215c2751ff2411a077d05d1191012612793db239500e607780391d8100ee0c794008073012413d8049010e1f0c40e80ef007200ec21593d11b4e465428e804b08fe3e1c258860b091a15bc69782bd1dda1a847df900488ff424c0d081b9119a39ea215c03b007203bc024808301ce369c75281391e8606840c18faf0f821fec0f1842900f6108494d8297049e1dd47a486a10f3910960c7859322fd0cb6478805a85bf14242d5403b807203bc0248da722f63b9201cc0ef009200e405e803b1e8606840dc8e7b026f09ec466403b8072052405e81cf007e014c077804900fa114c6968d311a5e34cc77285090992443403c800d048a0964130827b1f5a47047e880ab1dd6137c14b905702264bbc2b1803b01121f0c3dd87bf103a201c42a8211026e0b7ca188e7a85bf16ac335916305bd04de3eb850908fe12140018001044e08942ef85dd08c60cb4085813f0fbe218c3d5403b82ea05f40b68e7a807303bc75280390966147401f848f0c160124246856f232a03bc697803b029a3ebc3dd8f0d245639ec83e9424807703bc69780490a3a12cc01f848d0ade46548e587c30f7620e478681372126415c130922b007639ea09bc04901de00fc8e587bb1e1a12cc28e848f0c1604dc1308424826f06840778049010600fc8e587c3107209ec69784b30a3a123c305919500ee01e400780a30306233473d8fdf00f60a54214832f25860f0a090c1792636096a01cc0ef0092020c75281210072091412c8261239609ec3e187bb103a3c342128eeb1d4a48ac73d8fa9026e01ec14a833505ce0b741978675170e2e442098450884b34cc69781a120fa39ec2c69406807303bc77281211dd6142c0248ea51a6634bc01f808300fa114c0c18faf0f861eec3e088391e1a1fec9158e7b007200ec09a814d028a109409b81e90b5e208413d86331f52415c03d8295065e40a413841378b2604da212c5931d4a078c09bc421085201ec3ba81950f2e45840b7403b8b26060c2648077001a09ec0b98b6f071606549fd807a8073114c024807d01de04847758ee50a163a947d787bb04221f04786922b1cf61fec3df81831a6634bc6988d2d0342070401c803b026a48e40f1822f084210ac214842500f61eb440f8775032a20b445c87971f321cbc8b08b2c807703bc75280491f5e1eec786922b1cf606fc0d0845300fa04847758ee50a16084426481370f821fec3df884d10aa1f0c40381831a6234b423080792622028c2b1857104f6150437286f50be218b42f984850006000401d846b1e0e08ac08281e3059e2b62108c6370b16208209bcea51f5e1eec42a81831dd6142c22988b52202479201dc27b010a1efc3eb87c3103a1eec03e845308c6177c2ee810b21aa043c43e8137027600ec11087a1084a0a7416e4121809203bc7528d331a5e00fc04184610a3e13248e587bb1e1a13440a2922b1cf6414c16182591fba08445e085f10dca1c5409044d1809203bc28f808309a240f2292c59302e513468e587bf109a1344830846a89a306847528d331a5e176c5e0825904c241f490c8e7a84b705e490b40ef8a5e12740778d8b01de14bc24a803f0a4a14748ca848d0ade096c05e81491fa201e40de8ce320ed096e024852f092a03bc12d852508a6147401f848f0be612342b1807d1d8a3a2428285c7030602143e187bb0f821ef445088670ff621bc8ae86a118ae439c26886890efe16e49af879a8a4b03bc29784971d7d096e2978497244603be2978497093a03bc351825b287e36aa12dc0ef0a5e149429386a3092e1254024807d08a616b428e825b017a3f440dc91cb0f76219c9b884d10b1a2a7c73f425b8b5a14742978495007e12342b180ef0d46149429386a10092096c75491cb0f761efc433884d0b7e39fc28e803f091e182c3018d3d091a15ac2b7919508c21a0c243814d247241f4a068f4325e63c0e38785f08d07147401f848f0c0634f4246856b0ade46542a7846b0bb618c42ae90770df61d84a06425b8a3a00fc12d45ad81de1a8c2978497092a3ba428f8683029216b47e84683809214bc24b80ef0d463ba48e587c10ff61a8424a93730a3e149c041903d034216b4750851f1a4a348c041813520a607940bc8e768b5b4c442c2812f26f503be024852f01de1a0c24a851d0096123c2f9848d0ad615bc8ca84970b5a1274a1f8c110a06180c3058dab23961f0c3dd88a11e1a3efc7818297057a1a1c931877f0b0a1e5c2ae8b009e07424c0d081b91ae220ee2c691768d0701242978495092e03bc2d6849d1b4516b605e814900f209142d685bda5360a5c7a445ad848a02f401f8d231a4a3d2412c8261052e4d42077c0490a5e125c24e8495010616f407780e71b4635fc6d5929b009614742478505052e) (q (ReplayFast.packedGroup 6 0x45b48538461007e02bc05584e10d9a10eaa2ed2c1010d10ee12f8079028a3c7c189843b04ea32040e3816315c623c2585cb0d15ca16cc585545984fe35daa28c18902fa35a29f8c5550a994d9e1559366a70b11a4233864d8bb6153c32653638d860c3ca3585e31df218ba9acd46f00f54cb61978b1ca64b14049524f638426184207fcf63010e1efc42684690bb651e407f4055844a000402a8108a57b1dc46285219830651427b1c0ff116b09dc69d477b89f2197c97193850b4d03fe07f8b3101fe1dec12f8f63116a517c752818328c2479245acf6308a648647528183116a153c95e827f00f54af67d787bb1e1a48ac91b8e7aa43303fc3bd8f632432097c92487bf0f7a213443784690722176ca2e52499f5e2df4749521981fe1dec7b1825f249252043bd850704ee05d40c1817d1cae4af490c8848a57b164c13b932d0f764af4992532d8a0e09dc90ccf112431492628382770d420e44437886d0f7a3c447d7808502ea05f472b92198b263ea4a2c9101872e4d627b1d0a701fd1dee3bd8e4716631b3c584c0d91fed1dee8538e1f0306097c7d787bd23ca21bc2ed947e81ff03fc3bd8b091afe3ebc3dd87bd1e2221bc9d98da70d9e50cc8fa8da2961303fc3bd845300fa00ac5848b31010e4c3c3dd87bf1f36213402e8dc3865a11a2598c6cf09864cac88081751b864922584cf630056467475291010a0e00ac8ce8dc302fa06242338e571d26040ca51915a8ef7358470f919d00623ebc72187bd10de4ecc72387698d9e50ca07fc68301fe1da4229807d010e4c3c3dd87bf1f3621342348b090ef6369a584c0870f7e213423485db261e153c0e794911ec6368c25892191612063c87c8d7096132c2451982ff05da0bec5988b1715aa2bfa90cc175031216943ba8d949ec7021c98787bf109a11a47cd87bb08a601f43bdc02b26060cb610b832c8ed303fc6b08e47243251b404387bf1f36213423485db0ed24fe40308f631c851da6987854f026a1614556947c81ff1da43bd80ff1b4e01ec0c49101a202479207fc0ff23ca440413f8d94a203087c91240ff81fe06246ca40ff8a0e09dc0be81891cd6164c6e180ff08cd370e015845300fa214c3dc91e72606085407d87a481ff00ac0ba845300fa153c08180ff0b46479c6e184db0f620a5c004820904dd407622790d68ef7114c3bd819b04ee110c88094a1203a066c13b844322024cb4283819b088609dc0be936308ce040c9f8915b1932528e0d08fa8a6c700ac42488531e221ee49b153f18056110c880845300fa040c07f91e722b6370c3d881a1052e0024100830d0412050c9f88ef2a65b3054096817d1ae14076350901d23ca02143df87bd1f3621bc1c8932d1b4d40760cd82770886440480e94a19a6605f40968e7aa03b1a840cd8277088644041c8886f10e2212c7cd846702fa040c8f38c15025a35c23b4c76904fe38d2096c593033604b23b4c4530ed2384c0be877b9fbe22d23b4c19b088631bc63582770b2604b61cb812d02e21da43bd801901ee4074139521998de31ac43788710f7a212c7cd8b7d010a119c71a81750206153c75793f91f4e390c01490b30962123c3019218a14b429477b549f8d865222a4ec4690bb6421e3619086955b1404556549b834a3842a4cc6c309de3dc2630cc5f18c21beaa4bc5f30c5d525627385a8a927180c64f42fd85fa0bcc1375491810e1ef443787bb10aa3c44a328b8ea8bf021c3df884d08d2176c12f945ea91f3c4442a9464a91b083c13a433f89620cfa9c2c1752709522e859932aa913176c7b854878bb64442a42c5db17ad520e25a848ca4ab0aac92a5481a3ca176c640547fa8da32020eac1d503ba456aa3ec4b11c8551ee3af86faa8f31b0ca3bc4f91ee151d612293029d9f0e443508ecea6c7479c2839363013151ce3be84f90cc951c63b9879c9d9f4c0c76790d29e2f00ac98185070722026c1228f16a8df18fc656546d8d421adc87d8e4aa8d71b0c8a354699e22434a98cc6c32631519e3be864c8e7317cc39c54659726518e2d98cfca8c3176c3668c80a8bf40f4a2ec6a11901516e393862ea58b1114962545983420a5c04e54578d6e0abc1875455848a0c5295ac1952569514e78a867324a550ce28a9432a8a306246bb544f818e511aa26cef3061d512e28a847ea8933bcc318544789864c7aa22c4ad0a2a14e2a20c2af1f9d50fe36784c30a7114be261852ea86712b499554259096040c2335407810e1ef443787bb1e22141c86690e503b22e3a780d083002a3c02a02c18301114fee3668628a15f42bc02d53db855a424a9c1cf4d21ad4dee3668630a34f212c8d341d18a0e21bc43688710f7a3c447cd808521ca07448f351f78a1a00dc8fb809a9ec709147b153718246053a777ceef010d4da689b80b1002a138413a50fd889e1b3487e536190aa4ae29afc323064a09d29abc2ad061d4d467e38015056e1a7c8c283231f9d4bce2888820a5df0a0484152c38002043a95bc5f10c5949860c4832f160948a600a800f00e5488e0228490a4331da43bd907b0df615542b590b30a9a004c24651dd8c06213a8e0c4ed0b4d46660c4807aa2c703b43cf515b8056498234bc7250d2d44360be8e10a2030c8419183ee86170a0418550e7895a466286ac4b123314336043906523cd414e2ed91bca08f1c943cd503d8a0e) (ReplayFast.packedGroup 6 0x142c601487390e623425d5c2b70a3e18e43588698973730dc2858c47172b0adc7e74873817e0d2c1ac8323064e164c0a0814f02e605d40c98195034221cc24a8b9502ea171c04287c10ff607940f3813908422fe45db859f0b092e5605f8bd9093a30c459cc55b27723102439c5c70a063e7c5ec813903ca1fec43993b296530c94193845b22292c9e0c98140958700fca524aa996720ebc59348d199422ca455485c706aa0d2c22883a106460c8454a8a870eea2b0c39a870b0eaa234445e8321150e2b745604aa999422ca45ca8aa9198e0c8c19085c7152a2a1c5cd87350e16432c4434b9b8eea2b0a554ccc706460c845498a830eea2aac39a870b0eae234445e8add15512e566508b29172a171c5504b9599422ca42e3832306422a541d18a86966b2a5454383a3154128be1918321145e28b41d18a3096532ca465085c7166a06740a08c7d02ee2e520a0c59302812e56650835506b231f40e381a515e12cd66508b290a4630a459a84f906d6486c63e4b299942171c5944b3581c6039c01c8f8d199d2ca6663835506961144191832129b62ca45d78bbf075a0eac59a8ef517352ca6191832117862eac1db83b516523bd45ca4bc386420e8c1d383a517163bd458f4bb786460c845e394dd17860e8c5db54dd86460c841d483b917552f1e1918321175e2efc1d78bc6a9b7331c1aa834b08a20c8c19094db175e2efc1d78771178d536e191832129b62eac1dc87711785536e19083a307521dc45db54d980723c3e27e80211e1d535e5f886a3183153562f48c9ea42f05e490b54d38842435aa68c7f503c9485e786811f000e485aa67cf4305ee424aa66c7170df5532e0d093daa9933bcc83554c7883e424aa62c2ad29870a0426854bb8ad64c6283ed07d06ce0acc05954b58d424e0a5bac5e916e952262b1854ca903137c2d4543b848a4fea9f8c4e90eee46e29acc8bb0e55142e764850aa63303dc9f85101a9021efa7e6c4bd26f52ab643788710f7a212c7cd808528764cc245ac4970ee22ab413b877a8a174d642309101116a142c9ac8fcd2631516636692c4a63302fc25f8d509f9b1b0c24b80bf097e2f645ed948518a12cf6018849710de21b4438884b10aa3e6c23493f700ba176c2f982450c5112fe0188497097d22d628593591bb222d424b8dd9296a1b0c27c8b3d1ba20cbca448f3498a31dc427c8c5124da197259ec6c3184e309455bc28f26321df465685e925c646e42aa93168a174d64a2c94bb017e01f42858ab704fe2cf47e68d952116530635092c4967b125c59e4ab7892e142c55b54bb892e4912a2cd359297602fc6bf86c3298251bca2c54c1817e125c6bf86c3297f4c3c043854f0f7e21343b88469297b176c62854bb8062125c03e8455297609dc13f94bd1d260ab42688e5702fa03b404291e50f7608643cf54bd8d8609dc24b87710ef552ee24b8aaca97312f431554b78ee24c5c62893fd8b1e4ff2a5ac20929454d669ac84bd0cd202fc2ad94b4a9430694915858d294152d636685850af6049c0a7834d070a435aa59c54f15e952c61c58158a957171c33654a78d9a1e729dcc4bd27714d66a5593590062440424d94a71ba604e402d87b50d861fec3b8879d084211146f481850b8e07a2a53d3330d8613e4a5394afa8de3a329acd4ab017e352c05f86c309f21dc43ce844526b2363aa55ce9b017e367476f8df72667126c9225187a30e4cca880cec92201490627e9240a95312649225101a20252a424c80311eda52aaa56c2851a4d52ae752919d1c0152a605f8da71a9e322c05f8da709f201eca53c6c326b309fca518f710412176c40151019d923b7c05f8d9b1d3237d43619100a2db0a146795101a6b2060c09c827f26660cbc3df87d71ffa0444737854f1e3b164c98b48d789864fd2268c593032a4402152c713067902fe05f84d1054a45b468a47f38fe648aa05fc0bf007e3c72268c4d1007e235ca52c45900463ef246bc2a511ad51de0dc80ad09be05ca46bc3231a2205661428158911306045b6466d8b1a06940bc807d0a1e048404280070f761ef443388d710de1704336915c8fe716fc3f98888a35f138426a91aea8bf48e4039532d92d608844bc44d19d921342974c185065e0422268d0a7017e00fc78e825f054a4ba48b68edf1d3637dc0e9818328ee3ebc3e087fb099201e409a923905620c4c2e384d09e3f0cbc115480383120cbc4018088947b097c7aa42a59d92429c974825f017e28f48b682a5218637f424b8e00947b45b4152803f017e132403c8f1f028a28f415684e10156517c13a936b082e071c0b18dd91bde447c99654a3855a4632a50c7eb110a1702a40c84d08d551fe3ec8804a8fb4dac03c5477807e02fc15980ab08220c4a185c2ad06154eae69e8d3f06cd081e2278206a56f32e465e83668c9b1ef4425808508d2119c0ba864c967b060c2828faf23ca1ef42ed886f102251da58ecf5f07e12c5e3b8879895ff048c0e342a589920a92408c6a10a5510ee007918c86d71df462242a5a14e0ab4230843b017e00fc05784e10156097c03c8145029a3c7c9d580530592025c8b6935f28be09d495b833525da458420b8367038e08bc0b18b1d167a2c5c57f836b08160a944088252a8db0014115546b8eea3112a30c46d14e14ade39386df0dd64adaa2fc28104dd10ee15680bf092a))) (q (ReplayFast.packedGroup 6 0x2bb404b845906ae0c941ac8327003e2ae40284ac391a230a2534c0f314d22b0c6358ded15da2f7a6f6cded11a2307a6f6d3c11bda2ae627a8ab89bdb014c6f68f50958703cc8558ac29ea32a8c8c78f51143942ae27a85eb2155287650e8cd49ea3126c122808715621eec350885527ee17cc5594ac381e611641928327003e012c0148ac301e20d5c1a583211822348c671849b04c6093c02e87b10f7a472c62080b71ea229440cb8b39865e33fa534cb3901e611641928327003e012c4398d23017e30440148a6904ee4b2c7648c40a597140424d90d3810e432e3dd87bf10aa3e6c240805b097a158c09a858294d302fc0798873182211641928327003e012c691849b01e2030c43f84bd14d12ce64398c6a957317ac253847681e703cc55c8b39152631aa59ccab9004603c419183210a0e2ce45498c1104da434c3e487bd2396021c0428ce304ee05d422183ee84db0c941918297219609b414f828119c52ce655c80251526310255cc025167203cc55c93c518d50156001805495732ae47e6c27b04fe331c4398cfe95732ae428380870f763c4486982971f9a452467f4fcd9572141c04387bb1e22434c14b87bf0fae1f0c403832506460cbc0c48fcd244a08941168495000a176c087854f25ae11ca7e6c189065e021c3df87d71f9a001408781090a9e4b2609a84bd0b093f3655c824f048a200c2ed92351f9a338a91ac507010e1eec78890d3052e452631f935e98330a5c9f04ab981e6008c012800b17b230445fc827f010e1eec7888ab917be0c941918fcf052e211c78a8c0295730d5c1aa8873099f18fc163935e81e7008c01283570696133c5ec8c1101e6098c5f891cb0f7a21bc87a8c19177212542f58ab8899f4f14267513f86460c9ca3b511582fa4c6c8bb4fe9849e3c8a7e3c1b902d532e61ac857095731afc3184ab38bd652e2267c025001603c437b86f306ae0d541a583591882133c6718fc701864eac3c490c51a46184424d887f156212f450fcab30ce22ae243fc325064609dc156826c899f0094620800b04f6472c12787c30f7a207443784cf10fe1a8c09a8d3d0092496424d8d2290ff009462091cb0f7a21bc3e1881d0696008c1ab82c904c6093c13d84cf0d4212f431884710b09133e07888a905c2348c14b9093034206e44668c9681e3148c1ab834b06b203c416484cf10fe3fa401c8cb91a222b0c0738c1104c6053c1278a1ea1eb0c9419190f49fd321fc6358fe9052e21fc07890e3853e432e19283231f9e34f27f4c87f099e03c41648aab04ee310465c8c6b0a0e3fa43518d3d20ea1f243de9404a0eb31ac11f90d3254e30427f4c5071fd2021c04e87c30f7a207443782e303b614b27f4c7c90f9e3c443de881d10da022417181df0a593f963c48792972b3bec3174b69a3ca021c0ba92de967713d42f5865c954709dc529487f90fe2a4e1448a53864a0c8c964487f81e20b2435f83550696114493a48158d7e1e72267c8d12242344407882c90a4600e463586f70dce448407884cf176e32e42f882c90a4600e41928323155609dc1438d23092e00dc67f8429102a3f3c14b8f150f9e1f2c40e885905ba2cec92944cf899e0a1c43f44cf899e21fe07882c916d22aaa267c0f122422e5426782c906aa0d2c228835704c609dc1458cff049e0c8c1908a5114a60e8c43f44cf85920d541a5845106ae098c37b86e706422fac5fc82790852299c2678a9315463b3e32b85f098c30a2c01c4b9581e20b2429180e516d3234407882c92242148c01c8d1095cf2b9c0468a3e95570d5c1aa8325064609b41398645058d2a4e191832115072a0c54983af155520561ab835506960d649d58c6b0d460a7c40a4afd849e306250ec24f1805205621486f70de61b9c37c904920ea3f9440a8f110136287463048d1864a0c8c965487f86460c845b48afd011a2952267ca5504422a0a078c8d101e221fc5ca84ce8e7b11640128fbc899f31ac267873d1f5d32369538d068e7b3234267817925f1075624b80fe83a3020c283852300a6126c06f81d10e7a14a40ea8084991b2f0c64b4c23a402021a5e1c35506b2072c19183270a492efe7f48172899f2efc2678b2709f62f0c3d78c231daa2f92611cb27005604e482f8fa7092a4ec46434bc3964e141c78881ab17852f1e27d8ed4978733f48728c8d176e2f925dfc4cf06aa0d6419183271846164c0e58172976f008459444cf988213ec2678ed51821133e91a84cf092a12742a7916b1a212ebe192832328812e6e7889420972b21cc4684a1d892e3e3462d487f91a232e4439c32506460a14964473d8a0e1eec3df87bd1e223e6c4378ece81e3234407883250e791f9e3de884b0f7244fa39ed4a319711c7e09a8175229119b62e08bfd0936341a2e0c49d0fcd03ce19294a281e32344291835506b221cc0e380f10172438c7a180f3034a32742858c8c81e73d0c5d780bf06960d640a78139143903c61aa8359038e171c28180bf177e03c45db832506462e52078c523064a0c8c0038b9b0de60d547a194cf21260adc17a8789162e3102003c58d034a171c281866d024205e400380f301e202143dd87c10f7a3c3443385ab0ff621bc0ae85bf0b821cf40f393b307fa1c7c24d88d910fe15a25dfc0bf18462f940c18f9f093a321c2ad93b9192d2ede2e38c190cda2f625d7c0bf1832) (q (ReplayFast.packedGroup 6 0x295627c877116bd293e28e923e83a3126c0e88277280d28ce06791f8945f152c09580f8943f064c84c481985064a1a39ec02b275d0c9e52f8a5505a6293a136c0f11a15055e90893f681e7012c28e848e809303cc0ab8049064e09b41ab834b059223445499149186233bc14b873d17fa098c1278f490d421a8c40c8d188e7b472c3dd8f11052e0b241ab83550e7a316c1638f1519191cf68e587bd10de1eec78680f10de60d54190803f017a43d489f8d190a061e2464386a30b1a45dc1978a90864f01240ab80f3064e2344618432782ae2a8c024815701e6021c3dd87bd10de0c9c62d8507171e1cf45fe8873199e2ee468c92a71a0e2154788803728c6120239ec0f302ae0124193923518b50c9e04387bf1f36020c1938bfd004e0c946838f23049e09b2193c0870f7a21bc07880bf007e02f4667913f1772321c4668d1903424b1a136c873199d01260ab887302ae03cc13680490e7a12741a5835704c61a8407883230642287c2588a2f0d4618c431785db0c0e11a457e885316e21f1419783271a0a311c3b9844705260fc2517c4b10d4212745198630943f1cf424e834b06ae098c35086f7143e184451786291467176c23488530f8a0c9c5614a2f8dee0d5c308849d0d421a8c6948f27290e18a2511c77d1d5d287e31c873d093a1a8407884f915e61dc432e86630bb609dc23488530f8a0c9c23488530f72287c1978cc71e4e33d250fc46910a2201c116824f15851cf61a5835704c61a840788bf129ae18e440c87711f82111c5fc827909f219742ed8b690e79206624a8ad90cd9170667590f518a50c9e5518086809309b40ab80f3009220642e088d114a60c9c13b9025156214146944a1d832e4cda40cc8d11032289a467c49d1772492c8824819804e0c92024c26d02ae03cc024873d093a234487a8c29276a307a39ec8d117b10c9e5ec8c29279a30da024c0830c722a8c01380870f763c443558049204a1254336849d269243448758bdf0052446a024c5070a0201248758325052e314c5ef824f1e9101261a5835704c60c846018cd5143a2dcc2e0930f020a0122192c325064e116c40c426d82ae234439e800b04d921fe27c85db113109b6467887f04da287c24a80f10df20d6451392a70ae23f8250fc5071546021c3df884d204a11a42ed86a1261e133e2a792bc84db234443f88d1099e289c9538a53229209dc14b826c899f0d5c1aa8497186e4a9c26748cf91a203c419080bd227e287c4678149099201e45118497186e4f447c38c470c362a4c3518a8d065e30b2511c0f106422a14511832f020230b40cd8a32919f2a8c04387c3103a03c405e913f0df20d644678149099201e4122944327a24a6c64e82970d460b82467caa301e21be41ac8a2f092a0524467851d288528be078930f0a9e28bc467c8cf1fa128be26f9316943f03c405e86f70de60d5c1aa8c2918fa2a8c46681a109923f447a1851f19aa33ac3c48611092e287c558487f98a6307c8e587bf109a289c078814909924a9c62f849720c2119a39ec15711a203c443f942d01e2307c5518b2918be125c39e4a2786ae0d54267487f82ae2a4c283815711a2294c8a48b2904ee0a5c1368497186e33d4043832f03121eec3df8f110fae026c0018001100620ee231810e84db03c41368c370e7b4c3c1f7c54f220509b60788f150f921f2c425885908ce2e4c2a78563029213242be415781e2055c608826d212e3102136c157182203c485380f31a22148c0ab8c1102d631ac283835706aa0d2c1ac8ce304da2ce404391cf0f861eec4508f11013a41d49d582c70d4614b49af86330b6a1a120b5c0bf0071055e0b58c4101e634440ab80f1093a03fc06183ef02ea02143dd8f0d0e7a21fc0d0883a90ff05ac62080f31a22055c078849d01fe030c1f78175010a1efc7cd91e50bb61bdc1ab90e11e861844691943b1e451cf607883272862325a0abc52319c600e40ab8c6b0f76141c136946887df05ac62080f31a2212740788323064e03fc1f78fc7192d0fbe0798d1102d6310424e80ff01e20c8c190887f010e1efc42684690e7a33fc221828107dd1cf61908181145a28bc514822105f2289a0b5c73d19c605ac7648c6a82d703c439e8ce3019e03cc6888507005605ac42488531e221ee404c8fa7034204d4883416b8056141c07880f31a221274998846914d202640d0816b035e325a0b5c323064e062c0b54a69805601fc24e84530f963e6c7d39303042e03f43d1473d81e6344424e8523059200e46358507005609b404d87cb1f3608fe127930282af3d4462040f394d237b40ab8ce304da141c04b80f306ae0d64279823f182200ac04d87c92462156c3de805124ce168c39e8175010a310211fca691bda055c671826d012e03cc07890971652310411f87c90f7a3d460438b3984ee2aaa136c29721c5055e0ab80f32461055e6f680f102ae325c0a0c18f0281055e1ab835914d2025c0798459064a0c9c00f80511bda055c9138c4082af37b47a8832106462ce45408a691a4600dc22a850701e2055c3dd808704ee09b47e6415780fe3c4404d8099052e055c410863326bd3d46534809701e61164078835706b203549024b399bda348c7a882811bda2ce27a8cded14d2141c0788f4b18822ce4136c03706460c8422183ef02ea02143dd8f1104da026a6f6ca6901e6) (ReplayFast.packedGroup 6 0x1ec4728d01200a3a4a680cd950056073c8f587c90f7a4922472c20700f603649d646899c6a081c03d86891da223946ca80cd212a05d483a8e6b0a6e03b428b809f1dae0a7c76a8eb091cb14348908ecb093223947498cff835604e48ad48e5840e01ec068931e8e97062c4724689840e418403d4439849e472c78387bf00064dfa103c2071d9610e43448d95004648c2344c6891d2610e41038ecb094a432c71a85c7209e15ac28e8d0119fe156c91893b115ea00346f78139000e33ac73581a10b2605cc951874b2159432e21c82071d9612943448e93276237bc88f908f83564e4a54ec44f0f391a261038ecb09e610e423d908f1bde1a2478690cb1c6a012c8898d950ab649ec735858d22ee06847a1909301860a5c758824f1e922a743518ed68d13423c6f787bb040e3b2c279855b24f61a22865d08f1bde081c76584f31e1a156c93d91b31cd5423e21c82071d96325e01292308873081c7658439224237ba442d0b50b0910e621c8ed10a02081c76588851b2a126c0188aada1960212442c2071f1a3b2a21cc2071d9610e40be8e6a887305d485d4207840e37bc21c886f0f7a2ab4042443988723a4c4428d95093a4eca556c2071bde10e49764689845239aa21cc523110a365486a849d040e37bc07f80c31a0233fc21c8e6b0b1a445455681a11e863b42103d0cf1c6a1a242828523110a365486a908f1d26033c64b8e6b093a06bc8ad8199026a081a867c523110a365476490d48d13148c4428d9521aa423c7498d0119fe3b5c34491851c691a264428d95093a148c86a8ed7219e11a435b8688a19f22146ca802b093a325c735808108a6433c86d87cb1f364c0c10b915f81da0022867c7c921b51a264428d950a4643548478e93019e127442488531e221ee42278688a1471f2442b9464a11f148c4428d9521aa325c73585c7219e068c9274c97910a365464b8e930a46435424e915e993b0cb402e4c97910a36543f88e350056141c0c5852321aa033c24e90a31096423a442cc9710de1ef44428eb1193a472c6f74c9d8a4605ac71a88851d62325c4368f110a0e425c74981ab19fa487c64e4885992e21bc3f588850a4605ac07f8def0196425c749934f245639aa64bc52302d638d444293b31d26141c29590971bde03fc7588c970d46327676892a71dad2216291816b1c6a141c2308495092e3b449538ed7254a3ac4913825f1d26171c0d58c9d0f9221bc442809d0a5a19d435085c30ac615ec2ae88f0993b4a9475892271d261ef43f58faf245637bc64e8e6aa54b125c76892a71dae148c0b58e350a0e1a8c9528e9303564574925921ea54b148c0b58e35092e3b449538ed7053e1a8c1648045092a141c0a492e11bde228c8e58f4921f21eec1228e6b1e2201dc90f800d0342423264bceb10a4605ac71a86a10d46325c76b524f8a0e00ac9279006a44f12748538d94a2bf457c64e8d94a2bf04e47648e352283141c0d5915aa19f3b2471a4c97892e00dc2839141254a21bc43687bd10963c4423380990a9e191486784d523d606bc7498e6b192e37bca098084a28343b42e38e92a1db132424b8149262216142b1854f22822e4a7c0c69b0d2a0a5c2f98f80a1ab3ac403d80391c6a43548af8ed0a1ab3ac403d80391c6a12749138bb91dae141c29586a1005643b43e487cb10963e6c234805d0bb6091486a50ed9e660a5c8765227805621c47cd93bea2bf489c8af8870a44f12748d3d22727ee17cc28392b9254a22a42d986a121ca10f43e48245234e18a2913c02b10b621643dc87d110e2017479982d111512ab603d849b0a12340467f8aad254a4d8473594071c6a03fc75894210b66489c9595421a2e633f2a03c43900714d8624d85090b1a08a488a87bb0b664d82a02c0d3288d406691585c702ee04e480c53e1895613c435c5113817a444a9eec49729211a1624b8ab08bfb535462845cd8d0e1a142e685fca13f3d3484f53c1899218ba9dfc24f00b94ebe2f194d4a7570a2c3325323804a2ae298dd17d22754c4e05c8038a48f14ac92391e6a5f312f431752df889e529a96bcfc5008e0adc35b9313289949c62588fdca27b3e6c426913d26053c6678c9302a27f147c89f46898a0e00ac04d8689260541fe7e2907f24e13ce62ed8f38a5970a2c31f809109d2003c0b48272a58f211c0058ab8a4d7140424d926aa4cf03342638538a47f08248525235804a4efa913cfc310ad4846262928aa40b138432e51d98a2e3de28a4c5151ef1451625c853ca27f3ed432282c1002a005c27480b11f9f05a47e7511b89da4f72883c4ad204d4406289921ea1c702ec46b50d1896e4ec2855c519264541d6066934ea0c31454256847e9fa3125c2334fcd81ae131c98f4fc79cba06bc7124fc1801a004c03a4fa7882a09ca7b0c41b058d324620d8c909ea344040444deda28a11aa530ca610135086e0d0821a9a0f176ca394d05850e3eaa67ac0b7212133ae0c18f611f5d3276065934e992f062c8ec4c8d9d9200e263ec1750272482a61bc55b296d300e3b892e30b4d2fe601c80e097bf0a4c2374b8f8f92215c43794530721295e0ce8a5696e712549d84b5f8122003c77b4b3985261dcc5af4b298d4614142964afd834633f256cc0bf01fd2b0e13d827f1d55049613c8124952318ec2ec4a69858243a252fc0af083602b239dc73b0719)))) (q (q (ReplayFast.packedGroup 6 0xc6e18d8d83096615a218dc0c527da01ec24e831b1bba22dc71185bf007122de06293ed00f6204624e866f827245022b4c0c527da01ec02285c70ad23774010934f116e01cc72d8e23026a05dc0d18bad29a115a606293ed00f6114c23d8ccb1992331c6628faf0f763c3491592a71cb63acc2c985950ad2081c71194210aba4c5a114cff7018b08a475580c522423772306c49722ed08a60628ddd0c1a02d471182291f3e01ea306c22900f6140c0628ddd1b06090c24e8ead10223a0405b8e230c1a44bc72d81af2856456a306c8111d02360c0628ddd016e388c015807f0452090c756807b093a140c2298ccb198e153c9988849109a3c444388f330132401c29582970d4216bc410866f0c1a3aca408c22904863ab46c1807b018a37740e780e50e7616fe28e845b093a13ec6658cc7276621bc42593310a9e4f9c72d8593032616549f885a8845303146ee80d1019a3a046c190d101ef3aac8a58cfe818b03147c685be818b020c6c180f7018a3aac1148e2301ba4f1c46c8e5a845342ac07bcd830106332c663807b01ce038461b8eab04862fe4281849d1d5a147407b8e5b02fa08a491d91e50f7a153c2ed886f10224af2062cd83010613b4062946381ba513628c8f78818b03143d545bf8b7e035c0608e811c4641847569441806e48069008fae8b7f01ec2df8ead2116081a2dfceab00f6140c0418ccb198e12cca208e8101c6171c7d78039209e1eec2b1856b10ce16fca108e5b0aba3c72a20c0bd1c463e7ea208206986f3e3403d8d8301ce03846ee8ccb198e3e7c9e3855b1cb64d8475684a501e62bd43098c37040d3e7e6ee8f9f09363ab42ad9207040d3e7e2818f9f02fa4f1c72d5441a8823ab424b80371f863a0484b908b1bb9510623d944d1b064a9ca1d9440a89b00ac24e8fc31d024c642a7933110923c4486d8bd31cb54c6624e802b1f863a0427c927b1cb6236498c8ddca8833a047598453199233142b48ddd0042102c72d819323ad102e229840aa877425c6ee942d97a6095472d542188b600e428e94931a014b2e24d8f9ea117422c5768eaaa117422c0ba817d1cb646c62c98e92a117125c03e8503211648ec8f286a121c7153c2ed92bc8f57377471188d91cb61eac3df884d09da49ec2a7914b08cd1eae46c8e5b005614446658cc7010a021c0ba827709da49ec2c9854f2296119c3d588490f92438c04d855500320a5c965826ea29712648308eaca1c73c448d8873c9fef1b047fb4cff863637748a58ead19fe438c7114cff8a1233fa8a5c31b1bba452c8ff8e22a29702ec9f6431b830604e47d791e50f7e3e6c3eb806104420c6a25fd447048712fc03d8d83048622a4350914b1bba066403d84991996331ca1093051c4600e48be86d8a8431a8423384690a9e176c95e82068487360c03d8501093200c4437886d10e2212c42a8f9b08ce4ae4121805aa29701f403d8501093200c4a1087b110ae016c02e92b9026a158ca1688530f8a0214043810301f608548a5542d9fa2153c2bf54218f7a212c1148fd11cb6153c93d84f9040d50663359326897f360c74084bf00f549ae01881390b8e49aa924c59324913e0601b850d1f01504e06385191e6d4df627d829126fa448e0079122a81f008405a8090a80f06ac88053058a0e21244268f1110aa21c467e930517254eb61579042846f08dc00f4c818d7e32029ccc6af25114e3e35f92a4a6ff51b408744cb89de132a98fc239058d3cee28f8f3aa6330664989c7710b49496e145925aa4e7136c93952cb8c8e1a22382c705271e2b72954c63f04e14a9695291b90ed617a432f52a58cc2198c2f485e328f51d363a68ef6a4cf1b8437785f0a493116c28a84e894f30ff41ff8a78a44f0d6c1a68262a43f06bc21e4325816a0c928c0c1792301483e35a9432a3032eb43dd9080a2ef00dc7e1511f9056101a785c7bd045123668d98f0b21b51cde018926a81ef13e42c9943124f6006c07b855d241d102e0d1850701da05dc2e3922b175a21aca5092f70ede1fd439b840b0cfa1f340f292ab23d604ec26688d8a227180c54850e78a0e02142c48f9e91031b043a94589a91e1eea2b4cfaf0f821fec0c185c725521ef4437915d0a061eec4338f1100fa47ac0d5803519d6027409d82a30cde19d441488210b8622042c48568a1ab00640b950cf80f201d4021923899231bbc378857106c218423acc37f272d1b4e11c8c9088631d64369875c868310d41a08430a197146429a5075873a10aa80cc34f23013f0e9d9924b23d53e1e27e92ca9e5f009414591d71e9606640724f01973647aa76bc0b521293b4635193529d97069480c4eb189e2499a749c4f923990c961928f2e9cd70b047804e358d6a439a6f7c4c30b090b7e22a82de89a70aeca0741ef83de134a674c28919d1293e8ca8a4e84d7005c13548b7864a22da39dc0bb2625101e203873a967313f459c4d2f8b1e4c622cac595297534060258f869967002ca0c4bd586f24e62413c123104d23960788cb28e830124697468989ce1d02103c20700f642ac103807b0986081c03d84ed1c6a1a246f788e51a023ac45ea8d959f861f225eace93035614448f58cfd243e00a45ea4d019bde3ac48e5820700f61eec7888d011b2a035c99485371da2145c7dc8ed69a031eec788820700f644148138ed691cb1a246f78e35040e) (q (ReplayFast.packedGroup 6 0x300c6df84fd093a1f24425949f08d10c3631f830d180636fc14884fd1e6e39549de92a904121b0c7b886630bb60f6479a832f1c9d0c366018dbf052213f479b8e55093a18fc7648e070056141c89e87cb10e23ccc29582970d424ef49548f710cc6003c2ed922d08d24034429840d0f7251d41864c039cae1b0c9488087010a05d413b84f918054a469488e511e6e395424e87bf109a11a42ed8e570d8631e463a8c50a52344c472b457f8ab615fa79bce572522359406c8f370a2a4aac263825f050a4d8a948d2cb1e6e145472984990a32381c9488dbf0d923cdc1488be901a6490400784ef012613840ce90a49e6f4adc79b52cba262394295bc6c925124adc25b8e50a56f1b249448495018e034c07f8dbea557145ca098e072556034c06c8dbf1aca4f0c9cc8e51092a4a42955c5171e6d4a4602984ef0106025c07f8e4d01ba1b048bd94451ca54a1603f92f2a48f1bfc9c8406380c6039a8bbc37503be4a4444e512d883644b28b5c1e1085d2c461ed936a826304c4588500d87b2403279ac49d1e69456e12f8b90a24f067499b509d801a05b2257c515095e14d20a3c14700860104a1c414780e601d412c8146a117141c2828dbc99c7290c6714d238bb6396a650c49901fd290e29c8a431941310624c9326948714e454d86370a72513c261908b0a720d5c1aa834b06b2427428a81cb10e6348c63592b7093206ac07f8a4301a6310284eca9b113d422e66d853910e630427cfc4ab091d38d617f879c99b714e44398cdb0e81338e66a853910e6344266dc53915362c2266acf8d19aa14e454d8a2719b62a6c27584b90df20d6429a92f52139336e1a58359029d335629c8ca190e61d02629c63305bd30a6789873c94a7176c1164a2781b64512376d231001649622e0c4af289514e629c85c10092338c66d9011144d14e67cf86ed1852170452982771536145c67184ef1c6a14e406080d718a632849538cd51d6300dc6114e35898e1702376c5c115361bb40788cdb0a2e3ac2376d0970b833e7c1ab834b04c6130c2e091270dee2a6c1ab86ed20d51bde27790268b830d5c1a5826317e21bdc373915b0cd245ac27584f12116333c2f88c29052e38d42e0928519a945ae8ec915b8df20d648ad92f51ef22a6c26183570696098c37384eb11e1456e26183570696098c54d86f70dce0d548ad84eb211617c4163862b209e18428adc4c315360d5c1aa915b058e4d7c2708534a2b72a6c8a5c519113d294e5298ce2a28312e42f5862aa16302e47a54a5b832e296a54dc6cb1535298614f851314c1419604390651e4942461ab834b04c5422e26d935e9fef093c6054f9f8092336a7c8c42f1eef210445e872e95371afc3a04a8f806e143414f8a60908f2b7445d887b1641190e54783a3153511de423800b094e2cdc26d864308ea11dc2a390ac9ec3102408b881e9e0b127466243f380560fca759c1fd029d3ab624e84689d571b3c8184e819bee060c74d4e5b9f2211aa711c4d70b4d37763a78ff49b07116426b86630be11ae635c8752901b2f541bc880c99ff4e342184cf99e221f4a665c0e702d6038a664c411081e2bba663c053029d3316283924698c300e475c4b45968a18c207cc5930b1e03e261bc02108dd2d16782862687bf4dac1ee83df070216925a0c0211f61018e071806301652cfe1b190b095ef1274812440591fe23ac16888e6871f10141c74af187662b4a491c923003d2bbe01f80aa958b19d49554abd803209d251dca35144a16d451d4a4b89aa5202522c06d0c590c6e18d8abd149616c45224abd8b6616d455e41f383e62aee20881c6916f135c27185a28f57376c2858dd48d73136ca4a431b958a2aec2dd8a4684871c943c9423b8a4a067a11bc23704762cfc2dd8b44847716d42d98b40846f2bc457785b115ed08a611d823681ef08e40518f60818b0e1c980806d26d9019e06280f71d0208a4755909104523aac0338d8301ee3a046ee831b00f6140c9e38e5b11b216340be8e2304863ab425fd36125950c6e1148eab09e637740338d8301ee3a049e384b70d72396c46c8e22848703dc74080c51e8606840dc91151cb508a603380c50452377425f84fb1d5a090c994807a8487090c71185110452377407b8e81018a06640338d83093a4f6442584670a9e4c6410342438452377407b8e81018a2b8463080f71d02031403382291bba12fc9f08eac8453019c07b8e81018a08a41218ead116e081c07b942d1d0108a604180671b0603dc74087ab018a235a033c06701ee3a040628069829233e2033c4c900ce03dc74080c500d2008c7bb4069818a03dc740831b1bba01a47568229116f388c7a181a10372396c2c69114845303dc740943b040d01a675580c526960c6c6ee822900f6125c0348e2321ce4c14542810708cd01a618d8ddd045201ec755908b0071019e022804100ce01a42b4c5830ae2151c2c2431b81ee425c74040f786363ab42b48eab01ee01ec24b88b722ee388a45bc0c50ad23aac18d8ead01ee090c45b94d91bb922de18d8ead0ad23aac07b807b092e48722dfc4970306439a07bc0f71b0608a6114820681ef03dc2b4c4bd1f1a360c2ad84f306363ab406293b115ea3774999807b0a7a14dc26f85a10ca2081a18dc0c527da01ec18d8eab0ab63e34252916b1b0637742e3813919d606840d58f431c45) (ReplayFast.packedGroup 6 0x139c83d860318ae1762662c4f90efa45f445585a70c06137c5488c57802a123a0aacc57030605f41138175198a1df47d28e5d0a0609ec81286a302aa39ca7d2c77d09f23abc2d3854f09ce414c350850317813bc643782770c99331662b817d0306089c7d281752222398c0be8e711c26394c9988103198a0b3477851118a46014c0418fa501c2021c3de91111c253e9629180391ce1315e0c1817d044e05d41648ce305021dd4221879d07f2322c3508fa50d6e39c473f850518ae3aba7d2c443093a126c6448e6d1d5e15748c5838106763e9410046b18d624a3a98cc351069a072a35cc77d0d714bce13d8e60a557163c26f93ae989b139426b82932556198a429c8531c2e4b2c22c8e190022387c626924101fe36ba626c01d10a6385c70f8285231a135c22e8c4f189a0bdc952485388b2386497992cb08d2214c3e291cb1b5e313c6268e1f09ae1174145938ea5e7387c35f8e1f0bb6139426b8c4f189a4adc32e52cb88b2386422d8e1b09ae137496552d789ae13747bc52cb892e3de470e52b78ebe1dac7fa52ab8ece1de47fa5291841e0ae49de506fa44e41ba946c28b0c7e147c16093bd04e2005400e80b302d2393a7d8c24f1f61498605b8a1ca4b70674a3350538efa1d4c32e827720a548d611a867f1ef93d963808f64a39f10440e551af87fe4a4a8bcc0c3286206e400980aaa2bf13ac2394f17909a21c442987b910923c4478b51118a0e4f62850c193251940be0bb914e828f1adc12f80d52142051a808c54f27913f4602284b500ed3eae14291af1e79396624d91789caf1a8472ac7710ef609dc98790e316d1394e0158507093a4eda728d0a50cc52efe1cd82ab177d393e31f84fd09d10e3e39a838e9c9b0e0c11c826282c306bc86d858d02c1381e8a690da9b7f0864683c279040d086613d8dd904ee341c70f8dbf1d36381c6bf8e4d1d4a13c410c849922923a8210cc27b1bb209dc7f582271a0e387c6df8e9b1c0e35fc015824f08a6020498187b1109611a410c915e9c9b093c24e8e53059a4d52703c27704f630dc6ec4d078592341c01c8e9b1b7f06747d54d6584de09c410983992169341e27880bb033a024a186cc4f232a32ba113c30d1c9a089c13b8dbf1a0e09e461b8e4e9a0f36fc72b8d071fa63942683c30d1c9a089c72b8dbf04f2393c31f8d651caa341c8ed4d65861a39341138e5704f2393c31f82771101341e14b830d1c9a089c72b82791c9e18fc6b28277093a394c70382c11cb22ee4437884b1a0e11a2729c49d005644f43e58f329b7f089c1868e4d04f636fa0e3ca5f038d31e688893028c1f0d34163404f809e183c2474c7585164ef2639c0dd288d1ad62779148844f089c72c86b51caa145c72b8a6989de3de235ac2271cb2395c1868e4d0d6a36fc8e587bf1f3629a47298c730936125c6b28aed1ca131ce72b82271cb21ad46df830d1c9a472c3df8f9b14d2394c42686390d5631e463a8fe91aca2bb426493731ca252447e88e070a9e502a534c30d1c9a4b1c95392591ca23594014824f093a017235ace57044e39641868e4d0d6a394c87492c7254e0a5c7288d65093a29a4703802b047e1f1c7994a69844e39645348e568d6b395c27e82271cb21ad492d8e508d6b395c1138e590c721aac1868e4d092e1ad47038c731aca3c9c3d88f09909631de43f846898e7476472b46b5892e395c27e82271cb217f62e684690bb60a2c89d45cd892e4c12113ce57061a3934113824f1aca2bb472885fd1c0e144c14f85cd1ca6422401b8dbf05163c2472a86a31e66492c1a245cd9cae0c347268227049e35942e686b51ca917362fe8e071cae0c347268227048e09342e68dbf151f13f4145863f102f1afc8d645cd861a3934351847b053e144c6398c772396473c3e187bb165220744508f1105c63ccc8808401006620a42da889b0b9917f672b830d1c9a089c1278d6515da394463c8c752022476472a8dbf0d4614148128685092a394c2ded04f01e6116c28e86030ad61afc2fe42279cae40bc72a830d1c9a1a8c31f85bd1c0e0a7c5308f4905c2000c6df881709fa0a2c40091df044d16f62de8d651cae2bb4728902f1caa2a3c72984b5061a3934351904f23b236fc8e58f490f860a5c40e909305ce04bc21081c7083e1812547c505061a39343518497151e381c8ec90251b7d476627e828b281d2a3e3518a8ea05f395c2de8d65061a39348088e07053e40bc729908927c636fa817ce570b7a359435ac6c109de12ba2dece570b7a13bc35a91491ca53ec601593030f8e2d8a35ace570b7a1ad418684ef00a6518ca2346b59cae16f491a8e5109321ad4a2345bd861a393472a86a30b7a4d4c72945bd861a393472a86a31e56381c0298fb11b7e039c2de4fb1861a39343518f2b1c0e395c27e93231ca212745dc886f10ea212c40e846905c2176c14b828b0c7e4ef495490930cca003c20b900d23ad1ad6018830d1c9a093c05d805d1c0e1ebc2868f1110aa4c9c78a91050be60a5c72c85170d6a4f4a79bc4eb23b1300e28c902e861b395c1868dbf18061b0c27c863f050a3dc465685e91c9e067c19e926098070c346df827f1cae322c727430d861a35949218e56861b300c6df830d2242394279ac51f25ad0c3672b8c031b7e0a4479b8e551d92381c0158f351e660a5c9de830d001e3ec279acf371caa))) (q (ReplayFast.packedGroup 6 0x24047aa857711ea149c5ea88c1114e0b2435445778aee23dc2d9937111c1536e22f84590dfa1c1c37f85f1140d3d5600880171ea9536609191ce93eb16cc4fa54d78ce6284aa6ac671132153461dc83a913354ede1b883fd07524edaa67c3fd075210b292dc9530772255a0e8c1cf03a137762098ddca23718f488d514183364e227cfc29324b5336e360914094af13ec52b4ccf8a2a3e7a1c7c3b3071d03de17880f6809f146c0274bf19486333a346ccdb17e10bce179868ca977003c7694ca58b1e32920e8c09703a1200e13f8802825b0504096468989b61a22287d45b20d508462878210a7df2c9c9f754b980720392a5bc4e5003a4cb617f826e972b117c22d8b9492bf23b447483e10202237a4a8d32d12be254c1118950940b28144f254a7835e089aa52c01d0022005c00d892903f647ba6eec4e509c60d7c2068ddc9283251c2318940940b118c4fb49e7940a118c4f354959346041c4f2531f82aa37a40bf8dc48d1b1074346931ea9271c5c2f853e589ca4f92a43c4d70022521aa48c0d11ea5522e272801d051209ca3a7c4e509c611741af8413081a1d3c7bd5487812a07ec048548388be116c3458ef8a65b4cb410e821f13493d7600880171eb9520632b85e909ca117c00e845d1eb209caa3dc0491a1551de2068274965f1c9439f8ff495872b0c6f482791bbd0e461c88b2f10d951d63ee85fa924f24b423e8926a8e71a8c81254539e222154a295471847a1842a36c8fd0ce22412a34c4c901cd519e1ec8272a8cb1c6419e54638e2e23b2a2ec99d075e26c2917d22f13890e96a2e83a507522602a2ec96f076227421d5d45d12de0eac4ce545d874a0e8c4b5544ba89625b41df89c0a8970eac1d78980a88b4dac476543b89ae004404883e1011d50e64798903077223b21a2c6a3068950b60028224a1cf125c873542ba4c60e2225fc155097d4b860a484c925c150867899104a25309f48948086a81724844d883b313a143be0229482965f3c448774aa995520e8c1dc8b2ea03f13cc2ad901ea7fb18fc1cb828921aa09ca0c6c18d037233a2904c509006e06ac04c920920111536005800d0ad6153426f848ca16f117c85b42f985fe0be403c4abd957a05c28bcc2ad22f11d7645d887b0d421e743ae837d07420cd2956c36f25594fc61ba92ad1ed24e429f0c40f05ea4f4e0fe8ff0a793108435082db064d4f0e0c48dd28433086474441c987ba0722726c2ef1c994ede16d842c908b0b6421a884508613d5e7ab88b8a7630dd4397441782c6105c806475987d21d629cec1f91fe14e661c182f908a14e461ff842ca71b0df41ed8450a6df08cc129536383f607d411b520da41a02ca983c1551ba605dc6e252f38e4208d47b052c1822e4d0a947cf9726dd470631c86ab0d2907ce09181f2a2371afc3af865c9f4b134c9f44e0b8e6a1c12704d00d04e93216394858297cf137c26c853697cb4aac79d4bdd8512198a36dc50728b905560ba817d02aa1b6c5f38be50db235c236dc6db030605f4113818902ea2f7403d8c85192a324c9b08f8d1cde00e47044bdd97ba32160c1817d214e089a5eec6db030605f4113818902ea2f7464280391c15399e26a84df2711382e1038e098eea111c0a484c90b063dd43cb841f273932165ee817d031205d46424d23a582472a64cc12f0ae132160248207193232147384c8982fa2f747314c8589e6008c260900308ea17942f6855920f61d8c2d34bdd830605f4113818902ea32145ee8f8d1cc92f760ba818902fa060c1138c850efa3e341448c89009213e42d3917d17b932160248c8500ce3e9424a84971c12397a647c54f1a4532166478c85009213e40a484c922fa382c73391dd0ee222aa705c497260d323e02484f90efa13247d285a7092e137c2718e09191e4ca2704c4f90efa169c26f848b19891b6e0c1817d044e3f34276817d02aa05d45f2945117ce35c43be933d0d8245f431d865c8957137c8e043f9898e035c6814155830605f4113818902ea12ac0aa83f92236382a1fcc3f92236384a1fcc77d2382137c36d8eaf0a9e156c88d8e091c1a09ec9878495251505562558155030605f4113818902ea324c8868c9500f639ec3be8eaf0a9e156c73783f91cc24a3c73a92f3261e1254662528f89324a3c98743f98efa3abc061828f07f20e047e444ab82aa05f40c48175095601ec73d8c9519264d8627c93558efa4cf42d3845f09be4ca299ec8ab267a15543b144ab82ea12ac7c9855b096e163c2c8948b15361abe62b86378e5215ea255c18902fa060c11386370956399472e827b049e4d547398e710c8a0a243578752a6ab3cac3508e71231718fc883c2890ea512ae0c4817d09da12ac2619027220e019c4408e62a20f00ac8bd91cb231639e2255c17d09da12ac28a910725164d548e58e62a6ab05f43dd8f111cfe00ac5b18e628c6f036c31b93ed012e39c46508e768c6f1b2431b48818c7e0a24440448b8e521c9c2455337a7fa2f72994c2890c7e3cf49559472a51f0b24979518b9e262d8a641c44728e105560c48155040e05f40c4815502ea320c64286d9a2fa1afc36c51119f26163c2c88c5682ab060c0be822702aa156c5a54c57a15a4cba2b0c4f30b1e164485684730ac2315a643c135087309ec21c415582fa05d40aa8495093a126c6438c891cda33147384c5789be) (q (ReplayFast.packedGroup 6 0xed44b648e9811e1d843b6877508be117419086fb11cf0d4c9cb48dd8b3e2b74396870313411cce2dd88f68cff117c22c86510be115de133898e886b0fb4a33440586a60d7c22843cb8e222cba174d49512510b5e122845f08b2254438785f10ca226a410e897c84af023c00e8011002e006c3c68256840b0814a6b8a18840b19d433f8a0c811f0814473808f05ae240c20288eb079623cc16a88e904ce240437f82e887970b5c00e8011002e006c1e54405803a004400b801b059e23cc1e5c78f04af241412b91ee86e31264949408f840a239c16b801d0022005c00d86bf12020de439788c50f5247bc047878f120a095e2da88e10b620bf447b408f803a006c008801723de0814473890106f2240c12b88f30f2e3bf447094cf11de0dc4a1c83bb011e23a21b8c06706824e440ef88eb11be099c1e988e9043a23b2047c4d700221d241e8839f011e0a5216bc20505ae0f2c473890311fe23cc1b8879512021cbc46088c5114e1ea49db88ef28c645821e5c4d709ca10d420283db0cc60f2c00d84e307ba05c4a1d82d704ae111c46f8e891bca05e47314405886a0ece1be833485b7139426b91a90cb90b5e10288e7120610d410282db06fa139427184d711fe101416b88e907b646a432e8267040e23bc1d988df23a2168221ac20511ce240421a890311da15dc47f82d711d2101413394448aef10d410288e711fe0b5c474840511da240c1d7826711dd10d6102825711f6239c48188ff120223b4385821d086a23742bb83a124b650e41d7939d081a23ba2bbc8fb11fe2404481870b040a239c476821d086a23745ea88c50f5223a47aa837904ae117c22d80670aee18bc399879511e63bec9c888ea8e67138c26b83e1271115de00e8011002e006c3ce91ef0882111c2bb4435840a239c4818bd511722354399880d118a1ea446088a711d20de412b92b111ea185447e806712be04e421a88f291fb23f447683191206117c22e83a124b60ebc47792cb0bd21a9c7ac946ca5971164933839f04ce238497988eaa527125c6c4525b920623b41e088de9b27496c4b34bdd941226941dc89c891f7081447388ed044223ea16dc8e711fe0b6c4794b1192fa0efc4d448458e2a16822dcc45f08b2524a102c20509ca135c2dc865d108a2c441bf91a896234a4c26b820509ca16e4331826712061c2c58882e8908b081427284d717ba16e2417c45f08ba0c84a6645b9a5960e842dc820512062c44949829704ae139426b8459003a004422d882f012223fc47988e905b209cc1cb8ebf1d7237947608e630072140471589011b260dd4422482fa5960e8458889032526099c47988ef0e6a0e3441788d329b61d52965d2cb040e2c44481929304ae135c008837f25c2099c0488265274b25bc1dc896aa59716e43a092caa5c35344a2e52cb802e4a4c11c825704c6081458892cb00221e5420e84c928bd0ba617488f296234a4c12b8e4d1206081427284d70022005c970865d0cc6188c4808073162223b49d283a1079a5116382873511dd4e962078011002e01cc271939d1d254b861c18e4d081e005c9d2943b25c211429d2d3a5052a0e841ed83cd11da23bc39a870512014e96272801d11d209cc13283cb11da4e944804265840e09e413253a5877e33fc56e52cb8e4a1e522dcc2050b714a4e1028903002e0074008801b11d623fc8f7890125261bfc47f84e509ba19a434c861d0e5623d44608527114e1a92949c6ff23c223f4339872b1172230444a88a7274a23ec31188f5246b149c35251e188be116ca384c9986f61cb247cc37b06e6273a385c70b0dfe26aa369c23922a9101e4e7838d137d0816310820507061e3c482861b153600740088017003623f448088fb23de199c45c8895246a16d447585b111c21b4c47b420584ae1b2c35f86b3040a139422c801d03a600e48f042058d7e005c26e88f3040a02bc133890329b60ba21c6c73507fa0ea41c642e9920223bc1ba872d07fa0ea47ab420591e61acc35f86210c4a186c12b801d0022005c00d8407120623f447a890111f6536c1ba872d1172225441582e911d608d41ff8f7d267e0a7c23e88f723de0bf447081db25264b2c1d083b9288a0812174c23905e60b1c20a890505d223ba203c62511ea1afc12b840711e6186c47e86bf08fa240c48088f729b60dd417e872d11c223143d48efd11f12e561ba8433108222f439686ff0e0228223aec239244e0b1a203c45b1d7d0bf622e845b19310ba61d4840684af1d74164890305fa095c48086ff0e5623044538b9529ba185c47e88ff09ca117c353866928da19cc47582e9083a1e243708d82a9bb23fc22f845b0c4e1844a31c6690d4d2e563ae890312021bfc39588bb10f6230445388b9112a0bf447f82c90c46187447d88fd274a1a9c475866928da0ba4474939f22c223ba17ec4e5003a0bf2399c45f08b60d1c118823329be23ac47e89051df219a4399475d9206239c36688ff12022f5437f879329ba23745ca88f528c6185447d82210eba23b2a31c9030d9a1e743c989010592239ca3188eb11fe2f5446088a711fa19cc35354638d9a239c27284d708be116422d82eb1df623a43318629043a518c2f854df88be116c118823311d63bec47e4b959202239c164849525622e5411888eaa9bb240c366879d089e112c00e801b0022005c8f788e711fe) (ReplayFast.packedGroup 6 0x45840e1c99d13624b847054123871e117c22e8233039e1e2c09189fd13fe0dd437f81c313ee1cb423188c513ca1ea4a6789b71eb21c644d183b904464e442bb8976838727f43c589ff0dfe0dd454d8725011e0bcc39689e5118a1ea4a6789b70e92106441789a307720414216939105d22444200898f128a028c0b19394824708cc0e78725011e117c0ed81e104a6252c48a841f02461b3435f86cb0072332c9f781c284a708cc0f081db039e0dd439788c50f5223541298307083e1b3435f86cb0072072c0918582860f0dd43c5894d299e24ec359916084a70bf42ba890684672a6c1c7823313fa0dd412982f313ca1c0c39688c50f520c1a1a0c70f165d0c1e1a084330f160ffc1fe89ff131e26dc1dd826712ed0bce4fe837508be11741e5871513fe3d6437f89b70e5a3da4a67425393fa0dd454d89f708c61c044f283cb172a1cb41a3840107fe22e44a2898f112a0bf4a4189ed16f227e2119c78b04660dd447c8369143624544d58253137e1cd41d48341107e21ec384838113d1094e392845f08ba1d247ac882f0e322382119c78b04660d0477e843307420ffc1fe8253132e24dc4c383bd0e920e7c48d42538f1608cc21983fd1dfa023c7db916112760bf4413858284670e3c4208897117a202c3978233071e281c22f845b04a6283c30d8efb12ca1b3435f86cb132a2b5424e8ec084a70bcc24c934104a50bce9b7825392ca023c18386bf0d9600e41798995046a4cfc24b8ec08467210445e872f108622344058613141e18844b2823304a612742e4438f93ae0e3c4e185fb0dce277c1ba83eb0e861e2c4f083d51eee007400880170036533c1a08efd13660e841de893f0e920e7c49143d593c2270c4ef8375011e139400e8011002e006c0e781df03b6248c49f841f02461cbc46287a9299e26cc3a48163073e070c1ea80a304dd0fae4e189d713be0dd400e8011002e006c3cb867503be076c0f08923127e243c1f58417133e23744d98f69110d19d64f1840313ae277c1ba8a9b08be11742198841117a22744e9867511de1ca43b186cd00cd19d634d86748dcf0e3c2fd86e71386275c4ef83750f1627843a188d50e5e22e4462882b0f5223d4476893f252e0e841dc93a7133d23b61c789c30bf61b9c4ef878b13c21d0c1ba872f117220ac091808f03e223b247ac08f039e076c49f812311db4c044ac82d5059e25c44c48267071a26ca46ac45d08b64a7a3a1c58513861e2c4f0845f08ba1d0c1dc83a9133e26cc38c8f588e87275c4ef89c30f16278437f890f193223143d481e106ea023c22f845d252a46bc217893f13120ff47db89b301ee3d64133871511d91b9e4e189d713c6100c4ef879706ea1b9c3a1890f03c23e423a1c9d713c61d0c4e9857511dd1d0e1ba8403003a004400b801b113a45dc45c88c512461ea494c81db127e105c88f89b28dcf278c54d845d08b619d434d88b707d6267c1d189b3082e24fc45985bb13a91a6e1d0801d0022005c00d859f274e248c1db899e8ceb117c00e801108ba005c00d85850e22321437d874313660e9c2cf89228bf70e3c3cd85fb071e1e722fdc5fb071e270c4eb89dd13be0dd4823845f003a004422e801700362cbc95b87630e1e1c4c4ec899f15ba23143d4822312e219d44d9826713120b4c9f88efd076e24fc20b89228ceb0e8c10345fb871e270c4ee845f08b2116c3738a4305a60b644c489711df63b3c313438f871e1e341c78791101a0e3c04784d7003a004400b84dd003614d44af85fb06420d2c1aa899f27a6114448781fb11f517ee1c789e313ba277c27284dd11ea23f44c4869b0cea0b44166895912e247843ac89db133e08d456e88b9112a23542fd86d7158923f61c7880d09ba135c29a89d712be240c1c188fc92bf023c26b801107ca0f8c3b98447120b02546654903871e275c26e84d70a6a2034047845f0022117400b895e91eb0e3c4f189d713ba137426b8535101a023c22f801108ba005c47a89051206257ea2d92b70ec600e49f088fd00ee1134072490588be116c33486711df2276a481c38309ca117c22e84dd11fa1d8c9848cec91fb103c047845103ea16d449f48f5871e278c4ee84dd101a139422f845913121a6c33a8ced256e23d48f08f030c4d23d622c8b2c901b203404748f385ea4cb21c7c08f071e203617a88fc871f20344f088f313be1bfc209808f11ea4f4c4878c99117220ac1c7890108a10e3e04784e3003a004400b801b03ea07ec49f892302da0e3c82e89b29203117422d83510ae123d64f089df0dfe0e8447a890f19fe326247fc87b086123d640684d709c615d42d0480d93c223cc4ef878f13ba137426b853508261c94047845f08b623d44ed8efb1312160c0fe88f712b20b441188a43101a014c47e80e701ca3fc4626803891fb52dc04748f591e61e3c26e84d70a6a104c47a88f70b0523ee080892291ef023c18284e509ae01b40fe8ff101ca039c01c82930cc523d62f988f30f1e18ba479c9d713c623bc4f189d70b6a0bf449f48ef8b622752476c95913b2087c4b848e98ca616e2470c9e911bf277c2318a068e670e8c937425786421c4c37d408f84ae23cc0478771011e237c22f845d0eda1d8447488ed11ea0e8c4778323082e3d6437d88e1120a1ca439948f5811e1dd410348df811e237c3ba877111d223b41db820691d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c272845f003a117403d81c328963d6438a826f13d64f84082891683870ba404782ff27a6004400b830680c703dc3ce841309ba135c29a8123071e023c008801700c627f40e1822305fe4f4c48882f3078224a4a5282fc85e709dc2ed808f08b601ec082849705d2396c0468dea8447139426b866312ee0efc10341c387420ba41e78e0b136d018e09180f70f3a137426b853500c628541b7872f117621ec0e18445088e0bcc04784e509ae00443318ccb012a0f3c59089bc838703dc0318a1502460dbc39788c30f4e1e7419484e509ae070c11186631622081a111c38f093a03dc209808f05fe4f4c48992af129207d422889010b05018e07b879d0826137426b853502460e3c0478011002e149c111833300f60f041d783bf126226fc4bf81fb011a1d2413382ff2732039c1cf806300ed0cce3ce84e309ae1114223833306730f842d34333811e139426b80110cc611bc665422382460e3c56e88bb0a4e070c43d822285e70f841744223874210c20eec79d09ca007417483e104e5070e07b879d0826137426b85350246023c008801700f60f041d783bf03860bfc9e981dd060e247a0eec45f08ba3d6438a85848387023c272845f003a1174a258f590e2a09bc4b993e1020a2422091c0f7071e135c26e81c30446104c29a812313521c2c4d189ab0a4e1cac46088bb1186229c43d888d05e601ec0ee896b04f21aa20eec08f0022005c17f93d31216077448e830783f60bf6046939900ee039a0eec1dd0b910bce17983e1079a2474578899a85e7111c22283a1011e139426b80110cc6332c04a8755079e1cd44cd412389ba03dc26b82230a6a023c272801102460df48d44233869e0dfc287422381ee1e720e1c0f70e4a26b441787490386522c2dc41c3838646a41bf862e83db139422f8d8283871c94417878308be116c308834f2351048e222844707b60f74331890481ef1e3c1c781ed038603dc1dc83a9077a088c1dd812307421e2c11994d112d60c1c3a4841904ce22e44c28895059e364c30d89a7046a0bcc7be862117b90bce33487888467117422d82fd05e61c6411942fd8e4a1164125882e85e70e3c22e845b140a094c3a4839f12820bcc23185b3116627ba179c97304ce262c167833312b5088e392845f08ba247448f87491eb220bc38c82d481ef07b4111870b0386048c164872508be1174179833913fa26ac1a389bf1eb21c5450380f705fa10c207bc1c30f16023c20083ff129626547db948301ee18b21a3c3fd068e281c56982fd86d2023c46987a9085e0bf411081cf122a03144b243479536117c22c845d0e2a092c37d433983da088c38581c306ea1cb445d88ff03d90c1e9d889aa85e7135c271878b0b41092e35f9266844707b41c78a9b0386092c1798223140a0ce44f483750dfe1cb445c88c510561ea41c682530e920c1a19cc38f11be1c0c1ba872d117222ec462882b10f61ea41c6870904a61cc4183c3d3073e25040ed929684a726d423189b884471c9422f845d0e323d6437d87310446281c383875704a6232a17ec8f922d50bce3c582e989c6388a16ac92508c624aa125c78b09c6135c2d381c30e4a20bc3a4871703da048c12582e906724e1c1f3896505aa25fa174c9bf07fa27f448a88f903c210bc41e82539056101a125c725105e1cc4111c375248d07b61c781c30f16048c50d89ff06ea1cbc46088c510be1ea40f686131422088c12589c107fa10bc0e781df03b60784499894d122e0bf44f9847d0592023c062896705aa093c4c084a10ca602342918cca84971e2c1648725011e117c22e87491eb220bc38a89ad13d6041c0828933122e07dc062896705aa0b3c4c08267132d088e3c582c90e4a023c1d0822313821d2441789ad076a0edc4c082f31265088e1d183a511d226b20f6c38f15361e2c50d89ff06ea1cbc46287a9117220ac392845f08ba116c504846313d607b44d687191eb21bec4e087310f0a088c1d08233a74e0cdc1a8944284470ff47cc842f02a2073c0ed81e1129a2bfc48b41ed86ea1e2c1648223130207b41108967046610bc1ff83fd132e099c4e04233811e073c0f080c5122d07b618c889506ea023c00b84dd074210a41db83a3126627043a48267073e265c4a680b3059e259c30d8a11046a4bcc7be8917053e07dc42941c395360e3c0e189d107960d0491741c3938e0e3c4e7871d0246023c3a886ff046627242318667138a22ec46188c510f61e9c17489b103864e7c38c8ad312de0e84a058253067207b4486934b127a23e495792c10496255a174c9c908c6271422f845d1eb21c644ce8223086226741d083c10d7e023c4b78921011a0b2414a42338dfe1d441648725011e117c22e872b117621ec17487491eb220bc38a899d138a041c490843107420efc179896e82472a6c27184d708be117409189cf04660d044e886ff0e5622ec43d82e9108a3d62179c6531de90ba64e886ff13620ba456988e907490ba64ce8b21136108ce09189c7071e273c54d808f08be11744e484630e0227141e589d10d66199c45d88c310f61e9c119871905d23d644d8939f12de2b4c1d0940b274e07b4199890d127a255c02b88f9255d08ce54d8463138a0f2c11942e995360f2c4e889cf0e02117c22e87191eb226c49cf896f15a6094e047801b0742502c9d3808d04760bf42c1423393a2) (q (ReplayFast.packedGroup 6 0x9cc13a808d083a0b1c100817104410e3614a8ef6863302540f6879c861308744d341ed867207b4031808f0f1e0c2435f857306da07d418c41ed812a023c27284d7003a018c1c781fb03da19741c6925706d907b619c8063011e0e3c0fd809503da0bfc046839f811e135c26e8f7928d107b638a81ec871f138c04a8e22871b023c17f838187c23bd21b6c08f09ae13747bc8380868f023c27284d706120bfc3314339812a138c26b85a085330d448164095812a130c031421b93960e9c4dd4095812a0d1c3cd821b09ca007421a821b011e139400e86bf0532095c19c808d031642921a3c21b07ca023c0fd836d059210141c6834705e64ada1c6c08f043607ec1b682c90702018a1b6c21b07ca023c0fd80631486203420292b70701086e04a808f09ca00741b6879b11e61dc410d8063011e0e0626494b886db1dc410d82990673023c36694b885e70d2c52182c908a1086e04782f30192033c05b88b7012a018c22d85730a9e12543b087710672086c233836d19ae4c1462a421b88b63484633846704360c621b6c46706da394c637436d88b6301c9828be08673117c2d693ef06b20d540e6831885e70a6404782f30ee2113c5fc42f3812a1e6c3b88257811e1b345fc409586720bcc392873f04ae018c04784d700220db40378381071e0b2401c8bf901ca489c04a818b290e40341c68206871f0e0400883390e4a1cfc12b806306da023c03782f309ae0e3c01c806717f2039491380950316521c806838c871f023c272801d02450e361d589b111d6266a1c0c06306da023c037833905e61c9422f845d07020b2452187628703023c26b801100722fe4072819701290db619c82f306d21e2c272845f003a116c0e1862886d3117c22c8f0286730bcc392873f011e0ce4046829917f20b24521876d1fe90ce63b6878d05e6018c04784e309ae117c22e801b1eb22cbc0b8835906aa290c2d182c90af200e426494b9039a0802179c4d705e60b243618a4306823dc2179c72500c6023c179806f21224ada179c45b0e4a1cfc12b845f2902254432a86291df64adc272935e85331324031422186c207320eec22113a207744ce4221844226b41da898084430eec9d240638672088436680630e1e19fa031c4d709ba3de419c86bf00c60a641b4808f09ae004400b8ccb297201dc1b68381081a4f4c1e682f28703018c3cb436d811e018c14c8ccb09ca0074139808f011a0ba21b4c3390c4208821a3c35f06aa4ada19cc22100c6117c22c87930e1e3e2a178c29f2111088611086cb09ba088426b853484432354031838f08be117422d82210e220bc419c879b1536507c580433985e2088404787910c62189c1c18305047a098a178c2f105aa023a178c2f111aa0884199c711060f117c22e8b0085e3023c54d863100da0d6422e845b28850b563938a451909088603188d5011e1e4c3cb83090d7e00e418382d505e215d403694d907be0ccc19c822113de16ec4a34339934616d449c4221844225742da89348667282c4d7822112d10c6617e8a0113ea253a17ec2fd128a16c44a142fd8b6a16ec4f642f180c61e5c3c9830705e2018c3cb808f0f260c2435986bf00720c1c272801d0da651dc17e4307811e138c26b825285fb018c3cb808f0f260c2435f838309c6332c228819d1c450bce1e7809485e3004400b807726f60b5216cc08f27a615746ee42d5811e039c07286bf0e750a6604784e309ae1e5c129c1fb0b4d03de31891e10c4d018e03180f704a6135c26e853505b21e7420988f70b09018e03184e501ee135c129865d0e4a0e3c22f845d09ba116c29a879d05e6104c16a803905b20e0c47b8627168a3bec8f086690f061bec37e871905a6160c029812f05e227f44fd89a3131e2514488871d0e560c641b788b911823d8445386a50d4e125c14c8e4285e30bc450a89ab1296245491a836d255e1f8c45242f18e56230446188a70f4e48d4489894906f64aba16cc06301ee18c216ac0f704a61e740318b33011d0b4e1698499092e369a169cda3093a3b92129c2d90e7e018c07b8725071e135c22f845d09ba116c29a82f106d20bcc1e5876313ce23845028add0a4e231403d87a907460ed41db825305aa0e7c4a08efd05a616cc459897504ce2632179c4dd01ee135c29a8063071e116422e845b06b218c42b882f301e23f8433642f3871e023c22d8d1d0932302c036858285e30b64392873f04ae018c07b838f08be116c4d289a908c626841e58a4305a6189c77d898485b31c9439f825705b21e344ce425788be117412b42d980c60e3c16c83cb0f1a48ba16cc38f01ee018c26b84dd06461e3429a89c713622734917852705f9018e07b806305b20bc43c689cc85e3018c1a0832301ee0b644de87250e7e20bc4d484d709ba0e8c024853505e10b6607b80630682290c392873f105e1c3c26b845f08b2137417982d90a6a01241838ecf12d50c1e19782f18e1e117c22c82f085e70bcc1c780f700c60d0419187250e7e20bc26b845d09ba116c4ce89b10a6a271c293929f05fb167c3ba8921075a01ea179c78d00c50bc603d87730be1088e0368f7e83bb0ca41df93a483873bec137412385e209ba031c12301ee0e3c27184d709ba14d43ce8063142e27fc29381c306721e74223844509ba135c29a808f09ca00443318ccb012a0f3c0ee41c38826) (ReplayFast.packedGroup 6 0x41c75a8eb70a02055c2958d8510da21549298e25016a2ac46ef410780de041c00e84e309ae048c2d3808f01ee25ec1818380824701bc507810714221bfc00e80f712f60044312896113960b3c4c8826713760ea41fe8f572741041e047801d00de03dc4bd8303141e0044312896106f2187c3c587911406284c4fc93a30eea23143d481071dea24b2083c9cb0806077c94c843304360b3c133899081ef0044312896103de087c501401d80de0044031845f08b2117407b801d0c4618744bd8d111a2a048c110401d81ee007403780110c2a2584008861512f616e4184401d81ee004424a806309ca117c22c84dd08b618a476d801d27ca3be47c082c11c790076272845f003a116c0e1410187c6114207bd2d704ee01bc008849500c6023c22c845b01ee041c12b8edb1b3a4fdc018885710b61ef43dc87d1010e37dc046905f00ba016c74d80cf016e040475c8e3d05a23c52083c06f04ae018c22c81711d32116c76c8011092a366c01888e308b2018c22d8ed900221254083417188b6018c22c8ed904ee004424a808f02e237d406480cf016e366c75b8e3b0062494c42d87b9277d05c622d806308b23b640088495011e05c405e8e3b24a6415442b417180c611646cd845b00c6116476c8011092a021c3dd8855020f142499340f780c6116476f845908b6018c76d806f002213246ce93f710b61ee407b871307d20cf207bc45908b6018c76d8011099236740188495277e3ae454e905f1d3501be008849500c6023c272845909ba116c2f980f702e2074c76d92d71dbe041c2dc862900de0bec1bf8d9d1d72098c01893bf04723e6c34c887117723b8a083c10705ae26044bf86ff02e2018c07b85b912f2172c13685e082e30b5c00884e509ae05c435f80f709ae139416b865d236a03dc10282d781ee0c8416b877311ce4ada16bc0f706421c4c59781070be6018c272845909ba074c34a8ee305ae16e43ac862885af25f4338898283bb018c26b845909ba3de4a3d417183ba05c207bc2d70d7e0b5c07b8011011e139426b82d90cc602343ce834705d10b663b882d781ee17cc031845903a6344468a82d70c520b6418c870f060d0c66047808d00221e7417f82e983f60e7a16cc5f308b2018c0e982d70c52041c4bf896b06d22b741978cff13010b5e22c806308b63b6c07b8175020e004424a808f048a188c0378d9d006201743d887bd011237dc046897f12f225ac2e5870120764ab207bc06308b20b5c6888d1501ed0b5e3b882e884db21e49ac42578992004211dc06309ca116426e93091a3508161ed879c820f17cc13b810702e20814110c27700c611640e986290022023c03784e5003a09bc726879c843b11443ce4205820e09dc0b885f300c6117c22c845d040a18a46888d1502471d8c103827700c6023c2728459003a09e40918eb8840b041c13b817100c611640e9417189ca135c8ab410782e2041c10280630ee61d7c008861f04ee139422c845d09ba2a8c7bd834106a64c2468d9397043a0b5c33889ae840b09dc00884e509ae077630f866282e309dc083808f09ca117c22c801d06d217c42dc86fd02e2077413782f504f2018c22c8eb882e305c410e89aa82e308749d08cff1359041e0f780110c4605c41b4845f08b2259c4b28205040e17c42dc871512a6256c38281070e6a24644aa83cf0f3908161b48967077e16e44a94171802207bc31184e509ae09dc3318aa312c617cc03184e508b213741a092b70d2a05c44b441f380c61dcc22c8cef19e24ada0f7c61f002107b60188058839306749c440f789c6135c2d38333116d0046008806308b2025635f81d2803708144c9820529aa2662008c01111a9005e9a586308023018c00880170dfa1c4438a871913c2277c4ec899f06de1cb446088bb110621ec2f0832f0dae1d5200bc01b012a07b400b8ff48037135c26e8534802f1d8400889e109c6388c22f845d13be1e743c981c91eb2267c42389b28023135c26e80110a6a018c22c80f7002e09b47ae81ee802f18c438a845b03da1394271845f08ba3fd400b850f06c20d3c1ad90d704420ccc71187931eb207cc00d83e11b05006e04781fd00360b64065823a83e7023c0fe84d703e6536462280bf05b10886759808e81ef135c26e80110a6a07b404784e508ba01b40f780f7254a4adc17d879d0cba1d3c0fe93d3189a039a07bc4d709ba004429a808f00da07bc0f6845f044203dc2d68017811e117c22e84dd0f06005c12b422188be1164892401791221d8c9f0879a8023157426b84dd0a6a00440f7858303da0ccc0f684d709ba14d40f78ff508b61e7418c8c91002e18ba0f7c06308b2116c3368d0a802f023c182838308ba116c9b685708023135c26e853503da018c04784e308be1164008845d002e006c03b931104c2097c2ae83390be251ec7fa92b7254a388c110879d0f2607bc04683e10e9208ea19cc1ed08ba116c07b83190ae20d64199431988ba116c12b8cb91fe904064d48101125d095e3c1900a8443023c83482e883db07b422c845b00c6342439287270e52023c8238793190a167c3ba81fd124e33c40c28caa83db277403184e508b2137439387252612276c4f181718ce2346a04ac06308b251ea031c319067202540f686cd011e018c29986bf00721acc2bc836d09921e5c12b808f09ca138c00e801b22c2))) (q (ReplayFast.packedGroup 6 0x87c6ec81531d520c2406f8e1f01fe3a6c0be8087219a1eec09a8855061f4ae425e855b22dd05f66ec827704fe4eb4a2b8207072e0914113817d24490c260a98ea91bb200c4280849b06123a6c869801109e6147c6ec827704fe4eb47358fd7040e0e5c0d08587222a089a184c1531d52147c6ec830727ee17cc79f430790ae1f9c42d41539bb200c424d80530a46142c06f8e1f171e1ef4043808516fa09dc10381530d42514c3d7844528aa01720a9c07d00621154454935310da21dc10a8f110f4a33f40748153256a089a10fc15705d2126c07886c3043e18e465682d7060e03fc898850109363a3413f8b7d1f420db43dd430781fa03c40ab821f05ae1b0c6d793c501fa0ba424d8dd3073e0da216bc6390d86147c5d593090645087e07e815705d2140424d82d7061e0c2410f8087204a1eeca298306843f0c2424d830f01fe148c02980df0d8609dc13f8307043e17aca574307a2620c1a184c49b278a0c22187c52300a6037c6d782851bb61b0c24d8f17043e176c2f584691ba50b5e0ab86c301fa0ba4018849b0a460b5c3d5830f010e463c3dd824510aa4fdc2f994bf15663a72187c27f28de3a5210fc0310936197c1b894530f5e0174122830f062a0a5c3c68f330f9621649fb867114ea087c5644371a6a629c410f8ac68613376c07f8e9c860f36bc07f8e1881fb44840ab82c905d20c2474d80fd1d92387c141849b06e24c14233854f225e0c1c2d243718936140422a803100fe0ccc294852b0cd21a9c3b68775114a0cf410388bd260a0cbc2348667291e2e343d791a0866721bc436887110963e6c2348c9d08cd03f62918ea90a16387c03f8e9b0062140424d8455071e14aca2987af1092017402d846908ce09142ed821701fa4fec00485f310ae4fda184c15705222954008815705221b0c27d82e90a02126c078833307020e3c295837128a621248fd85db08d232ac18443718d86126c74e8371073f176c982846886e3330c1b8438f80fe00c4280849b08aa21bc436887110963c4442a82391f363c5467e93f72572017411a8409023a1c84128882911360e3c33d90fe871f3a743c08468870300440788c4f18120c263b8830925490de62d992b886673b240ab431980623c4442a8f330e724fda184d2ab0611055e0ab8e8902ae0ba418c8e591bb10c660ab82e922420cca183c22702ea453a0abc30705d2055c9e28e8282af0c643508157116a373a18cc1571b9e01f4018849b08aa4c349a98ab1116221c410a8f9b0f4603ec02d415782ae3f4c74141578022328c27c849b01e20c6474581570d420de42ed8469260a2f9470b41579d16140424d815726a63f6c3ad43198022328c27c849b08aa03c418c86a10ee20de42ed92ab08d2212442a93f70cd6169c0c9811f044d0de6651837181e2314218cc0310a02126c4548bc110da21c42a788551f3642bc95c4307a78a0ba40478f9b10e21ec44258e5909360c1c6e9846906860c642ed86a106d10c1e18382e886db0044655849b0a02215495c8f1109f203c435585b30e7a31445f28e18860f023c3d8884b049e126c9a986a106da0c1c1b7c28b14a90db623490e308cd0da631c9134868f1a8c35082f51caa376a1a0c5f325f10ce601c8e9a8667140424d8523011e1ebc7cd88710a523a6c01c948f1c3d0c7e3518ea8863339641278ed11bb50bd674e82f51ba50c1e74e8e83049e3b42174c3070632375418f82e90d6e32bc078849d01fe3a845d583238c020c8600886390a3e13e45f29182863f3a8c17482d706323754190849d063d0c8607f831f9d4244c474b43199d420ba414884fd195e03c49c787710b1e0c262aa85a085d30ba424e83079d2e4f1475042e985d23a8217ec2c10c8a13a427b8025097a447477f874723c50ba6742824f00a6148c17482fd1baa039c13d918f005200ac7da8e1a85fb0ba47428fd31d2e1aac27e8639049e2ce474782791e7245a2174ce851f763a8c17a82e91ba90bd613d947285d33a8c351863f1f7613f41458fd31d2e0b6e8ef875a85b316140f9858285af0b6476482d685b319a42918ec90f5609dc291850b1d421b0c13f8d171d1d0b5e33485230f56142c16c80870f7e213416b8ea085b3148c2858ea10d860b649978e9685b3021c3df884d093a133c23342d78bb617ac7568e9684db1a4c46442578c7e09d211dc0bd15dd08e618e831f0f3d08861d08ef6843700447d542058fae506a0fac77b04ee15045b484e710fd07ce38a904083df0cbc0efd41b1e3d07761b88ebd093a361a0e1d24b280d05c60c185c723d1048e2c993d6820f17c466a84f3215a41ec2ac85a281ef0c14837408f89363fa2037c1550111018e7b78274803b03749f6401b84ea0f4413740118036004440a801c8037004400e806f03e6006c4e5806306420c8c4d383a31375018e037801b13f200743b592b7165e1ca450985b113e1006e031801c80230074008801b00c71c9c07b401b80221e3400e8791011e018c17a801b03ba08ec95b406380221e340378a13003a1dcc03180f783ba4ada031c08f0e5210140fa82fc8023007427284d701ee1e3c32e8063003a01bc008845f08ba17a430a8f59141e28444d38847137503de00e86bf0f25018e1be84e509ae198c1ed82da803b004400e861900c6116400e8011011e14cc350806f092a116c07b897b0606) (q (ReplayFast.packedGroup 6 0x90c93685a089bb33249cc44d7a77e1a8c5a644cf8efa0a4c0ce938489430a1c103447d9c7a02fc75c445f804238f468a92d488bb392c0b58ee2886b09e421a445b800a3c7a22cc2b702f910d60c281ee886735842858daa8863023ca4787ae82cb00340b241578522055a216c49b00623f0a20bc6011521101e19788070fae4dfa201c18524110ffe09c873687fb09e42148185065e4cd48249009078607a41e4824d0462102439a8f1a87d7176c27e863f0516455a1f4c5db05161a8493e914707b903f621481851fe501ce00b80fd1af60fac00b8ea1002e0fa40398dd5195e03c436183e704fe51bc74743eb9f1a3a5a1f4c0171d4201cc00b8dd51d0a03f46bd8aed1d2e09ec65780f107cf1afc62885db16ea4b4472d421984ee09fc9d690830432081a1caca39054a28b210cc395002a08621f2c39904e50aa612f82f7055241aa1f1d07b079d0046008932887bf00448964131802204c21eec0111c9d08a6008822887b7004479d43d580223e1a1e9c011275d0f460088c9e879f00447eb43b780223ef219cc0111e79046e00884e8803f004400f4017802e03f47c693c51afd005e07e8523076e005c1e7811b1d35086612f9083001e3e9200bc3b7002e140429183cf1d123a6c10c83392396125c7d085891c3d0f3e5e68016877f0efc13b8685261e2da4350854f29790efe326886f06861a843bd43b7802e01cc07e85231a8a3dac6e98dd9076e0a3c27c877d0d62376c05f8daf0a02421c2ed875b28a62124a4e43b780e6148c7b583b70c721aac88343b79bb6373c3518dd30a021d6c17ac5db03ab0a24631411b9afe05ac0ea40178a0201cc07e801705ea374c6bc8e9b1d1a4f0c05f8b6d065e38643df80370fae47c427c86c3076e045c08d8108876f2db43df87d70f86201c197827f05923dc42ed8803045a001410587e502110e7e104880285eb005c03980fd05ea125c56c83b71afd0bd67b68dd8802f01cc0788523002e374c6558e831d362b0c74693c323960cbc3e187bb100e3c4417a8495073e18e419086ab01c6386478a83bf05a221fc11643bf874a2a321cfc0111ba6472c3dd8f111d1a0cbc65580f11d3a1a8c7dc8e190c7e1dc435f91350bb617a4955917d0f3a1e4c401833d1e7a4c5c0cf84130f12082454680a70aaa41d217ace831ba6472c3dd8855158632ac28080f11f420bd41908e19006e47c42d98b92802f01cc07e8523002e0e7c1df816b25da439c70f43bf892e395c5588f6704fe019a1cfc501092e03f403980171aea35dc90c8279204a4c3c8f286a10a9e176c1cf40179a8a005c6ec4347a69651f200bcc27092e03c400b86390d560c846d7930518ed0c8600886ab0c7213e479d832125561b8c3008b030bb1005e2808dcf1ba20cbc24b834709921afc00b43b79aee09fc24b8e570d090e7e95e8d7e86df18fc8a9407380e603f427d8ed5073d01ce1b78f8d06de01cc07e85231e5e35fa1b7c3bf1d420dbc78783b6877f13ec1b783b7212a05d49a7822700e60efc1e6c037079703b41e0d14d21b10efe0108ed31c3d0ef61d28a84876f13ec03980fd1aaa35ec6ba8d79092e0b6c6c085fd1afd0b6e28382da86df0dbc06580fd073f13ec1418d271afd0dbe039852301ca00849bb836f00e6148c072839f1f1a3a0a1cfc36f00e6385c742852301ca00841cf8e88876b05d434e8226874f22ac57d87610b5a168a1cfc497006e01fc22a84fb051618fca0a822701da0e7c35086630cc242942ed820924a10e7e31f84970a0211541a1875b10de176c004923f0cc90dbe039852301ca3e341cf83a706de3a8200bc75b1766176c00b43a7873e01cc29180e500423a841459415044e01cc29180e5073e386c751829f0042475c0ba92fc874b0cf49b5855d0b090e7e039852301ca0e7c1b78e9b092e01cc29180e5073e0e941b78dbf0c8a4c1423384690992153c2ed912f197a125c01b84fb01e2089c0e281af21b22d543e5808d10b216942d192530eda2c0c83d85f30bb10e96039852301ca0e7c70f80110c72313c27d80f10d5629543b89135011a4aac2d3439f874e0e7c1d380210516475ca0a84fb051605d41d28227092e0ed21d2c63f0756089c0ba83a5076b3a741d6c29f25f90eae35091ac874b14041d243a780e6387c71085011c32125c351828b074b1d6c2ed8c08873f0c7c1cf8f1110da0d0c74d439f9f723aa21b8d23926210c8e20d8f83058d0bf63a6827285b73ee4925834480e73b2403982db09ee0bf41b48f4a85fb03f403982db016a00445f684f70a3e03c417e42db80e6442416d807301fa148c6bc832300710b6e03980fd0a4602d46bc803900eb2ce4946407386e203f416d80251e963b4c1438d7f1d120c7c01f8207004a13dc260900300e601d43108bcf071f0cbc54642db8a460b6c8ec816b1d350b6e7dd80fd1af635fc16d8d7887031f54400911686e303f405a83711afd0de635f913486e303f405a8fbb1af60b6c7e98d7885b718fc14584fd1aea3604351849705b50db615b851f01623f1400a8adf008e1adc779907f06250da6143913e86470b0418ad4bb18e90c2631f8e5085d3004431c84fd1e761aac9559134851b3c4442a837919f9087e146912308dd05f6393869682af4f3c005851f01721adc79a809109b64c220a9c28d08dd03f607e815705d2140424d80530a46) (ReplayFast.packedGroup 6 0x4740b78eb8823b04746ce81970326164c27d816f8b46153c9828466823b047411f8fb11dc504760cb81930b2613ec2d1854f023a394c233411d832e064c27d85930b4615742aa8b270a02074c68a824f011e190421e87af023606847f5831902da05bc1038d070d223d6400c811d0bb6176207dc197032642ea004c0fb00110e460a48568868b201c116431d8bd63582172c5eb1b1508fe01b807f08aa0c720cbc47b068a426c1c8803108f6065c039856705c9065e11f81971cc6066463f83c180921b621c8c197047e19c484b81991ace196c6b8423f847e073c338423f88f601cc11f881308c2065c2a08cf51026425c2f0423f88f601cc02481970a460e441e68067047e10c40cc819724c2315436c423f81da425c0cb83c11b1608fc75c43c1a6ee003c1438199212e065c1e0863f1b0a09cc1c58160879b28cc9348206872311ec039819909f60e4440c81970a460f34218cc611c550f360cc819707820a2c71280b715c10e460bf83cc832f11ec0cb834486d32bf4a0487c8832f065c1b484610c2210c41b4c197212e0b2429183911ae239c401c8e1305b6394c73f869308cd0c7619991a6832f0da401284fb086203b40cb820702fe0c740bf80ed19ea425c1068d60886333d484b82c90bc10da60cc82c909f6148c1c88431016e00e457081d306d2295c77182070d461a160bf8a3688630e4484b85010862367423c8e3c8863020484b86850062115404783330f622ee4992884b0862119c72586938a9e022c950468581da3584106930502fe119c7ef820687234f7c0cc909709f6475c145800f0cfe1a841c883c1279a356a1e0c4fb0516475c007867f0d420d0c7d183c0872313ec145819923ae003c33f86a10c7e0e4233fc63f0ea60c221e0d1d7001e0a2c31f83c088f3093c90f43c1a70a133c852431d849e023c13c831c86df4904007829106dd0e067648d58832f065c682432b867a157c38b8478863b0cbc1c087b0847f03b41069305035e4cc408190de841b00dc1e0411d9f62140411f824f1e321ec43d7843d063a083410588011e2221541168f1525724fdc195829b0e460474a3a4675a12e19c623d83448cd71dc412186d88ccf0a2c31f94bb1ca11986715808f1ac1183624b849b1ab5170e0d0877f0b8516ee28f83ce87ff01cc1a283ff09ad14ce12f845f91e210b6372855d253d0ffe1ff80f10a66117c6fb842d1b7514ce28f85010642310c6fb84f30ab63e3425e932f1aa211d42f285ed093600c400682e520f61ebc95188550a661902190c51f06410ffe2e380f10a4618341ff84e50b76055c6dd45bb8a3e05ac190c6390d564c2419044e59aa235045ed832089af139426b834500e616ec6fb842d9f1a10b46a845bb8b76135a32acb75067117f604b85b889cb17f426bc4e500e60d1429186551c0a36ec6fb850b1f1a171c6f28d510936135a32ac3450bf60d1431284f900e6148c285862d0d464f142e3863f0caa1dc435f88170f3a0a249c08de9065e2ed232ad3c5186603c4329c6bf07f918b69e28dde89af00c426b4625a78a37e2272c073068a03c424b84e517ae176c31246298b260ce2312c6151b7513961a2852309ca01cc24b80f117ae188e2ed86158d7e15da2fdd3c51b6913962728e04868b02e41a2447d88fa3672299d489257113de31c889889d3403ca1444038992097c59640b980e602e4306845f224200dc2e391f50f921f2c3f58f9b24560b9430885330b264d3c0658eb90392100c103445f81e2055e35587710486055a1fecc5116ea4c5a0abcc512016178c5ba87830b5a4c5a05cc0f10bf602e40ab84f70a66147c7c684c908bd055e03980f122420ff43558c5d1ab6171c01084c917be38bc1978a5518a245f41d2808d150d02e603985fb01e2126c018861502ae13dc05c93cf20be47e465987b1040e13a4308415782ae4df47e9861f9d96383230ac031093601cc2fd850101e2185427b8541277e1ebc42a92b90ac6448428f84fb1a2a3b2c30885931a5e4fbc08d86e30c81185603980f109f644841fe8ecb1c1a064c2c991cc8bf701cc24b926b0bf613ec2918615191a3b546b0461589f60a44a42913a8bf717ec2e385230072125c992886f0fd6212c233854f245644bc70945fb8b8e1aac31c8497264a3c2443743fd8c721aac174851f26110d160398345151e17ec30a83fc8c3b0a1c61b461589f610b429980210c2a3b542a046158d460a7c7dc87cf103a41249bb82068c23448473845fd8c1a01ca2fdc0730c1a0d120e4c4fb039117d624b8343291e21b22f0c5231e5d16ee04b80f10b73148c2c4c7710d7e090c290879d0aee1e4c20985f507a515de3b8824318a113a63ea8ffc89cb142c01c4345951e13ec039852309d20d1427b83fd0a16150435184e50a663e3405a81d3212a13240ce9015040e15669a5838e89cb15041fe849b006213942504541a2423ae2272d3bf0f6613921fed1211dc50d162918501092e3234141828718d231b47258e2b040e0d14351886f10ea21dc5e092db106620743fe870d0bba15442e383fc89d32a3c27d807309d213dca078533093600c476491211dc63ae42e384d68a6744846ce44f7a24238f2274c523151e13ec0398497191a49ac6b084c91daa30dc715820708520cbc13c8b9907662e22272c6a3049e4cd2271c77109f60a4436392e30cc6)))) (q (q (ReplayFast.packedGroup 6 0x470a106c4970172148c6a8820d167a469a05ec2db00d211ec08583ff071e43b405e43bd8092055a05ec497009202e40ab8dbd189202f436c819b1be20cbc26483bc871f11ec1ff8069092e02e4291820d0b9a0fbc233431d85b6042c9e6838f017235446a986ab00d2012429184e5063a17d40708abe871f01a423d810b077e0ffa16dc523017201a408582db071e0832198c5db06610efe280849707de2f021c7c6a306e3140424b8bc125b6176c2a783318d7e4af2106c0391b7503be0778864821708342808069092e472c13d87bf204a4f747cd86a11caa042a11dc771077d0836034849708f6472c13d87bd10de4c3c2a79103276601ca085c52300721982034c0690216083405c93c51bc90836034820d0476042c9e28ec485cb31ec033423b88f60cc403994ab0b8e042c2ad823b09e601a405c84bd265e4f1423a800d05ca099495a8e6285cb14047d0849b05c90cc611d810b278e01a4280932f278a0b9425f8e6284773e34085c069021608ec6c242c590422154a0c423b8172377c24d8eb90a0208ec81285a31161042e034820d0172377c75d810b0477334c29c86a11d7213e43b8861507fa176c8be854f0aaa1e740ba938f010a09dc1f087c30f7e101c033410b8172377c280847b021605c4039410b99a602e429c810b15863ae40cd93608217052426480b91bbe01f46688ccd08aa11ec04387bb0f7e1f1478682110fae1614988854f0aaa158c2b8812b025e423472e8c8901da19e42c691c3057e043c2a2863503620cbc19890f080d30b141b891cb021609ec2809473092a1a8c3dd8f111f72170c10680b908f601248e587bd10de09ec291915d00e60524642823b00d2162211dc1d31c7a3f5405e854080d302f4034824504c209647a48fad052e08ea162c37123961ef4437810b0d46170c23d847904f61404a398e5917fa2ffc24a86a3058a1b6435f877103361e746c783a503f60e3a0f7c14b028641b2085c20d0b86346c1b88d1923961efc3eb87c3100e09ec08586a11dc613e430a83fd0ee2176c8be854f0aaa1e740ba92a507c207bc766410b8b8608341b88e5908f6367c26491cb0f7a21bc3df87d70f763c343e1881d04f6457403981490b0a160c2a785550ae204ac097908d1ce6055407691c321f2043c0858e3f065e22bc81c823a8bc31d7c3ca45c386e2170c7c691cb0f7a21bc13d850128e612543dd8e59009213cc35180b908f6156c99793c508ea18dc2f685e5001e41ec7c985a108f24f1c0cd8d71052a314c85245c386e2083472c8f8d278a36aa2d1cac318f605521b8c20d08f60ffc1b880b91bf21a8c6198c311bee168c6a584c90b8602f4034826104b23eb486e819b074a37a435f838e8b8702e4618852308f616222d1c4f90d46093c04787b7103a18fc3b886bf102e1e7413b917487c718fc1bc43719f1a02e41b8849b0586158c25e937486e34f146a8431d80920c82161c501011e44cc95c420d85860f8c106831d0a7238941908eb8863b140423d85a30bc201cc2e191cb0f7a21bc3dd886701e20c842e3915d0d4234542649373007e191418e88930ac60dc22f0d1bf0b8739645fe83211b39168e62d81571c790c7643285c320a10b1672c8d9c85870f8c106847b278a3e341628d8b05864ccc03942c5897a13cc2ad847500164cbc7c680b90a460b0c0738fb51cb20c72161c049097a13cc2ad847500164cbc2f285ed1f1a4f1431b907b1f2605d404287bf1f36198428f916505860b14a1b4479a2ba01ca1f1c20d01720f8c6da8c31064237da1f1c20d017213cc2ad93c5265e12f431b85ed0bca01246dd838d8a3e0f8a106c20d08f201247c6803708f6168c75c86390d560e342ecd20100e50e367c68cd30992025c05c814908da2b0c04387bb1e2233f40d0838d1f8d168e23d85a300e636548fa45a3809213247c68149190a055c01b91cb0f763c4467e90d903420e347384479841a3e3405c847888db13e43be819b22fa19721c6c593031e423401d81b702ca0e6c83b420d841a0e3429c846d02ae3ae2236c5390a4602e404b80e1006e11ec9e2932f097a17b42f282e519ce126c83d919d00e64f1c7c9815503363e74132829508d90e361c680491cb2055c6ce438da78a00dc23d8e5904f643e49008d71278e01ca106c0b908f60ffc10685391bbe18b461584f30ab64cbc25e93c70bda179423a907b001e3e4c2d0819b0ec219141c6420d8172083423ccc3102ae37da106c55b278a4cbc25e86370bda17949e380b90a02083424d84791b9508369e38bd91a8641ec0768f9302ea08322b4c2250716159e10482568a830a5453844d7852a518207dd0b5277102e6041847b01f602e218cc77d0d6108fe27d8197a24648b207dc08308f606641ff40b987fe426423d8083032e02e424d80fb047e125c23d866d17fe020c26b81990db2367211fcb73017103ee041847b01f6065e84b83fe82df48ac73840fb817211ec5b9866d02ae02e424b849b16e6367205cc0fb212e02e4041847b09ad04760c2820681f702e40cb808308f603ec26b852308f61fc411f40fb81f602e40cb808308f604743f884d6817311ec0b79097017105be0cb847b02de1fc405c416f81f605bc08ec11d032e064c2c984fb218e38f485f8660847f164c29083dc823b04740b7c197032646c208ec67501f6065c0c9859309f6) (q (ReplayFast.packedGroup 6 0xb0e2908338851b06240aa8fa9040d09463b085a0847713e4838423989f21ab427b423589920e4210ac63f05124cea08bc279044902e691e847280d33ae463d8e5c80b703b40bf810e8013045c10a800900fe00c424d850108aa4c14234805b1e22215411c828d1e2a33f499392b9264a06d40d98721046a16dc4378871104a3e6c33d805d1efa09443ee405b89364c14234933100fe00c422a87af10da4fe402e9325042e4d9485140098476085408b806908f600241ff80b900b61b0c1648ce3278a1894619863908da0b0c6e2931f229d0b0e36182c919c613e40c7917d1ee1016e10a847b00120ffc08b8031093601a405c8501089e0b0c14687af1bee016c2ad92c8858700c424d80b90a024b9c294813510da3c4442a830f19fa43640d088231b8908ee23d800907fe01a493b823a8493164408d423b88f600241ff8669042a045c24d806901721b342278fd50f3640740999161069a107c01d83371bee081c6e584bd065e06bc5ae4215847601a43668214847701a423d800907fe02e410cd2771b75085603482c908f600241ff8ce3089e411c8c2823a822f11ec00483ff00d2045c05c92771aa1023e3618285011d045e23d800904920ffa004c1171f5e002424b8fee822f002423d8073042a0b0c5be80690012125c07f808704ee08640438277022d0b0e24b803100fa11543dd87bf1f3621347928dc308cd08560348009092e03fc10a808522f2055210ac009092e01a407f8ad90f761efc3de884d10de119c99283430a9e030c82d8155058603b435088551e1a14048e181a10b664384240802904290b0e93b8d708553066c99e4249a14e01a210cc6c3011d074614792ce822f030c1038443055a0c2c18882450d424d4a085d2e9040d03c634f9184811f030c0ac94a3055a005418880af0156110c5f481b9238900260048069021609fc13b80f108f601cc08b81d123e60aa412486b7043213e418c808f19e2399412f82af2106410c00a800f07363e9210ccd1504323672154c4f3278a3e342ad84bd040e35c423a800d256909268f981d1012e09fc291847b0b120922153c65527a9092613b8d15040e3674738825f09924ad426882a91f81045e13b80f108f601cc08b824909e6156c25e8475001e420a124c6b704920c840f4424985924ccc23e411788f601cc2918117278a3e349998432822f045c36181e90a1618fc6568ecc83d351bc71741179dc6142c71e410b801203c423d810b022e055c2fe411782164f1404387bd10de0024078847b00e601a408b93b301e2148c24d860d0a160b5c6cf4117817e055c2dc410b810e1eec42a8f11001201a405c810b022e00dc67e81a1097a13cc2ad8475001e003499785e501e214043668637258a16142bd83a7033e158c0938bbf090a3bcc1a04117810e1ef4437847b00e64ecc24d80871f1a1ef443787c10ff603c423d807322ba171c3508117097a156c99785e50bda3e3431b85850af641ec0c18135116615b40f4814f084209743cd92f90d22051e34792a2822f148c219410b801211ec0398eb1001211ec0398069285e0b2424d847c817b1df431f8521266e4a8a047cd171b1d00260349277001201a405e808e820f0cbc0c48110817b12f405e408f80d2002404782c9020e3674085827f040e074c7ea410b806e01f42808455010e4094866918f0f76514c12882491e22215411c8f1519fa494c20481170e420a9a083c06904be041c13b827f03a61b54103410780d2021c3dd8f111e2a0a5c87e408f892a02f404740238d6e0b24671825f0046516c0a340bd8592338c997855b0bda179431b907b1f2605d40cd80850f861eec4038f111e2a0a5c05e827f040d02f62ed844f0d9a16140fb8313048a08b41978206811f126c8538d9c801301a493b810b001201a406182c919c602f404781070d420b0c15b817d23090b0e350823b8186113c3cd90d7083a107c20c9368820f1404812935304ee09140e99356817b0b2467180bd0d42041c279855b097a18dc23a91850016085689b901c820f02fc6ce408f80621404997855b097a17b42f2863720f63e4c0ba8aac801301a4853810b0012358401886a10592113c54e904702661d8471e932f0ab612f42f281070e3e1612004c07d0a0211549869025011e21bc438803126a622c47cd82150012016a085c0690936042c11d82c50a4e1b0c16142c5817a08ee85393c51ab5042e24d8069021608ec03485270d420b0e06182c919c6113c54e8fd5208e04cc3cd8aa1067a2b048c29161119229e454383750e662a5211dc527092a1a841648ce3214e356c5f084f3265e156c2f283a71faa16141d28d5903ee459a085c49b00d2023c05ec0c30592338c22786cd153a3f5482381330f362a9c3b0833d159646148b08a8d06ea1e2454c83fb0e65023e8538d6080d301a404780bd08f6042c1ff420d88aa0b12085c0b9021630ac29c8497041a1a8436c8175031e066c6e08067065e03b430a83fd0bb6153c8a88468841b0dc4085c0b91bc902f605e8069092e08ea05ec069092e023c230852308f610c49ee810b00e602f46c5830722e644f45c98cfd10e216cc992410b8a4611842df8430817b148c23090ed0861023e034810b05b60c7435080bd041a11ec1ff8497009202e40ab8c491aa61b6404782c3167a05d40c787b1264a37343f580ed0b66) (ReplayFast.packedGroup 6 0x13cc312426d8f3a09b43cd4221a24208847c687411a66039c25e84f30ab609442c2857b18ae049c0a7858f070a0e1c2d0879b059e09b497c422186ce380413d84f30ab64f1c25e842d044211d21b3cf8d1c0209ec6d3824f094e0d9c03d8189065e02243e187bf100e1f5c116838f0bb652ca324ccc92739190ea0a8343038a2d5a31dc18521ed0f6e19780ed07b608b22e4c3510296510a110c00f0442073c7ea8295067a29b45398a650b92222c56e42219faa09442c2807b052a07dc93982208c73489c7a042058312081216bc56f05ad0ea600c83a88a0312c43038b2b0c4e09142ed850086cf13cc5799141088e411c1fb414d8962050c2b78582828b3efc3ce879b21ae09b4a634133896a3f449e088f1165a05340a2860b02661e4c20983668393072426f830e8c5b116c974432580420c92220c295061e399c3ba843787c21e72187c4b1091643bc9ad856b0c16180c3b1879d086e11041874625a65e156c91885e50bda094431b854d0df50f3e28d808b079d18460d091008c1b129482740fb8c7618f407d45ff893a1d6a2fec28b0bf3064c2c984f91682024c7d980e516de02941ee45f5a32a34aa18ec4f9063a1df40ce829309c232941e9865e89273dcc00c84928bc3038c55f45cd80123ad22e5c49d1f4116e613e85b88b87093c79545bf893a4ed22dcd059010d0466197818916fa1efc3eb87bb1e1a3c443e1880701da0424087811908c608b4401820b0fc916de02485a3833613da2b9d1d5020d0ef66148086854f0a1415343278a263c4464d9284861312c41708308859b0b3455f42cf864e0b3c9e483bc859f2a9c1678a7e875f2a6456683af1519158626a920487f72c1c1fd8ae48aa712745eb454b89f219fa1b6c69f06d91306282947289271bc424943a9801a0ea21baca1d06e909462c882508047130401145458d7e320a294c4f9102d07ce39481f285fb139c17e4501893a31e21fac35707e90ad635d82b4877f19241df401788f6005a177c2ef0da513de2588cc489cb13e483144d1a6be3592249c6e920e90046549801087ef129c2b043f586c22cfa1bbc37727350ef61688a7a877301cc74f43a98a9604c60988570874701142598f5a86870c4ca4d8e1c86330c4c70c81a51c190c3e02282e109660c22166ca6d059a29f2184d20319f60d9a174caa916322c941d48b1a85c31ca469a42af8bc23cc43ca415797762f2c1d78bc4824b2a0c32183a907722a0203ac639024a01d4355831c80eb0c3c1de80751a4234740ab81250d560ba414582af06320c2203ac125068618e428d815705c201d215dc3f707ea0df47af407582ae04941a18639206e13f48cb82bb00ea04921bfc02b0a224c0c3e3809a866f3b2c73643219d96383a170c29308de0c74893877d0016003c03a80e518ea1a2c24784930ae63aba15dc59109fa0a2c17e8b5f001e03940cc91d6824b18e43559107077a055c18781251b4237ec03d827f1a3a0c847208d21010e1eec78892d921b63a7c19b8e74847306248ac4125877a055c11c8c3d0d56146c31c86072612218c6f192590962005459b81250ad601ec31383bf1ef50496355851b0c72181c25491c1261243a492c84b124062cdc2b58b2b0c4e3dec726837f0e8e1cfc3a490b90cb2049211cc6ab0c72441c28d92c7077a055c43182bb04723fdc5f842bba7a2055c43180e1077a01ec28d8607258e43a4187823917e22df43e1881d04fe0a5c33482bb05c20b7435288a5112e134452e8a6f04c60dfc1338a8b07462a5a268c5ff0bf2082c2e58f06897f012c94d918901cd126e0159190847318e4355930909f2046c5ba82388903113c1004479a77e00a492c446d801e11d2219d259009a3bcc59541c7838e02b220ecaed1d69105e20b942882af4a9c0ab44178fee1fd43f58f111f2910260bd85c7175a1fd4a11440783021fa21ffc27b0db5055e1de830f1a3a055a1fdc1d7159d0fbe1a7845087cf09141c7c32f03120e3a1f2c27f04f6019a102c32f16fa200c10287be87b751fc08743bf85120f921c9cd4101fe356a1c8c2c110ca3ed482e8fec871f50b4087437589fa0a2c1ba818b01250dd627e866686e3176c232434385222952187c2af061d0c462c9821a855f2ebc157831104350d0627c833d0e321ddc2d44319832613e498d430989f20a2c18c830903320394a5d43378b2613e40c7927b22fa169c2aa855d22761d9437d90c1082d0c761498752863313e414591d7001e19fa187c30f00120c62179c35505e50c6652a8157051630f2189c1ab294d0c4635584df26160c72187c30f0626002431c86ab063209dc13e83108633002418c90891832055a196c4f90cba323c2d0431d8d5613e431c83cf0d322dd4811431998ca055a187c30f237e0c3c18c831d00123e3474c8e3b006e308c13b8a54863b0c3c18c8f8d28f60c8218cc31323961eec786827b00120c6418e8cb511ca0f9a18ec27b00123ac46338c6507cd0c6627c832107b623942c9922b19250c4e18780530d1a055a188c75300f50c3e004830f1b1200c403e84550c721aac9e28eb7093213e4829807b04fe2df4832930f0f761efc7cd832d23790c3e13d8009062211848bd830f181a0f9a188d3c528f6055a187cd0b22f6302a183c24d059e1eb41e183c9105a1cd41c942db8aa2154c43e42d7a0ee4fa2162c63d0b59))) (q (ReplayFast.packedGroup 6 0x2243e087bd0ff621bc99c93b3165206ac24a8ee3269238f2095c681040e3b7c6fb8741026639c40c080890f762eb471e81c902563b8a0e4c2071bee060434080890f762eb471e87bd10de002476d8d150d4643ec24a904f01e615bc3058fbf119a09b49a341339dbe002476d813304c21a8c771864501c20722130cdf70d023b7c2c9818f040e002476d8189146e2c3c070851d097e099c8bf413380123b6c09982298d461a32099c681031e081c6fb81890265088e2e384e922b9022e3ba84470f3213ec8a08199050e022c8b092fe82670a54587412b858250d443240f9a32a3422032c1930445013e01c804f00ca03e46b0849d0256387c9d9886d1e2204cc32c82cf1d96384a099c49d243904ae027803900ca03e43a082210256066427d80091c8604cc35183cf1c9504ce6b0849d0012390c28185ff1782176c2a782d0825700e46dd8d61093a0024721812b23221a8c01492591c9503e601c8065009e03e4a5c8261059e0d5c18986a3026600246bf8da31ae236ac2e3822927cd098603280f92972013c01c8009026635fc6d18d510b8e06ac0e18dab243a08a6303851b092a3e3c1148a46826712740158fc30d1503e6027822100ca04cc07c86a3033200242818261059a127472993310a9e44bc939824f087a0dfc0d7829721d639fa168c14d096218e41a142cd89f60f3c6d542619b463ba47298693266103e600482610b7e3f54103819909f61d0468383430ab23054103819909f605342588343074e091430180f9065e189c42885db068909862df8da28267013c0328bf9001204cc7ea81c984ca0a54258946082670b4c6d1849b1bf904ae5fc8fd504ca1502032c04f0a0600e411080650256387c00485c71c864a9c22e8b2910ea20740e480210012390c953845d0d4631bc3a09377040e4cd41228132839300e40048e43254e11743518d231b7504ae3a0803900120ef472140658442013c3a0812b0072019416692a7044607240c9820706260984351831f081239fa130c193062607141688b65011a171c6df8260859b1d0401c8ccb254e12d4220946104ca36fc3ba830f0b8e06ac26a82cd148e311419140658442013c3a0812b001201cc2e383c505ae1324032845e85af06ac0ce8193040e0b5c73b43c5801201cc2e381c31dd206ac2818039199637f48c0827b1cee3e8424a9461148e0a5495d92b4846b171c0e1412b877a425c0048dfd04f6021c3dd81491faa08d49888207025e04ac975908d1ced0ef695384b50292440c0a68c850aba23c412c90771f7e104c2cf865a86430c840394357807252e41678624868712c43178b2d28b6180c45542d1a12e4d3c31242618042425ca0a81c506262d5a117c02b1e0104360048db6809f0884027822f1cf6043475280391c8e40bc6d3410d821a18740868021007208bc0e28e7b1c8e3a940d5807b1a0e05ec5d687ff0686098491580ed065e1dbc97b87cd05a22e148f543439cf634cc3a08342845f043411782cf807252e4167422f807204340c98e471d4a06ac0109279050e064c03d8429030a0cbc1179319209a0cd458d422f8326500c5748aeb07364e32086c0391c8e3a9470081ab04f6472c1de8eb10f76369c7728f11280e0d5a027c0391c8e013c84b8da7021a39ec2c681af21b61f243f58e7b1faa443c03d410d8072013c72384fb0b26450403d87e10ea244bc2a790971b4e06642888d33049e341c08690e5087a1f2424a82d310024fbc301832f14a6189a086c24f0b2606dc0158d311a5a34cc3a081a1036a06cc846803b01d20e2c197810d026a04f410084211f7e0f141178831106e20a4788881b115a441435282e6821b016481a810c809f00e47238e01009e39ec0d7851108a6472c3dd8f110b5633f404e91010c6619fa027ce010072391c2888d3305aa369c5fc802b009e06841de912904ee081c0ffc4470259013e6d3818f0b2606dc69987410076080c0ff84471f7e04d403d827d0312433451d849505a6013c8b042d59c0200e472391cb0f763c4416a81a119fa44047728357a54e3baa16ac18f1c0242347d4800d04f601ec14a818925e22c2c9a583a307510b3e27d925d03260034049926516de4c64167836104c6295c82682d4859f072c8e79227059d0d0e27d83a70dde1b8c37a8021212a01ec214817b04262bac94e842b0992088c9f0813085af14442c6817b082d0b3e20d82ce85ab099c167426183260d0c0e2903f0c8508a68e78f4f0395088e5db804509f60084264909504462b8c47886170be2098412c935b24461bac32385d3216e137c16b8a2f0736500c1ef8abc8447132416a91dd074d019627d8021099242540368065190a4c4409883b707520e9c85b85d70c4d01461ac835700a20eda07cc4b103321b8c30188f10c4e176c235854f254242cc2c280f9091e088c00582288d1b4a9c771468b9afe01cc46785011d51070e0e18b288cff3b9414b90eb1dd5191632282c121d504c62c281310b05104e3ce84130f2504c62a3813084433e3411046719bfa349483d8670844319b41109121001237f46d1855b265e12f42c285db190d19d6015824f1a0e2982338d141040a081a336c74106cf129c1b346678ab613cc12886ae8cc33c2c43742d7808a0b5a32dc79b21ae107c10046599bb2354496c8dba8c4b0c4c0e28a48885b164c279912a86cf) (q (ReplayFast.packedGroup 6 0x4e42b944418556338c28e919507ee4a8c253904f0867407c2b585ed20410aae08e800905564f1472142ab855600ac2ec93c700124f1446c8e768863381c0ba9110855700249e28dfc82533ea495a82ab0251109e9bc8dcc825b0a04096412b8e5204aa20bc5eb240e129427a911b0c4e1c9c30190b485c3199465882e1237104a609481ca87cf0c4c39e405f81da05fc197805e86f70614905431787ce18c205cc4a7209e15ac07986030a3a465499192070172039c2af91a5062e0dea05cc4f50c7a46ac05c44098a461a84012408b8a461a8404543df801236921edc5ef0bce003c2a683bf0df50f3e8b0812485b3084c13741438d76113c82384bd0f361e1c3c183cf0bca0b640a192631de6182497c43cf8d76113c3cd87830f0e12f482394490c4e050c3008884878b338c1dec51b094a122c35b860708ee12a421943a39c8a01d4721437f9c3e01d4710437b8a3a012c2b781c686bf146c258835b89163f72187c00910c637ca166c28525510abe8b0879a84d315ac2b786c302b23d348b082ae84430a2431f8b80843b2a4c144863f042a0e5c1398019041e084c163915506be0d3420d93fd1ee613643bc8b1d0cc905265c18b15011a29ea08cc4c90d7e32042878657069e0d6c10e4071807e1374324807080cb1acc03240c99f1a025606486bf059a032435f80951d72425c187837b0232002404a8ebf09920524642819b01922a6c9538585088e1dd411082688233032435f811906f602546f2809501921a84451903d0861046604a8de5012a0a5445184950292019c0e780530b0a157419e8e2b065e04640c48b05031e398a1bdc0951d810b5e81e90250a0a38b216ac27d040d02561878095059b03240b581d2822b0cbc0c48108812b032408a809484d30e8c877411585ae0b54166830f212e032454d8345008a12d41de9097052a09a484b91030a9e157419e908b1b76052422986a1039e014c03f8e05053e081c1978b8b171a2b5c1bd872f11861e9c957813f22023a4408a80330f921f2c3d1884b042e11aa166c30f05aa0b5c0648a9b059a011425a837f077b066c1108b4b088e1dd4170848d07474d6c2a3861b0c161e5c2ae8f750746458420f800f058e10aa1bfd097052a09a404387bf0fae073c02991030aba153c19e8e5b0bbe081c1978189020e2e3408780eb168d0b36004827b010e1eec788837f0336111c7218ee9059a44021bfc00904f6021c3df87d70f763c44881854f1c863ba41038b63065e062496142d58192025416a830f212e380216ac30f05a9048e27c818f024616543f0917d0aba474a16ad09706fe021c3dd8f0d05aa391c8d98e7a86ff09ec7004357a3963c4c8804345801237f2193c5db1bd90c3e35f80c885af1acc06442d180123b6a166c1a11ee907ee9538e04839300845db90771721044e213824d05b90326012811301920dd20abc7e102a9053641d88028227009457681130966009403a814d0292321427c87710f3a1e4c20987890de61d1c83b825300f1044e01281c9009201d40a481cf00a613242c185850a8a32142a385710a9e1724089835d06c246dc86b850f0842091427c87710aee19ac9c787930bb6193c0ba81fb04ee45849148275052e0b340ab8ddf040a019a0abc2d11bf237a4351832f02ae2ef456d86ff168d0b460448f4505b90b367a8846b10a2207416e80671bc2125c1978b7a839300940a4807509f21dc412187e1039201ec26485830b0a104c3c9880f0a8e153c3c485db0bc61bcc64883a7271e4f040ba8277048a0b347a883db1cdd0b361ed8dc8839313e48a084470336164454f8b168267104c7f24025809e3b04045802500cb013c0458ec102663a2421882611b163ae46708ce500ca102c73140658012019475f41339d8204cc012c025001248c475f41339d82338c2188eb9212e362c0cc84fb19ce0e9c7ea806702664de473141338dc61bd40048ebf093a114c01584fb0a06339c2c9912f0b8a153c7629331178221244268f11064e21c404c85af200d022e0278ec11bca022c74480091d7e04cc6c580e7000e398c130855b246e09940e442619d82171c21882611d7104ce7608de51d12171c6718f8d08623ae48c08ccb1cc637940048ebf030628d4220819504ca29b2045c04f1d82338c0048ebf01163e347ea82650265022e7608de50a06338c2188eb9059a362c5fc8fd501162364731408b80ce37940c7808b059f1ef45be42cd80120ef475f42c1865e2dda136c66f1b6109860d5924e84a300ac90042299f12470a110c4d509be45020e4c4a509ad04ce279855b094a407c31b8251052a518407080f30b9e0e9c0fb82d882571c9c248411d99c60d9a045c49d27b1013e110804f1dbe04ac08e808b1d363fac738937700423b2c6ce411d8442013c0958edf040e04cc74d85c7023a39c4a1494090fed047676f80091db604ac27d8593023a1a8c8958ee2823b3a6c2e38193023a2d0a099c4fb00123b6c0e48e71045206641038685016e04ca0e4c0091db613ec0e482298d460f3c77141c98fe204ce71e90971b3a13ec1e786751dc504ae76f85031bee002476d812b02663a6c2e381c91ce2001c0bc8d9d045247a20e4ce9b0b8e140c74d8df700123b6c7d481a11d0233ac8f481390d461a346ce41339faa04ae76f8df700123b6c103868102563a6c2e38429030e) (ReplayFast.packedGroup 6 0x140c01286a1178214ac2ff854f10da176c89792a10b4a3c443b6815720f647740a5415798aa436c63f4153800e148c03480f1093a118428180250d422f042a78b4b00ca1a842918039093a37941f282d68297002475f411d801e49ec85240f18d7e03c43b884f919c60474121855d0aaa46e4796411d8ee2338c2bb931704862dd2078c0070a0601a424e8153023a03c41368dce81e31dc42918075093a03c4350852b1de20b5a08ec50309f21dc43f0814b1b6204746e04153800e140c0048069093a054c6f0815700e64ecc2e3886f0b961ef413b80850c9a061c3be806682af140c0a5c4f90ee2055c0a5415380d214748ca852300ea140c24e8ce30ee2054c2a785550aba2f04a0683d10d421bbc7f24153a32a338c329414b893a03c45bf8084823b127486d80ed035e1f24703942521bd04361ea8f4282173e6c2a785db0d7e0cfa03fc1af030247c2003c07f1d92001a07bc6c70ee2236c33192e3048616842e882c4800f3db400340f1893a3952003c07f00d2127467180f1001203dc6fe8007276639dc43787bd010a061c23b40f799c601a403f80f10aa612749d9886f1096119c2a788711f36176c366833e81e303dc03980f101860ab4366901d021606f427080b082170ab422786cd203a1e6c89b9161200103de28e804b232a03dc86285031a0212c4305904f0ade042c83e834d298a127410392ed04fe48ec8f28af70a9e176c3508f408217089c2c694cb222903de6ec80c3149e11247a181bb25360ac4025851d14be465477984b1029650ac7e483a480ff01a4671811d00fe03dc08584fb293e154a085d269052213ec62786c327fe0ff207bc069023a01fc07b8139093a4ecc765886f10e21f547cd905f0002042c7f58e1281ef0a0c10c8e1e80ff0474034807f01ee04e478283e907e503de18892690a0e127411380f70d423c142958bc110da040c5d640f789f645b203fc069102204741418069023a01fc10c849d02a6003495a833680ff01a408e821900e600ac283807f09f61274230845319c6081c19993790a56089c08686a103265054049800f06864d9c07b90d6866f089c19b87af1092479c2338103229d0cde78883e6843313ec0cc9286823b01a424e80ff00d2047410c8daf0aa6176ca3c8dba823b01a408e802b093a3db47e18dd8823b49dc08e833706890dee00984d324c50cde034810d089e4b7c366879b1faa1d848b08df124fe00ec213411d8cd2113c96f86cd0f363f543b09161040e49fc01d93791b95043635b850080d3043403480091b0e04746c243218a3a12c4187d04f02df15ac187406980d204340b78a8f1d710c6603a806480d304340b785cd00d214746698ce30962413c2b58eb9061f0f4c30a4069821a05bc7128ddf0b9a338c75c830f1d06001c0d580692726061c033430f99a6048c46c8e5c82df043408e800902dd05f621992a282df4f1475f410d82de04340be419789f243e45448d6a82fb3db46ce416f821a047489881438012368a096cc1502aa0624096410d821a050c0b7912109f6065c0c9819900e6002419b416f90c6050e0868ec9021a338c0a191210a4600242c48eda828704346718c9709f6050c68d8e3f1dc600ac9348e9d02721b0c18e85c706f63b320a1d09b0286064c0b78e3d1c320a447d9813916de4c649b8817c82df00ac0b7813925b21f2c7cd8059048a064c2c98e9303a60d0a0b7c1930b263a4c74d4143a1360c640a1850521ca1f243e587eb1f360c3c01584b102720164122816f0d86516c18e81390056171c765920b030a3992187c02b1d36089c1e5817f19163a320f4d319066905f69348e1902fa164c0c98c7b1c5e0d0431d417da4d2050e30f8e18821b07a4086817d27a2050a155c7871de623c20becce303d2043427982b70d6e4cbc0be838c821b07a4671810d06be050e291807505a10436086852303d2338c0a180df077a01cc128800900e6156c25e85c7064248dc71883a522cd04360f4830f19c604341558009187613cc997838d8bca17b41c642ab89e60adc8499231001e0adc2dd92ef1f9d043667184f3078a04340398009187636dc015855b0b8e3f0c24a8af50bca31f41d3410d821a4f1c0048c3b1b8e03b421841e999c60aac22081e882b314749ed815902d20ce223bd4c5040d1106220800901f211dc76d86c30c2a0ff42ed854f191608147634477888211dc2468e9d0a3a012c00480f91a0212c4281860b209e001c2e3856f1ce641f41a694b523d2061ca628ecc891b123400480f90a3a0a9e36182a689534934827448d888211dc9ed81a103a63a6ca5585c71ce253140e08207030e02143e087fb29a64ce223bc009218a49dc76d42699a0212c4305860304d2413a185c19b0406406c0de8ef3061507a6155847703d108be71f8e9d0356060c9c941e9891a0e841178e3d0d8607a224dce190a0a05c2117c48d19163a6ca60822e891b11047b68e3d040e3a6c0c3908e88ef0aac23b92771dc511de93b8e3d0882141468a88d91ce2063c23b812d840e110c09644778b2600ac5be827f03120cbc3e187bf23e220e43eb81a102da5004074838b021e4b741e344419eda37da155cce30556110423b84bd0ab61b34333857b0b0a15b40a7834f04ba143a23bd3c70ab613cc25e8475055a030c005800f226e3c8426f84e1216638242d04447810e))))) (q (q (q (ReplayFast.packedGroup 6 0x52ec2fc854b04963bda0e1c51d232a0ac40a9410d821a054c0cc80a1059213f4024852300ea18fc14591d7001e09cc63a8415058e464c1b18123214a169a086c10d02a7042c29180750436070c6a98d8102a6365c1628d63230231ec6b941538a4601d408581c3183a086c6c08d5302ae012413e80870f821fec2e3942902a635ca0e1c1570436042c0b68bdb1a8a0cc416b8d490b8e070c1308d408663042c10d816d1a8a21740ab42d782ae21dc3fe85c7038650a46a08d430a3a18a210dc10b0092148c03a821b183a168c29180750216086c6a981571b2e09f404387bb05ae358c9758bd31ae50b5e29180750092340408ec4b1023a413a10dc10b0092086c0cd816d17b613da162d19504c31474008421b82ae042c024816d17b6086c6a0829f024606f66a48d43037a4bf210dc0490a4601d410d8495209e0474079421b821605b40ab84f90d4614142298bb910da1dc43f08d430cf218cc3ad85db06f1072e30a86bf028a193c538416d8c7e01240a2c7710c2a14a435f85e90bc609dc121907b065904762b791950c161afc0a2410b8436072c085800702da047400482c900e6148c03a828b0bf23b2c73c421b8396086c00341cb8216001c0b681ca823b072c29180750332002408e8d2b0781047624e85050d462ee42ff8bc110de176c2a7884b1f3e04720e5c49d0a4601d40048dff0a0a1a8c5e0854f066217fa085c49d058a042c267918b109a1a84438934482170b14130810b000e0b2424e852305ae03940e584690bb60c3e27c863f051652ec17a85f921490bd631f93aa83971274291884d1ca621c40e542d78a060b1424e819905ae14ac5e0886f0a9e212c08ec19909f218fc14591d7023a4e1216bc6a1009219aa162c261021605b400380490a4601d46248dbd1ca64cc4136c54f0ca5098624e804904c20b14267884d10e209b4350934484db0674149877d0cbe09b435c42c584c24654085816d0a4601d415f8ddb05ea154a15fc19b07810986130851d232a0ac6024865504a909b6025851d232a0f4c2a384a884c305b4085852300ea37c4003849d049e09e48b485db07c5095628e919509f218fc145866523ba139210dc5050d460fac2ff410b893a042c003410d8a3a02dc08641cba7660dfa0b6c00704f6127402486232379042e28286a3177217fc5e0810b10e1055e09780a101e2001c0348ce3191635440b680ff02ae06ea0b6cc8b1afe487424a904f01e615ac9a491950c061d8c0b641bb8eea05b622286cd0826435a0abc4950a360d6a097c0a101e204b63ba92de814303c400380a10b2606ec67180f1025a02840ab8ec909f6064c2c98283245a0034005800f02da468c9b3931903964dc41b2812f043312c424886030b5a16020abc009000e148c0ab80751b46055c0788ce306bd055e050859301e2001c0ab81ba83d315540a541bb8436050a0abc0a101e2055c2c9821b040d055e00380f101420c446a88069000e148c078812d0142164c0ab83110376358406f80ff030e02143e087fb092a061c2e381ab267228d4523842102c60e9459a41bba7b635440d081c1030e02143e087bd0ff621bc2e3915d2672056635094d282af086c6bf40a181e2001c050852300ea00244318da28143338c034800701e204b405081571aee2fdc5fd8d6908160e020abc15709c635c20abcec909f60a0c0ab80f71b5605ec28184531ac203b42e3886b25ee19f4a50415781ee35fa050c009025a03c400380a102ae218c0398d6d1a9a46046ae4157825a0284078800719c608646a88d7f02ae09546b441579afe06246b880850f7652ac0dd40ef89f203da050c009025a03c40038ce302ae218c0398d6d1a9a36442818181210216342e387bb23d2219c350836d01de028480b4157825a03c4003800902b20f7c03981571ad905660ac8d511afe07a46d54255a956365a0f4d4ab1ae1055ea558d4c825b07a40c7859301e2426c0968e93040d04b6034800701e207a45e98d5104aa2f4c0c7846104fe04b4197849525be1b343a88b2d02ae0bec1ca425597a645e407f8d5083d303c484d80f1000e07a41038d691a92023c12a8d5883d303c40038ce303d208646a841e980d2001c07881e9092e09846b88da30302222486287bb175a3582130c0f119c6086627c828501ed07a60f48f6d1aa107a622980ff0186023c1568d710a0609fc444858d119a1eec15f81a10b560e2c0558633200106f6a28817f1a8506ee5d68d6282af2c342938b0e81e3001c07881bb1ace3fac07880070376359c0c9859300d2148c03381571aea06f401c94b924ba00340c2832f02da07a451641bd800e055c07881bb1ace148c2fe41bb800e2fcc5f780690a46055c6ba81bb092a077428185c70fe6158c827840b1aad06ee003815727ce35d20abc0071b16001c078819917ea338c36c40f1800e351c0788d7502ae102422b4157800e148c07880091b0e35d40348d4717ea338c03a8d8d2956359c0a9c5930b2a052e27c8771271e185435f82770c9e0cb2078c0f1000e362a078c0071a8e2fd467180091b0e03c46ab85a300ce048c2038d6681e3001c0048d871a8e2fd4671851d01e2125418740f1800e13e429180751b1a141403487711caa1f843508d670cc214aa003c52301e2001c034846102960984744414b800e148c03480f10072127467181530332) (q (ReplayFast.packedGroup 6 0x42619781110212118c002880283cf001c85381c283cb070c00381e50042032c853800722b601ca0f2c1c3000e429c6ec41c3800e148c0648e88832f02e429181d3032e06ee164804e832f02e475c819728b2081a0cbc0b9032e37dc003805308fa06ec74d81ab0b8e141c6878d13030e09fc5be91f1257e3e843e08003006600d440387fb03ca079c1b98423103e0cbc4048377044906ee05c8007214e3ae20cbc0b9032e001c29182c901923a6c0048edb064a38f411a868c832f02e400380211d72032c8ad82d082fb001c12f80b926f6100c0b8d267026505b605c845e82af13ec80941438c3a001a097d2a70375048e2278283182d04765e38006821b1b7c37585f117c5042e0c28dea820b3b7401b8e3e8207157455240d5800e02e4291809501aa001c05c8523210a0252078c5c707fd02e67c680068103164c161407f800e1a8c20e4069877e0e64268820f22aa0fc2032cd59053e365a016c6b30049001e016806502860024032802d000e36647e98065005a001c6cc8d4d0a4601d46d2806904f6130424a84f50bd611cc2a791cb0f861efc3eb88070d7e088418b8d9080cb001c004802d00ca3b6c8908065000e01a4004802d1bfa09ec04387c3100e093c76d84f300924cbc2ed85e50bda10e41168139020a19c40394065951e148c03a8007001200b403293c51db901969e2800700d200240168df30d46472c3e1881d14b210843b88814805b01fc01680071b3a325c03f802d1aa2001c034806500fe00b46b08d9d23961eec3de8f0d10de00bc8ae8d7f278e46cc6b8407f951e00b403293c5000e356c00380690a4601d46cf8d4b046a35e413d819680cb00b4003807f00ca325c6ce40658092019403fc02d009201fc00383671b3901fe03f84a501e6148c03a800700d20b2408e80b880ff001c034852300ea367c35185051a96472c13d87bd204a21bc24a80f322ba04746bc402d805a325c0858a8f0059019628e83dd232a0952016c00700d20b24291802d012e0384032808100920d9a032c04900ca18fc03f82890a5101fe291807500fe37e4351829f01e212546f4863f0d7e14a43b88a7f04ce0e941d740f18a4601d47d88df880ff18fc29180750056141c04b80f11d9a346c117807f024639ca078c02b16c61f243de808704ee14a2016c0070a4603c40248367009200b4081810b800e020403441038206129c55c85eb240e002c00791dd02560efc85a4103800e01a41628e3f1b6a317435185a3093500b60038523005a03c603a86ed03a6191471e402d800e01a402480f10a0600bc016849502060d9c71e4103a09e14748ca800700d2012404083f702f90206164852303a6013a016c2c9005a02042538dbb04ca0a540798b9f049e186c5b540f18092001c07885fb000e4f147178c5d0ca618542a785db040903c631f8049232a028628e833916ea0de2040c2d52049019635f8416805b1a0477184c11bed001e003802d021636ac03280a101e2040c10f8080820702840dd80f08103001c078802d02ae0f7c35b92c5014101860c98593213a4972003c00700c2042c01785be80cb148c164846100c901860858523000e0b2401c8009093a00b41d18e4b0a0600bc29588711f3611e2017c2c90a461a84027402d8216148c01782c9007200b46b08061046a35fa030c10b005a02046b8810d005e148c0048da30206153c030849509f61f840c982c90072358460a802527de1e440978013001609ac84684890b0607c47a9412f8c06153c24885750402068488087c910963bb48ee4103805a042c0408d71173a0432040c10d09f600b4085802f0a460b2401c80091b46358414f8c1518221a8c8e387c91e22212c436915d1afe06641d391dd25f6176c1038fdf08d501863518505178100be05080f10cd206ea016c10d0a46001c164810b005a52e4016849d0a460b2401c8009119e390c2a18e1e805b127428286a317822ee44388f9b10de148c43685ff119e1c342a787eb059200e40168b9d1c2500b66368c6908a6020408f858d042218d412793bf00c20004017802d0aa2040c09e86dd02b64d0c0af410d825e0434085852302da0b24351803902e235046a281ab173644020b8c10b02da1a8c097810d0a0a05c46bf416d801204bc08581571b4504be086810b0a46127400388cf17720b24004886f01ce00e43de91cb1b6e150c6d7410d8216148c09782c917f204340e18d5102da063c351810b04063ea40d0835684070a7c16a8207010e16e43dd84211e22184410141c3821604bc0868d5102da0a7c0858d7102aa4bf20b6c10b0a460b2401c8d60821b148c1648039093a233c5dc886f0f7a472c6dd410b8a4601d4085810d07be05b463d816d021604340048c070092070c35f831c8387042c004810d1ada35340e194ab00e5070e004810d021605b460382be82db05b42c981c303263a4a0e1c16d01421a8c164810d0012042c6c880490a46353413e8bd301ce072a0b6c0a1021a00240858d911ada05b46a681c31aba0a7c97d41c381421a8c0048d9127be088c03941538c7e0512086c52302a604340e191270436322c072421b8436148c03a810b021a30742db425596ea095210dc1530a0a04345ef800b033a1df427e81d52316176c35086130eb6125424784df0b4d04360a9810d0a46028416481c301ca118431f828b061e) (ReplayFast.packedGroup 6 0x79e0038e8683cb001c73741cb800e38420e4c0071cf506a60038e7c832f001c6b7417d800e39d20b7c0071cc105b60038ee682cb001c6d04143800e37ea095c0071d7904760038d208217001c6be40f9800e362207bc0071be903ae0038de28173001c61f40a1800e392204ac0071c3901fe0038c6480e7001c6af404f800e36e2024c0071c8d00be0038e28803f001c0ba818f1b9203b40d79119111d005e1c582970599002600380c91d0d001e00b8523003e01d40278007005e00240504007802e148c00f80750012013c2fa80490172001c0b78edc809f00bc2918017009e007c03a80b900fe38fa017c523000e007c00b804900ea00bc00485f5099216f4017801f0a4601d400b800903c900be2918007005e0b240648017009e007c03a8dbd001204741d1402f802e007c2918075005e01cc0048095014317d40b2409580e600bc00b804f0a46007c03a807f98e20592039c0170a46007c03a800700e602fc0e44073802e013c291801f00ea001c6de92431c5900be00b804f0a46007c03a80b9000e38fc05f8eba802f001c017803f01d601cc264816d01d6005c2e3850501ee03ac0398009000e00bc05f819680e7005c2e380b9005e002407c801f009218fc0508007005e02fc0758505003e02e475a807f1a45005e2918007005e02fc064804f003e012400b8073061a0c82017c0eb0a0a00bc2e3809501ef1a8c691409581d60254003817d01ed025601785c701d6007c27c8505009e02e4a558e0d18f638bc0c391e90d4652b4712402f803e001c07580830092148c04a802f0192079c07186a304f6072a04ac01f09f2013c05c80070a463864a56809481ef002400f84f9009e52b471340eb800e03dc0758523003e490c064811c81ef001c00f80eb23b2013c2918007003e03ac92180c900e6002471386a322ba21bc3f5922b0bfa383a075c0070992007c02480eb008a04ac2de801f0a4601d400380f70592032435184c9009e36bc071915d10de1fac91581431b5a08746d940eb81ee148c00382c9019201cc004801f0d46457443787eb2456371c43b87fd10ea207441985c7187230d463d8deb0216412499a8279065e03aa07bc01f0092001c07b80bf185600246f0816f8a3a05bc87740f7803e13e402780490a4601d40038c211b621b0c12f8c810ca61dc407b8555035214841e941e7809e001c29180c91c2d079600391d91bfd07268ec8de683871dcc21b408b95ce2d42027c08b0386007c045802f0ee21a8412180490aee013c0e780970a46038c2e381ab148e45f40e2879d032a41320e1c01f09f218fc14583aa8353001c25982430092097c9e0879d0826182c91c82f8832f335c0b2411d803e1afc08e4143803e001c1d0832f068e1afc546408b805e013c04581cf012e007c29185c70d7e178206acec718f639b2027c04f01aa050c01781970352148c00f8075198605920d4c1970d46328c0b241978a46007c03a80b91d3a1a8c741414381aa013c0a18073000e05f602284b502db04ac0b2c01f00921afc628865316ea07a20a1c0d5009e0024291801f00ea02e400380531d3a32a4653802f1d0609ec9f5829f239640f4123824d0f861eec40e8f1105c644045b1840100660d24430849e825f062408440f1812e03fa027c0f1009e1a8406a8073023b001c00f924309fa008402284b5025601245ef87710c2a194c2aa879d22fa104c9c78299011a0722078c523003e013c06a80751bb61a8c0178dce809f013c045ca8f003d013e06a802f012e007c29180751bb6373c071829f0d7e29fc00f863f0d7e01243b886150a52462c8da8267075e3742017cf6d003f001c291819702d6022c004802f1c86013c00f80b923961ef443792a710ba1172017c08b005e013c00f80f10115013e291800701160b240648197003e020c665816b1b7e387c65d8cb700e6472c3e187bb0f7e207478887d7096a4a9c754831f053e4fac2608b6322020b8c4348245048e00cc0d084010f5a01e44208135051a0424217401f803e001c291819702d6013c6dd8143000e148c0cb816b011600247218c6d18d202e41038d07030a0cbc01785c722ba21bc43a8877254e1fac419881d0ffa11749159335209203aea13829d048e06a4183404f81d6001c027861d003e022c003823503f5013e027801e81d7007c1a2800700424ddc027c08b040e061401785c722ba06ac8079008803f001c291808b059203246ec8523000e022c16480c9032e01cc0b58e1f096a4a9c754829f008a013c0108cbd26ee081c97d8227032650542c993ef225e430430191dd003e488c310857502c9022e07580070a46065c0b5811d010604bc71585070306171c04591e8825f04740758007025e001c291819702d603fc12f84951f5e1ef4437816c825f065c291816b01fe4a9c24a812e82db4574350816c823b001c08e8de500424ddc08e8de5040e001c291819702d638ac07585c70a0e33946708185065e102c2048e630a5a3c0443780010faa5074087411d823a001c1a2804509664964097c6cd02f903ae0e181e701d6001c097807281d7079c00381c3032e148c0b581e501fe01cc02292591d52387c2838053040e4bb413f8b7d065e1f0c3dd87bf100e3c443eb810901d6118c401822d0006082c8f881b30fc903ae197827f000e014c1c7810f000203ac79982a10fc9))) (q (ReplayFast.packedGroup 6 0x19c7dc87c90fd646cc9e38d688067144c0138065017a13bc0e7818902ca09f414f80890f861eec40e8f111f72440404d84b7180a300401a8033020e044c0da8b4882cb0624013827f07ae4f1c6b34153817a1ad4032402780d2019405e8027005a367c3418d850d6a08e2034c0bd0d06054c14b802700d200b40328097043a055497e8d6a82a701940138069005a367c05e821502a605546b583ad1b09054e06d86c903a101a603280bd0686019405e8023096e01440a9809700d1054e393835306c6098c66d406995260a2431f8557045601a485a923d109e084c1204069851218fc2af8767077e01a4107860f067502f6032802702a6087c18e832502ca07a405e82e31572155c2af828909ea0c9400584710ee60b82171c4f508ea0f6c23940bd82a605940328027043e0c9418e8075012e0a2405e422b851218fc27a93bd09a211b20f4c153004e12f410f416580f60624032802702a6087c27a807503d20cbc13f82e307c62df43e187bb0f7e201c78887d71f722d8c0b28003000212941159011021d0b8e0a98065004e44c410f4153a14e0322032c06507fa429c130406580ca3f340144065804e3f346ce84b7004e36749e381551ae203b403290051b1501969e38d71053e4bda014c0231b55009e1838029004e1a0c13040518d924c72014c02900a2019409fc15503120b92032c0850f763c340148051060e46cc5e98d6680a30c1c6c5802980ca0a7c1838513039e009c1fe8c0f182609ec8e582f10f861eec3df8da3103a228478887d707fe026c88082e310d200a4000803500661004266881f199e21043ef85f3027e1a1c08a9298804f0c1c013832502a5009e18384610106009c04b863f0d6a01440a24307a14e08fa032c065060e429c7e683e2860f0194230802d012e07a41838d8c80cb101c230802d0592100c7e680651b2e31ec51181d502aa153c193406588c200b416484031f9a101c31f84ed04fa2df487c87bb1ae63c449248064880f118401682c908063f346d540659b4a42246d28cfd034200dc04b90d91ae6063c8468fa900760ea40329161031208da201c0c903d10ffe350943287fb032413043f780f63a347e68d8e87eb0c7c285825487e702fc13043f1817e07a4285816487df0b1428583b883db082c12781ec86f7093c7cd853f27964efa1afc2dd044a0a5c2b34023805a3cdc1f7807503920dec016802304c223641af43ef805a4f1c1bdc02d1e6e0dea1e6c4b709d63e3406e853686f70dec03a824c86f70dec1e683ef06630c4c28881831f5e4b943dd8f0d06610fbe1bd83cd03561444016818324024b9401b842d02c90f367c6802c86f700b403a835fa2420b5a18cc075043508fe7e680c8825b4b646d141238ae217249b640cf89da0fbc06e853a805b00b403a804189860e02016c041005a048c0868319019e03dc46c81e5031e164c0db851128f6080435b812d089e01ec3cd81890f0e4b9477981a1211a0dec24040cf819e0c62091c041005a043410292d90f921ef43f5922b03ca0c6411f8faf01ed00b6086804100a6025c01682d706321d0407f835f05a500b6020802d06320f3450f9379039100b63a08053049a47fc169802d06be091a067c6b7019e048a020c041021a0982016c2c900590fa607f84950d7a145c995410d8a2e3f8a020c3e9021a010428b81d307df131499540418632082c02083ef288203da1f7d0a7040901060658021008104361f7802d021a0fa404b80ff092a1adc299410d821a0fbe27684c5204d04361f7802c808703b40bb8b9680830b2467186b704be132451e810d219e010c020909e87df2f1c16b43eb9f964fa21f4d20f10c60c621f3d02107a90cde2788a5a831713c4068818b01261d2c00683368047008c06443e3819203e21f0c54f0bb6457a1efc27b03cd0f5e97588c687ab164c08d43cb85f246040d443c589da51aa11fc193047d09067d38240878346040b7434994ce0d2453141298252530a1dec07b06662db21bac0d10d820dd211ccd991b1e3ee413e8238875f1a840dd43ab8c7e0a2ca5d8ef6860f03fc24a900485970b2c183407187c201c21c7c27f071d0a9e43982a6822709e4089436da1ea0db21d1c20f23910e662f1911285eb13f417a4395869e0fd21c6d41300e90e0637b8074860f08c4183437f82aa0212083c27f16fa1f0c3df88070fae041c808845b02290de60c480ff02132df48ea8108847308e43e443778ca214f21b9c51700e90d6e214827905b90d5e0c9807b029218ea1a4d155081e0fba0bdc02b049e467a0a4c4fb067a1c4c38c921281170e840e781a302f6022c9478148868b28fc8268a7a868712e42f5915e867f18fc19c8b7523050cde93283d702ad001e003910c8667001c8cc4331800e28aa192c00718150c860038d30863f001c775431d800e303218bc00719290c3e0038d3280f7001c03d430d800e30f217cc0071c050b5e0038e0085a3001c68f42c5800e3a9a161c0071a6d0afe0038d2c8563001c6a742a1800e375a14ec0071b910a360038d3884d7001c65a4265800e319a130c0071b4d09560038ee4849b001c7524247800e3b02121c0071d6d08d60038ec2845f001c66e4223800e3362110c00719bd087e0038d9a8437001c76f420b800e3b62102c0071d31080e0038e3a8403001c68641fb800e3b820f4c0071b51) (q (ReplayFast.packedGroup 6 0x4001855b1f1a419c8af800d0bb6200c6c892b5024235b2021c5db073d00f659880168033510400c401b848a23c200cc01b0032005c59882511b31006e01180190306006c01e804300ca3b6c7c6827b1b46508404440658032006c01e80430306005c0138083012e0114a0387c90f7a1fac044922b04fa0352022c4ed079a156c25b8f8d09be457c06e83770b41010e14f91f6807b006c01e8019002e025c76e810523e6308c739827d078a3b3201ec017004e020c04b803c8037510400d403d9f1a31ca00dc019002e009c04180971d6a156c01a8ebe8033510400d80191f5e1eec78892d9002e361c2628a4308fe13840a28ebe8037005c59880170032290c00d86c901e2125494484e10289006e7d787bb1e22510409640199f5e1eec7888461005a00f400c854f003500d6362931709be033a00dc1ab230233f473c8f1d1dd1006601e8faf0f763c44230802d0306005c6f685db035633f46948ee90d8a15da00bc027002e006413d801b006a0bc41dc401b802e09ec00c80270106025c16480e3017a019401180430216081412691cb09661f0c3dd87bf100e3c443eb8b630036000c000821d066601ec1a38f1f065e20ec5424043802e00f400c4035830600d4044403d9f5e00d63dd8f11280d006e00c80172202009c18940198046009c16281ab0046009c162806503f63ebc3dd8f11051a0b0c041801a802f019401180270106338c00b82c5051a07ec7d787bb1e22006400dccfd02da0f2c2c9859502960c7a00cc023002e009c0d582c4802f009c00b81e7004e3db4126401781be011400b801900f63ebc3df87d70f763c440c180bd004e020c04b8f6d01c603e4259832f23d60d1c0018001029a2a1200cc0df19c600641e0828f01dd00667d787bb1e22059406f4017802e51040954017808a3ebc3e1883901be060c6718097002e01ec13f832f00360de401a82850c7e006201ac097008a3ebc67180df002e01ec1bc813b065e09fc28987bb1e22069c3e18807007a02f467e8099013a0b4400180350546207c8f68224803306840eb902904e60064292401b8306009c0418097033e0a14582833526d63e5c1be83fa802f3ebc3dd8f0d1e22144c0da801b02fa068c02180170139006e92a863f1f5e1eec78880bd0046025c8f98f1501fe065c18b8297092a10ec00d41b59f5e1eec7888165842a0a5c719404581be338c0328243008a082c8f981e523fa31ec1de404580ca02f410f82010306144c0138097008a12cc0d582850c7e0e8c0b287c9013a47ac14b8003231a0b340078faf0f861eec4038bad03ca08541cd807b247209fc19788be82cb1ef43f583bd245604a40f240df81be019410d40dfa40200040018faf0f7e1f5c3dd8f110f86201c0c18097048e03fc719829723020724a61807b04fe3c7c197883a817b037c0b287bb1e22009c05e92d903cd02f601581650f763c44011802716c602f20b2c0df004e021c7d783de81bf037c032802704a2081206fc0270106025c02980df04a209343618285231603fc03d837904fe0cbc02b934c82b3516403d4065a78a01920a9c023280e0c7a00dc2810746097c86783eb24724fa421f8fd10712005428782f7003502f696c82c480cb009c1268f8d04c204e42ad84f3097a11d4083800d00f64ad4198402782a601940118027017a1b3422790d70f36236420c841f0076072205ec0bd0a260194013830f048e0a7c46c8eef039209dc0ff82d482a7009c46c80bd00ca2f4c0aa80850f763c44882927702dd02f60328023004e054c0328023004e0c7c05e87bf109a0a3416184f9278e063c8be87e124f607ec3b2854f0b5a119c8ee849902d9054e46c81a8817b019405e83bc8227435412b40db8dc21bbc1ce849280cb044c03284ed01b649ec2aa855d0b26063c0db93c702821a0c669815325ea0f9a0a9c06501b64f1c089868319a6008c276927b0aaa15740a084c320420f54a2385310b0607c40fe82af0075044e089806581b601940b2411389da036c93d854f031e164c01386830226126491d81892712019a089c0db0b26063c0db84ed24f6155426181130ae21a0c0118153034200ec8b0823703120e5c03341538a22009c972813f1d7d044e276927b0aaa15740a085152492122c81040db804e2364276815501b6153c2ae85550ab6044c6718153247637b424c85db0d0631fc72f85152042477483d811a82a71a0c72e411380ca054a06dc113004e236426180db262e056206dc4df17ce036c9458e6282b3009c46c86831cc5044e261806502b2137c945811282cb13b43f087710225004e009855509da1ca497a83a90b5a0f542ea8cce82b3009c46c8153262e044a0a9c1550046009c2a7855b022639cc91d84990d6a39e2089c023004e056416a8153004634fc69e84ed031e49ec9e381130a9e15547718689261e492424c8ee882b3008c69f8d3d09da009c0cd933d02b209ec08941598046009c0a9c8d91cfd044e011927b278e153c7718e5b261e176c24c91dd1dd102f663d837e80cb009c0158d9516c500ce0ac82dc804f02f47e6802700ca02f401980698d92289a019c0690066044c0328027017a062401184b70946306c6c6827d0d6a0cbc5be8da50f861eec3df83d7100e20e478887d71e2a33f414d81b305960e3c1f0822c8227008c6cb4033804e01a40a980331b22) (ReplayFast.packedGroup 6 0x49d201dc0171be2109c6a9402b806a007c2778a888027007c01a8fcd004613bc00b8de7185614e46a3851300561b0426193c50d6a00646ef8de100ce00b402e84990132436404d832f0342370414b8bb1211a00ec06d927b0b6a16cc07a801322c22f2201bc06516cd00d601e8023003e005c04b8035184e30943b886b50d8a033c26f8be91d26067c0a580dd0f3a03541778118806b00dc00b8097003e06ac01e80670a721dc43628577006a03c406785db0a9e2fa413b8185065e33f43e487d51002077a01bc037007a008c00f8017012e022c6168c2f008a501c6f487cb1f3618fc3b886b50d8a132c6f580cf1e4e137c6a48e930232067c12c804301a9022e01b829f280e1f3c40e835b048a144c2148279035639a43508023007a18fc00f80972866052c04080dc806f007c35a80170046025c00f80451bf2379c6ed803d1bfe00dc8f587cb1f363c9c6a9808b052e005c0118c49188e025c360921109be1dc474980d5033d022e01180171bce37c413c8ddb085218fc6ff803723d61f3c40e82dd048a020608c8528807b220400fc01701020b5c011801705f23db4075829f0a2602e4186803d053a022c11f82b125f600ac00f936100f5022e011801705f23db401e80bd0f921fac14e922b054100f600b802305f23db4075829f012e038c2c9803d0542501c3e7881d067231ec290807b04f210a409d816506b60d241588267027e09142598fc102e500f600b8593012e3db4071802305f208fc0c78c7b05620d0401e807a8103022c27e8023012e0244065828b0c7e23448eb80931f662d0400780e504de3e9c1638363029a468c93d8081073216b20a6c63f0516475c00788d109fa4d540a690a51155032e0ce81530516032c03d81930332024404b832f02da05bc189816082db067403d832f02a618fc14580cb0326066404884fd012e068c0d38b53148203947c6816d16b60eec3b88b60834f025c0e2416da51e1dc4331866516c2092c1d8929d16b1058613c842916a64a3c5c34153a36a0a9417a40cb832606640ba809100460b140f383ad044d02461488d3a8117008c18f808b05060a1c123807b053e0244064824d02a61f3c40e83af209102460458283048e0a1c011831f01220982045c097011607240c994151fd60034010926516de09841cd80cb049a04e45e883568197008c18f8a1f048e02461d78674811713ec3a08023063e0c3c076808b001e00841308091049a426c12383af02c219d41c582a90c8e09ca048d02f04c1022e0768023063e144c27d9377012249e403d817503320cbc126808b04c248cc67c90c88117066412681a300f60cbc0a88023063e025c0658247053e10a4683808b06462d4c26483a482cb005c1d080eb012e0a8421481ab0689038e071823f01c1053637786471ded01763e58859006e143424c8483256617cc2b187c90f96212c7cd91e700ba04d42be82450a9e0dc4315414b8986340a09fc41b19ee0b1a09dc24f06b504b60689446809b0d441ae804d0611048e09a823f0b0637bc2b18547090a048ca4b4105896e1ad4362823f0bd614bc1a186270aae08f42e4826281e31ad46f040df8986511c29780dd0c4e01b412c806b1ec604c206ac79d0266413406d40bd802e02f4075403d865e00f205ec29f220a44048e3819701920c4a04ec4fd051618fc9788065854a46d43324063a0420b6437d4043a2aa1e7201ec017012e03ac14f824f14a21d7453b402d84664e5c8d4880e804f13bc1b5401da1ae0c14287401983361df4255928a802f020c04b8027002e006400e80170b82006200ec769003900660138019008600b40118ea2805b008c0138019008600f401693c50032009c0218ea880af156c6f7402d805a3a7201ec043007a0064013809708c200b4650917b1d15010e0138097010600f4029804301ba006400b84c30a7a1a843608e8904f6170a021c0190592338c00b86cf004e227c27080571d424f140a2804280af005c27684c3007a00ac00c8027012e3284021932f278a176c46c82270252081c5be827f065e041c3e187bb026a201c42a857f045a158c02b9280808700640138f6d1d3500f600c8027007a35fc00c803d004e35ec00b80630d92009c5f68beb156e35dc02182cf0f91010e013801717d6018c3648bed156e35dc78a8297231a010ca4c4063804e008c6c080df1ae900f600c8017004e00f425d802d00c63a8c0328027002e12ec0168e8b23961eec7888cfd0f8620e4403827b21123aa40138017097600b4745829b052e09ec65f8cc109de1b0431f8f290cba43e40d982890ea23a540c4832f059615a41e34063802e00f400c8027013a018c750863f09de1b0444c406380c6009c0784063804e037c01b8513002e13bc360863f1e52197413b82890ea2021c87c80670f861eec1138189065e20e478891f1078e3c540d0838b052e018c2ce8112813b005c032c4c504be3f6201ec0bd0bb6006400b80270106025c011803d1f1a03540328e8b1d3a09ec04e40658bb63e3400b80d5004e020c04b810501be04fc0328dec820b009c0418e831f7209ec3e487bd01124c1c0c48c7b07ed035601380d501e33a2406fc27b05e1035601180271d5102f62ed8019002e009c7c68e971662009c00c80170106025c742827b1d42027672d80658a9e00d200cc251002e00649008037096e)))) (q (q (ReplayFast.packedGroup 6 0x4e440288070fb21edc974800100b1063613c8242806700cc07b819d14d504ee0b080331d9203da036cec9048500ce10d819b0486015c10f81610276081403681e5031a01ec0c4824f0336090c0b0813b040a07940c6807b04fa015c10f80890f7e3e6c3e1881d0066082c01890731e4500ce0b081e5031a01ec13e81b900ea00cc849406d80ea18fc0cd824300ae087c2c6806d010a1f0c40e8807034601ec13e81a70716093c019827504122ad2019c161052e0af40198f46834f01b404287bb1e1a43ca0d1c13b0a8a0812036c20128f605d40c0806d00f504ee0cd8243027605e40d181e4833708040b0819b034e142c105821b0357147415341a78436023c0b041a3830e08ec03d419b863207ea09dc27b039e020c02b82c901ce087c0b080890f861eec3df881d10aa3e6c18c821b03f6066c0d1828900f604ec214829705ce4a6c3398677041607b40188f23026a121424a916e83470b249488a4d04c60e1c09c8a208337015c127821e8027004c1c940078026001a0cac0131ac1062e0098d6282fb004c132417b8026390a0b8c0131c7905b60098e2a82cb004c6ab41618026080a0a8c01318b504fe0098e448263004c71b41218026385208cc013039503f60098c4a81eb004c6d940f1802636da071c01318bd037e0098d5481b3004c70c40d7802636f206ac0131a81033e0098db0819b004c70940cb802636d2064c0131c5902f60098e208143004c050409f802638ba04ac0130129026e0098e3e8133004c6ad409780263892048c0131c71022e0098e1a8103004c725407f80263162039c01300fd019e0098072809f004c027405d8026307a024c013009100be009802e80af01447c6805702d6086a02bc05100ce015c05f80c900ba3c740cf406780ba019c7c6808100ca05d404587bb2751022e0ca81e500a202fc06494110409020602b8f8d01ee0196032805080db13e43be81d500d7292c65283d280bb014402b805d1f1a01ac07b405d80a201ac02e807b065e017403d80671f1a014405f80c9040a10a413e833301121f0c41c8aaf079101760338f8d00a202fc064805d00da08140f2818304f6086c144821519d2028c514406d80a205ac02e877d0476292c18b801080bb015c02880bf0192054402e806d02d613e43be85a91496161c04090810f763c343be90f307160a2415d81d48103014405f80c904d60042036cf8d01da014405f80c902420812035d31302d5019e02880bf1f1a090c0b580671e3a05ba033c051017e019c7c6824302d6015c0648151033e4c4a033c051017e3e341218065979a05aa02bc05100ae47640b540578042014405a8f8d017e032401f82050486015c92e819d03ca01ec07691d924561fb40dd87d7227204d4974406180e2049202ec05d02aa0a8202ec15502ee0a7202bc4fb1dad0146009804900262a3c027807f0c7e3e340a28202808b06a4285817c80570dec3df402980263b24039401f89da14d426f853d01b200ac3b885a7003e19a40144043802636ea01ec0131c3d00ae0098f8d09da14d426f853d019a12bc00f866918d6040c478806b00da04c4988858501be084c93381f28053138427684af0ee2132c3ce841303864e6404040238ee2007200fc0d70a79007627084df17d209dc196401b8da250cc59884ed09861a0c7558f79003a006c6f785830aaa4bd200ec35d06c2007200dc14f26020d3c28740178d961e6a009c01f0026005c27886c1051633ca00bc01720c2007a00bc01f002e004c00d80231d7e362c0668fcd269e3a241b48e628047006c00f8013004613c4015803d1f9a0344a48819915c200a4006829f008635c42c9818b24f601840db92652346081c0a4855524fe15c4133832f17462e9c2d88ba48087004c076809f02fe128201ec0230026007c01e80291d5203349a783691cfd00f6009801f053e00f46bf80cd262a4d3c1da403d9f721f2441987eb003e004c01e80cd245635c41e28157040e341c3a880fc807b511c00f402b8036008c009801f1dd2368c14f80cd262a4d3c0ba92fd1ced006e011801700363afc774817b287a004c00f80d1066e40c435086748037007c00990d1002e006c75c849923fe3a24009812d003d006e00f801321a2130c00d817b1f6212640e9853d01a204e474d401b849e1434009801f21a2008c7718499259a10f475481a1035e03440308e7e802f007ca028013803e005c00980230986006c34186cf0ed22c246ec8dfd1aa22d3c8f587cb00ba3e6c6fb855b027201641228def2032143a00dc013002e007c00d90611bf9006e00b8013004638146f2829f003e130c276802b1aa23f347c68dd91e2a1f3c40e80430d424cac01e84df040e040c00d835a8087005c00980231c0a379414f801f005635447e68dd91e2a1f3c40e9049040e1b2c01ec0170026008c6f2801f005635447e68f8d08f6025c06f877502e100ae00b8013003e008c702817b1f6204d424c80571bed004e00f80130d06007c01580130d92025c0a58bc300771dc471a80ee806b0d941a9814f190900ae00f84c3003e004c36480512512137c2708cad033e3a4a009c01f09de00d4009819b0efa169c26f8a688027004c00f80351f9a008c00b802b278a1ad401d829f037a3ec401e8ac304f212646f5403d803e005c7e686b5169e2d8c3e7881d049e0a7c36082dd0842) (q (ReplayFast.packedGroup 6 0x3740a54055857a02a415c9320809f013c37786e10de61bc4374802707a2146403d829308de003c1df404f809e01ec149807b03aa01ec8c5864b0a51013e01380bb224e41141d5404389fa009c28c811b01760a2ca5d82730756059c0494027809e009c0ba805d0652010c02b818b00aa02f40308191024203b486494110fa501860a9805c80ab010c1ba8054804f010c02a83750086015c0c580bd00c2009c098406180ba0e840a9405d8086015402e80d301a2032405e80610262061404e804300c204c402b818b00aa017406880bd0272034c064808d049e0cbc13c8ad7018a2d9a030c04300aa017406880bd00ae062c0ce80278efa015401385a52096048202ec04300ba449c098405d80860e8402e80c90086015427e90a106dd0176021832f00ae062c164824f04f20c5402b875d05162d9a02bc04327c60152027c04300aa13f4027405580ea0282027c3731ef1010e14580370c7e13c436091ac806f012427e803724d2497c0194037809213f4028806700e605f4334802f049e010c63d912f02ae18fc03d85550aba1d9413c832f0516018c3ae803680870124021817d0299010e02484fd00a20664797803380660252020c12d01b100fe086801a807713b4a238f791bde07dc85940118022032c9e280428023010c027801100ba00b6364803b1d55004602780110082010a008c043002203c401f804f1f9a035424c86c1019e013c7e680d5049e0044078803109de035c2618019277e03d401687af10aa0cbc9ae8b71176619cc3ae8ba0807f013c26180430d8200fc086801f01ad00fe639804e80431b2c00f4011809e1454256928b00850006006800100f6073c7c6806500050036130831d064a000403d877d09f20044006819d00d63e7a006c4f9000201ec3be801127e6065c00680f90562069409b4011800201ec0ea854f0022156c2ed800100f6073c001803f00420ac201fc06709c2449c05391da8023000403d831d002100860c18dec803b465408e400d80ea0c7403381cf03560fc2000c3a1039e0004033800d003a0084195800302a600e2010c001003a03e42148279001a0cbc03383a1039e00840cb803f05162e1c14c81a515762d4a01fc067007200a689080028043064c2c98e9300723e4c001401d801a0004014400d80020cbc158827f003a073c1d08021033e003402a83bd0f8620e40c283c90ea2019c02b803f06061e7202bc001003a019c192805680ab000400e8067064a015402bc0ef07e5015600084210742073c010819f001a007403383030f3a1dc41f94021803a0b2400082b104fe0cbc0c2806707420084582803f16362c7c0f083bd145a1f0c3df82ed05f6201c3eb8b1315f22c8c31682311ec900fe1d081cf05d60bfc180929b001a0e441f8402187420a94a3285a4803b000419781850742073c07c80e7085200340cf8a2d076628c2000c3a1039e014402b803f1f1a5194001816b00022a6c52183b705e610a40c2832f00422c6c186859b0b3e007419c400180a2073c7c6800302d647640c28051039e3e34001816b074201540cf800d0c7e0cbc02a83a1039e067c0288f8d000605ac27c83d5014a029c02881cf1f1a000c0b584f9074201540cf83d50a3a13fc02b859f0b3602fc03880750a9e044c1c5839d22c201841e18831106a20e442a87d70a7e1f0c04280b901d6050c088810f086a16b409a80010bb6197442785f30c3245c2030c051039e3e34001816b0842181202ac051039e3e34001816b0742015ca32803f017e0cbc74984df0b32164c58f805516360ba40ed816915d101560e782991576071c0598ae927c20764568400d80aa00340284055864a019c18e805500c201d427c83f10a3a01b41ea80fb000501861f9806680ab0ac413f83a101f210a41978055052a29941d98a6680ab0c9431f93c5028a000a006cf8d0006015419783a100ae157419e80bf00e2164c7498061001901c61d083e504f203aa006c0570b263a4c2cf803f015629941338173024a0034038406180ae167c2c983390152058c9548257001e0182036c5930a3a0ce402ac3f30071001609c8055000a2df48ce87bf00021f5c08a400582720cbc0a182d7250601d43d882f90faa200428592e901d60014127811680ab126408481428067000c0288067027201b40278183010a1f0c3dd87bf100e3c343eb803300ee01ec13f832f025e01548c3407798f60122036c06d030a05dc03d8feb023101b60288067027201b40c985931fd601ec1ab8149065e505c0a78385070e2c6c214802f1d26040c366912f0af223c2036c05100ce046491587ed0fae3ff403d819d038a0694512805128b20392019c11901da096a001c21b179a05840018243017e087c03d80330a9e081403680f704fe111a036c16100da000e03d8279040a10a4019854f040251ec0b08185065e000c10f803f016a04d409d80f701121f0c3df880710721f5c1e1838f00b6043c1c5824503ca03a4264807900ee003c2c985550aba05cc051842a827705842a7800320f2087a05ac07b0006087c197818502221f6c3ec87d7103a1f043fc816104f210a404481e301ee068405a8aef052e41248ec83ae80070cbc0c28279049e04e40cd8111044a1f6400187b500b100ce1028057043e04e4019807b0276090c0c6824f065e066c1128003000a016481a92e88337) (ReplayFast.packedGroup 6 0x1c00e86690046005c252860d004e003413b80f30ad600641648ce309e6156c918901f001e173c3b185a109ce4852013c1a5119a0042011c007002e00740088005004607240bc9081004e1eec3198f0d02ba0ab4861838b04e20c0c17f82fb09623fe2011c007003a19a400c81ab002f001c00e86690022008c00b817921021eec78694b102b9009e0bc806c80230044367800700d6004200ec007018e1464a1f84db000e031c28c8005055a3c840588015008e4e2c13a401180220072011c007000a011200fc4f30ab64cbc23a85e50bda002c007907b015e44dc7c985a109c2382200ecf6d05ad006e3c487450491006600c8006801b001c03d8277216209fc16b4005800e00448bc8593001a001400180070ab60b2467180bf06ce1b3425e801b0af61614093814f069e0d34225825d29921e6c97c851f028d0016188800d049a007c00380bf00860c440068461000a1dd403d876d0ec20b246718187010a1eec42a86cd0036009c00b8023003a34bc24a856304aa142495c4027800e165485e8d00803b001c3b683110592338c28f82b7003a009c3048f4d05561e6a013c2b52335008e00386fb0c82180485440058d9a00341648ce300360014003851d1a0249c4305804d08264e0a002c00d0b2600840018311000a0932010c55b09e61682002c00d003e001c05f8043030600140ac401f8622003416b401d800e0d441ae81bf2419006e003801d0a1611641464019803a142c146401787ea001a008cec9000d00363678007018e430c00380c70a320064006801106da001c0639145002e14641ca84c329920d4c36f86eb0be22d1200cc007008e06fc0564011800e031c28c82b3038202c2006d413000f006400680070ab64ee401e4007803600640068007002e156c25b803515ea17b42f2907b0ab6001c27693b9096e434400880430272007c0838206803f001c7c9855b09da16841ec83ed0ab6001c25b9067001e434400f92210799007e00384b70ab6419c00786cf244240aa00dcf8d00190066003800d0ab600ea006c019000e0034364801f003600b401084991612010a010c02701fe004200dc061000d003600f801900360034008909b0079003601780070042022c5988ca10019008607f8495200a001a00fc0190036017400340198036001c00f80d9012e008400881710046130c00c809f04fa022400383f90d6a010c36087bf1f361eec42a80070122130c0188509012e093c0918058804705540c48c7b013d00860208006803f006c00f8023004200f400384ed0066021c3df884d1ef200ec28a854f221605ea019c079000d008e00d801f000e016c0084021800e09dc0108011277600f2010c27b02d9007e0138011000e1b040118a688037008400f80070036145c35e83e91fce034c008401b8042006c003402f8ed2001a010c02f000e007c27680212292001c0868043000e073c0278c73000e05ec018849920be1ec43d784c30fd6212c42a922b26ba03342f9912f0a9e11942ed86cb0c4d00860178033000e1314010808080670434003402f803e00bc0038033098a009c03280108067009c00381cf00ad00be0138011000e1b24a198b09005a52a4021401f800e04340038171039e007c36084c30036018a00fc171000e13141c0809b0d8a007a003c069014200dc0088049000e01cc0be855b0aaa15740b091b90289001e0038f6d0091001e02484f90066019c03480a1006e0044028802f01c201c4511927b000e01ec08c88cd01da02242c681a10f861eec3df881d100e3c343eb90f30716093c197811520660d7a038c02f006601a40508037002209f45a5807a80db485c8a14033809213e49e2803280d301d4024406589da1b140118534805b038c01640618d9250ca02ec68301b1016e096803c809f013c00880270101013e02780430192028402d809b19421da409f405b8192028427584b70d0602f409c8faf020e1eec0988f0d245604a4090404f809e028404182c918e5013e05082c90102013c082809a809f020402186b5027e1b1424c80608087013c0218194809f42ac021826080270d3c1c1850e801b013c033800d092a12e4009404f80ce162c00d4043809e0c74000832509f2017402181d50bc60aa2021c04f064a0c7436c804f00f600341588065008609ec000805d064a0c740ba818f0112065c3df832f0fae09b402d4065809e000402e808f00cd013e7b6804e80c313bc3b881f4809f1b04261928b0a32018c030806900460192021c0f900da0592006c00d00e2024c05d8519011a362c02783a10c7e0f74021859700fd024e5478260811b3b24038400d80e2023405d80b700190236038808d151e0b24049806527ea00e2049c4fb19ea01749698000811b02342618066811b02340328cf509720036006805c811b2a3c16488d7007101fe02783a107ba0a2ca5d82fc80cf014403340799f9a065203bc12b02de11548b14071804e0652034c069020901b6277944c80d714640638fe680cb087c276944d0131018e27790cb0a7a009c06e4061804e035202ec05d0216037c28c928b1afd0176261810a802f005c54d8517113d005e00b8cd50a72290ca278150802f2a6c8a5805d05920d54379878915360d2c00b813302022aaa02ec3550de61e2454d86f906b20504a198af301fa07342b8807f02fe0c6c9b1801680af))) (q (q (ReplayFast.packedGroup 5 0x7c0158088803f001407b8465049e0b0200cc7710f2649d42098a8f00ea13e4099801b0de6164401180190b4e094c00f819e804f009c018805c806f014c02d403380a600ca01ac4c9008500c62638042805f0c1c0214027805e010a00fc6e901b500466838004801300fca46400180020932002c00500a60004004400580a200e4547801f0086009c008806d006a00c49228045006e01bc13b80051092442c2a78a2300e50016020858d006a03b40288039151e007c0aa807d1e1a0b7c002815f0c663fea01bc0270082010c0288039151e007c008806d006a163401880ed02aa01f403a804f0092012c22987bb0f7e3c3442a82df04220014426815b26ba18d48858469035a06c42fb82db0bb607543d0807b042e04f402f4011804e0104076805100722a3c00f8155002201840d0822901090046013805100722a3c00f8155010a014401c8a8f003e009c02080570b1a004400e80ed02aa13e403a804f008e114c67187bb1e1a047c0ad86330342046c2c8858f006e00fc038804d00c6086430185ad090d015e2c6805100722a3c00f87ef0089009e02880390b26009c00e8338804f010c0288039151e007c03a806d006a4914022802700ce01940c79161075231ec199823680a3014400693c500ad005e00b8a6880a3014403cc4ed00ef005c7bc40558072086a003c055000d00160028076801300140044025800a0092039c00507c901c60f7800680db00140ee406b800a0a62034c0050809019e21280068073001c002803880cb50c400340639a02001a030d093000d0176969800680b7001407340598156001a02bc005048d01460028242809f001411a404b800a08ba024c0050445011e0028220808b00140f34041800a05ba01fc2b9000d00f600284508077001414a4037857a001a01ac005025500ce0028262805f0304003402d815a001a013c1b9000d008e0528006803f0014075401d8a3a001a00cc0a7000d005e28c80068023012c003400fa0ae001a006cc03000d001601f8007001a4d44003800d218a003c7b6830f000e0ab425e800d01860b246718005003d003e003800d001e023c18f400f800e0034002800f011e0722007c00700223ffc0078455017e010c2c6801700f609fc0c0807d1eda0afc190821b05a63e141568b6d23761eec38685dd10aa0b7c108820d18824ae433d856510fa22ec366872b1751005e003800d011e001c006844301860b24671830f0615003e003800d011e0952006c007001a007413582c919c6093403a826907dd0036003801d001e001400681a9071a0722007d21b0021003600e8005002e008c007800d0391003e2f5901e801b) (ReplayFast.packedGroup 3 0x448401b400f801201440e7800f288e000c00984bd0ab600040e780050af64a7c2c281270a92331c01083850eea01ec008803b0e35004e002866c801f073ca2380288013001403c8038800300bc00084ed004d000600080058d7e462c00b800509f201d43b8800f082649d43c98133089a458400d863d003a002401780330a1d003e00c877100ea001427c863f0cba2cec2f191b50006004c03482f3001e007419f401380f60f3c3ca400f802601a403582f3001e00f4206841104ea005402c40058ee2005c03d807509f2104c3c9801b0ee22a3c002849509f2137c2708be90ac2169c2d08b3b04ee176c0ba854f006a)) (q (ReplayFast.packedGroup 1 0x2c00685850c6e4cbc2f28005004a2a6c1d381f703d607e4016800700b1000e00484ed0005002603b8003800a0152000c079001e000400481cf0006) (ReplayFast.packedGroup 0 0x3001a0004002824d0006156c27984bd08ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42222 : (runProg 6 (evenMask 217) (s42222,get4 s42222 0) p42222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h54 h74 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42222 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z826 u112 112),(R Z4672 u112 112),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1559 27),Z5993,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2621 116),(R Z7013 u54 54),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3724,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1123 85),(R Z4826 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1787,Z6249,Z1787,Z1787⟩,⟨Z2827,Z7423,Z2827,Z2827⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4040 u8 8) u124 124),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1242,(R Z5081 u112 112),Z1242,Z1242⟩,⟨(R u37 Z1959 37),(R Z6524 u54 54),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z679,Z4364,Z679,Z679⟩,⟨(R u91 Z1423 91),(R Z5415 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6791,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z898 18),(R Z4736 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R u116 Z2686 116),Z7080,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z331,Z3824,Z331,Z331⟩,⟨Z1167,(R (R Z4852 u8 8) u112 112),Z1167,Z1167⟩,⟨(R (R Z1843 u44 44) u52 52),Z6302,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2859,(R Z7458 u54 54),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z541 91),Z4148,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5123,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2009 u111 111),Z6572,(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨Z1500,Z5511,Z1500,Z1500⟩,⟨(R (R u110 Z2376 110) u112 112),Z6848,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),(R Z4771 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1645 128),(R Z6090 u54 54),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u101 Z2738 101),Z7137,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z386,Z3862,Z386,Z386⟩,⟨(R u85 Z1190 85),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u116 Z1860 116),Z6343,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2897 116),(R Z7664 u54 54),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z596,Z4220,Z596,Z596⟩,⟨(R u27 Z1363 27),Z5171,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2064,Z6713,Z2064,Z2064⟩,(R u121 Z3136 121)⟩,⟨⟨Z764,Z4508,Z764,Z764⟩,⟨Z1519,(R Z5689 u112 112),Z1519,Z1519⟩,⟨(R u47 Z2406 47),Z6920,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3658,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u116 Z1035 116),(R (R Z4796 u8 8) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨Z2802,Z7335,Z2802,Z2802⟩⟩,⟨⟨Z402,(R Z3984 u8 8),Z402,Z402⟩,⟨(R Z1224 u8 8),(R Z5054 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1896 101),(R Z6481 u54 54),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2931 121),Z7746,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z644,Z4296,Z644,Z644⟩,⟨(R u91 Z1390 91),Z5245,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2160 110),(R Z6745 u54 54),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨Z796,Z4584,Z796,Z796⟩,⟨Z1540,Z5960,Z1540,Z1540⟩,⟨(R (R Z2562 u52 52) u54 54),Z6973,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3508,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z830,Z4688,Z830,Z830⟩,⟨(R u27 Z1570 27),Z5997,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2627 116),Z7056,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3757,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1130 85),(R Z4832 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1809,Z6256,Z1809,Z1809⟩,⟨Z2832,(R Z7431 u54 54),Z2832,Z2832⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4064,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1247,Z5092,Z1247,Z1247⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6536,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z688 10),Z4384,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1446 u124 124),Z5433,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6821,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u18 (R Z907 u2 2) 18),(R Z4753 u8 8),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨Z1620,Z6054,Z1620,Z1620⟩,⟨(R (R u116 Z2695 116) u124 124),Z7110,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,⟨(R u85 Z1175 85),(R (R Z4856 u8 8) u124 124),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1848,Z6311,Z1848,Z1848⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z7486 u54 54),(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4164 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,(R Z5131 u112 112),Z1307,Z1307⟩,⟨(R (R Z2033 u8 8) u38 38),Z6594,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u47 Z731 47),Z4456,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1504,(R Z5581 u124 124),Z1504,Z1504⟩,⟨(R u110 Z2380 110),Z6861,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z992 18),(R Z4780 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1649,Z6096,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7150,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨Z1201,(R Z4893 u8 8),Z1201,Z1201⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6451,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2901,Z7689,Z2901,Z2901⟩⟩,⟨⟨(R u108 Z609 108),Z4240,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1377 27),(R Z5187 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2102 121),Z6720,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z774 u111 111),Z4532,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1526,Z5767,Z1526,Z1526⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6924,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨Z177,Z3668,Z177,Z177⟩,⟨(R u85 Z1073 85),(R Z4803 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z6157 u54 54),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2806,Z7345,Z2806,Z2806⟩⟩,⟨⟨Z406,(R Z3992 u8 8),Z406,Z406⟩,⟨Z1228,Z5060,Z1228,Z1228⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6485,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2935 121),(R Z7794 u54 54),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z660,Z4312,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5316,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6768,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u110 Z3194 110)⟩,⟨⟨(R Z803 u8 8),(R Z4612 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,Z5969,Z1544,Z1544⟩,⟨(R u116 Z2578 116),Z6982,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z872 65),Z4704,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),(R Z6018 u54 54),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,Z7060,Z2646,Z2646⟩⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1137,(R Z4837 u8 8),Z1137,Z1137⟩,⟨Z1815,Z6261,Z1815,Z1815⟩,⟨Z2849,Z7436,Z2849,Z2849⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z4096 u112 112),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1251,(R Z5099 u124 124),Z1251,Z1251⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6558 u54 54),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2978 121)⟩,⟨⟨Z705,Z4404,Z705,Z705⟩,⟨(R Z1472 u21 21),Z5442,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6830,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R Z4757 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1630 u64 64),Z6062,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7119,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R Z350 u69 69),Z3835,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1180,(R Z4862 u8 8),Z1180,Z1180⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6317,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2889,(R Z7640 u54 54),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z558 91),(R Z4180 u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u18 (R u10 Z1327 10) 18),Z5138,(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨Z2047,(R Z6619 u54 54),Z2047,Z2047⟩,Z3105⟩,⟨⟨(R u47 Z740 47),Z4472,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨Z1509,(R Z5610 u112 112),Z1509,Z1509⟩,⟨(R u47 Z2388 47),Z6889,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨(R u18 Z1003 18),(R Z4786 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1653,Z6121,Z1653,Z1653⟩,⟨Z2790,Z7297,Z2790,Z2790⟩⟩,⟨⟨Z394,Z3876,Z394,Z394⟩,⟨Z1208,Z4908,Z1208,Z1208⟩,⟨(R u37 Z1885 37),Z6455,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u128 Z2905 128),(R Z7702 u54 54),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z618,Z4256,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5208,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u10 Z2126 10),(R Z6728 u54 54),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3158⟩,⟨⟨Z778,Z4548,Z778,Z778⟩,⟨Z1531,Z5910,Z1531,Z1531⟩,⟨(R u121 Z2519 121),Z6935,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3390⟩⟩,⟨⟨⟨Z188,Z3691,Z188,Z188⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4809 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1758,Z6164,Z1758,Z1758⟩,⟨Z2811,(R Z7359 u54 54),Z2811,Z2811⟩⟩,⟨⟨(R u1 Z417 1),(R Z4005 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1233,(R Z5066 u112 112),Z1233,Z1233⟩,⟨(R u101 Z1935 101),Z6496,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4332,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),Z5342,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2222 u111 111),(R Z6776 u54 54),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z808,Z4632,Z808,Z808⟩,⟨Z1548,Z5982,Z1548,Z1548⟩,⟨(R Z2592 u82 82),Z6990,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z890 18),Z4720,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u91 Z1592 91),Z6022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2679 116),Z7072,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3789,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1154,(R Z4845 u8 8),Z1154,Z1154⟩,⟨Z1822,(R Z6284 u54 54),Z1822,Z1822⟩,⟨Z2855,Z7445,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z520 27),Z4128,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5115,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1988 101),Z6562,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u110 Z712 110),Z4420,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u85 Z1482 85),Z5454,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u110 Z2361 110),Z6839,(R u110 Z2361 110),(R u110 Z2361 110)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3603,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z967 91),(R Z4766 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z6067,Z1640,Z1640⟩,⟨(R u101 Z2729 101),Z7128,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨(R u85 Z1186 85),(R Z4867 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u116 Z1856 116),(R Z6338 u54 54),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u128 Z2893 128),(R Z7649 u54 54),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u10 Z576 10),Z4204,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1356 u74 74),Z5146,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2060,Z6624,Z2060,Z2060⟩,(R u57 Z3117 57)⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨Z1513,(R Z5644 u124 124),Z1513,Z1513⟩,⟨(R u47 Z2398 47),Z6893,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3645,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u116 Z1025 116),(R (R Z4792 u8 8) u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6126,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2798,Z7305,Z2798,Z2798⟩⟩,⟨⟨Z398,Z3883,Z398,Z398⟩,⟨Z1216,Z4973,Z1216,Z1216⟩,⟨(R u101 Z1891 101),Z6461,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2925 57),Z7733,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z639,Z4276,Z639,Z639⟩,⟨(R u91 Z1385 91),Z5235,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2148 110),Z6737,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R (R (R Z3182 u46 46) u54 54) u64 64)⟩,⟨⟨Z784,Z4568,Z784,Z784⟩,⟨Z1536,Z5954,Z1536,Z1536⟩,⟨Z2537,(R Z6943 u54 54),Z2537,Z2537⟩,Z3417⟩⟩,⟨⟨⟨Z192,Z3697,Z192,Z192⟩,⟨(R u18 Z1106 18),(R Z4814 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1763,Z6236,Z1763,Z1763⟩,⟨Z2817,Z7368,Z2817,Z2817⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4024 u8 8) u112 112),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1238,Z5075,Z1238,Z1238⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6502,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2944 121)⟩,⟨⟨Z673,Z4348,Z673,Z673⟩,⟨(R u27 Z1403 27),Z5352,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z6783,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3202⟩,⟨⟨Z815,(R Z4656 u112 112),Z815,Z815⟩,⟨Z1552,Z5986,Z1552,Z1552⟩,⟨(R Z2615 u52 52),Z6999,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z827 u112 112),Z4676,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u27 Z1560 27),Z5994,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2623 116),Z7014,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z247,Z3750,Z247,Z247⟩,⟨(R u85 Z1124 85),(R Z4827 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1788,Z6250,Z1788,Z1788⟩,⟨Z2829,Z7424,Z2829,Z2829⟩⟩,⟨⟨(R u10 Z472 10),(R Z4044 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1243,Z5084,Z1243,Z1243⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6525,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z682 10),Z4368,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1425 91),Z5420,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6818,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z901 18),(R Z4741 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1609,Z6038,Z1609,Z1609⟩,⟨(R u116 Z2689 116),Z7107,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,⟨Z1168,(R Z4853 u8 8),Z1168,Z1168⟩,⟨Z1845,Z6304,Z1845,Z1845⟩,⟨Z2869,Z7459,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5124 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2011,(R Z6590 u54 54),Z2011,Z2011⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z726,(R Z4444 u112 112),Z726,Z726⟩,⟨Z1501,Z5513,Z1501,Z1501⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6853 u54 54),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R Z4774 u8 8),Z985,Z985⟩,⟨Z1646,(R Z6092 u54 54),Z1646,Z1646⟩,⟨(R u101 Z2740 101),(R Z7142 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z387,Z3863,Z387,Z387⟩,⟨Z1193,(R (R Z4887 u8 8) u112 112),Z1193,Z1193⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6344,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2898 116),Z7665,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u108 Z598 108),Z4224,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1368 27),(R Z5174 u112 112),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u57 Z2076 57),Z6715,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3138 121)⟩,⟨⟨Z771,Z4516,Z771,Z771⟩,⟨Z1521,(R Z5691 u112 112),Z1521,Z1521⟩,⟨(R u47 Z2407 47),Z6921,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3378⟩⟩,⟨⟨⟨Z172,Z3661,Z172,Z172⟩,⟨(R Z1036 u82 82),(R Z4799 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1726,Z6137,Z1726,Z1726⟩,⟨Z2803,(R Z7340 u54 54),Z2803,Z2803⟩⟩,⟨⟨Z403,(R Z3985 u8 8),Z403,Z403⟩,⟨(R Z1225 u8 8),Z5057,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1898 101),(R Z6482 u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),(R Z7766 u54 54),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z4300,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5273,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z798 u8 8),Z4588,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,Z5965,Z1541,Z1541⟩,⟨(R u116 Z2568 116),Z6974,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4692,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u27 Z1571 27),Z5998,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2630 116),Z7057,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R u85 Z1131 85),(R Z4833 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1812,Z6257,Z1812,Z1812⟩,⟨Z2839,Z7432,Z2839,Z2839⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4072,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1248,Z5094,Z1248,Z1248⟩,⟨(R u37 Z1970 37),Z6538,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z699,Z4388,Z699,Z699⟩,⟨Z1447,(R Z5436 u112 112),Z1447,Z1447⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z6826 u54 54),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 (R Z908 u2 2) 18),(R Z4754 u8 8),(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1623,Z6056,Z1623,Z1623⟩,⟨(R u116 Z2696 116),(R Z7115 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3831,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1176 85),(R Z4857 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z1849 108),Z6312,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2886 116),Z7633,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z554 91),Z4168,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u18 Z1318 18),Z5134,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6596,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u47 Z733 47),(R Z4460 u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1505,(R Z5591 u112 112),Z1505,Z1505⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6881 u54 54),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R Z4783 u8 8),Z995,Z995⟩,⟨(R u128 Z1650 128),Z6106,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2780,(R Z7170 u54 54),Z2780,Z2780⟩⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,⟨Z1202,(R (R Z4898 u8 8) u124 124),Z1202,Z1202⟩,⟨(R u37 Z1878 37),Z6452,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R Z7694 u54 54),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4244 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1378 91),(R Z5190 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2106 121),Z6721,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z775 u111 111),Z4536,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1527,(R Z5869 u124 124),Z1527,Z1527⟩,⟨(R u57 Z2490 57),(R Z6929 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3385⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,⟨(R u85 Z1077 85),(R Z4804 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6158 u54 54),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2807,(R Z7350 u54 54),Z2807,Z2807⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3996 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1229,Z5062,Z1229,Z1229⟩,⟨(R u101 Z1932 101),Z6486,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2936 121),(R Z7815 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4320,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z5317,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2198 108),Z6769,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z804,Z4616,Z804,Z804⟩,⟨Z1545,Z5970,Z1545,Z1545⟩,⟨(R u116 Z2579 116),Z6983,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4708,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R Z6019 u54 54),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),(R Z7065 u54 54),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3780,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1141,(R Z4838 u8 8),Z1141,Z1141⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨Z2850,(R Z7441 u54 54),Z2850,Z2850⟩⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,⟨Z1252,Z5102,Z1252,Z1252⟩,⟨(R u37 Z1974 37),(R Z6559 u54 54),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u110 Z706 110),Z4408,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1473 u21 21),Z5443,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6831,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3599,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),(R Z4758 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1631 u64 64),Z6064,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2700,Z7120,Z2700,Z2700⟩⟩,⟨⟨(R Z352 u69 69),Z3837,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1182,(R Z4863 u8 8),Z1182,Z1182⟩,⟨(R u108 Z1853 108),Z6318,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7641,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z560,Z4184,Z560,Z560⟩,⟨Z1346,Z5139,Z1346,Z1346⟩,⟨Z2056,(R Z6620 u54 54),Z2056,Z2056⟩,(R u57 Z3106 57)⟩,⟨⟨(R u47 Z742 47),Z4476,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1510,Z5613,Z1510,Z1510⟩,⟨(R u47 Z2389 47),Z6890,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨(R Z1014 u52 52),(R Z4787 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6122,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2792,Z7298,Z2792,Z2792⟩⟩,⟨⟨Z395,Z3879,Z395,Z395⟩,⟨Z1210,Z4917,Z1210,Z1210⟩,⟨(R (R u37 Z1888 37) u38 38),Z6456,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2915 57),(R Z7709 u54 54),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z619,Z4264,Z619,Z619⟩,⟨(R u91 Z1382 91),Z5209,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u10 Z2137 10),Z6729,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R (R Z3179 u46 46) u54 54) u64 64)⟩,⟨⟨Z780,Z4556,Z780,Z780⟩,⟨Z1532,Z5922,Z1532,Z1532⟩,⟨(R u121 Z2523 121),Z6936,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3412⟩⟩,⟨⟨⟨Z189,Z3692,Z189,Z189⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4810 u8 8) u124 124),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1759,Z6233,Z1759,Z1759⟩,⟨Z2813,Z7360,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z424 1),(R Z4008 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1234,Z5069,Z1234,Z1234⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6497,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z670 u69 69),Z4336,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z5348,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2251 108),Z6777,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z809,Z4644,Z809,Z809⟩,⟨Z1549,Z5983,Z1549,Z1549⟩,⟨Z2594,Z6992,Z2594,Z2594⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z892 18),(R Z4724 u124 124),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u91 Z1596 91),Z6023,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2680 116),Z7073,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3792,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1156,(R Z4847 u8 8),Z1156,Z1156⟩,⟨Z1825,Z6285,Z1825,Z1825⟩,⟨Z2856,(R Z7450 u54 54),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z524 27),Z4136,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1996 101),Z6564,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2999⟩,⟨⟨(R u110 Z713 110),Z4424,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u85 Z1487 85),(R Z5457 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u110 Z2362 110),Z6840,(R u110 Z2362 110),(R u110 Z2362 110)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z970 91),(R Z4767 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1641 128),Z6068,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u101 Z2732 101),Z7129,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨(R u85 Z1187 85),(R (R Z4876 u8 8) u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1857,(R Z6339 u54 54),Z1857,Z1857⟩,⟨(R u128 Z2894 128),Z7650,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u10 Z577 10),Z4208,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5153,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2061 u112 112),(R Z6701 u54 54),(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u57 Z3118 57)⟩,⟨⟨Z755,Z4496,Z755,Z755⟩,⟨Z1515,(R Z5647 u124 124),Z1515,Z1515⟩,⟨(R u47 Z2401 47),(R Z6898 u54 54),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3651,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1032,(R Z4793 u8 8),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6130,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2799,Z7332,Z2799,Z2799⟩⟩,⟨⟨Z399,Z3886,Z399,Z399⟩,⟨Z1219,Z4987,Z1219,Z1219⟩,⟨(R u101 Z1892 101),Z6462,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2927 57),(R Z7738 u54 54),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z640,Z4280,Z640,Z640⟩,⟨(R u91 Z1387 91),Z5236,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6738,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R (R Z3183 u46 46) u54 54)⟩,⟨⟨Z787,Z4572,Z787,Z787⟩,⟨Z1537,Z5956,Z1537,Z1537⟩,⟨Z2541,Z6944,Z2541,Z2541⟩,Z3418⟩⟩,⟨⟨⟨Z193,Z3701,Z193,Z193⟩,⟨(R u18 Z1107 18),(R Z4815 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1765,Z6245,Z1765,Z1765⟩,⟨Z2819,(R Z7374 u54 54),Z2819,Z2819⟩⟩,⟨⟨(R u10 Z460 10),(R Z4028 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1239,Z5076,Z1239,Z1239⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6503,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z2945 121)⟩,⟨⟨Z674,Z4352,Z674,Z674⟩,⟨(R u27 Z1404 27),Z5359,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6784,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,(R u110 Z3203 110)⟩,⟨⟨Z817,(R Z4660 u112 112),Z817,Z817⟩,⟨Z1553,Z5987,Z1553,Z1553⟩,⟨(R Z2616 u52 52),Z7001,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z828 u112 112),Z4680,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u27 Z1565 27),Z5995,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2624 116),(R Z7034 u54 54),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3752,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1125 85),(R Z4828 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨Z2830,Z7425,Z2830,Z2830⟩⟩,⟨⟨(R u10 Z475 10),(R Z4048 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1244,Z5089,Z1244,Z1244⟩,⟨(R u37 Z1961 37),Z6526,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z683 10),Z4372,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1426 91),Z5431,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6819,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 (R Z904 u2 2) 18),(R Z4751 u8 8),(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1614,Z6042,Z1614,Z1614⟩,⟨(R u116 Z2692 116),Z7108,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z335,Z3828,Z335,Z335⟩,⟨(R Z1169 u21 21),(R Z4854 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z1846 108),Z6305,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),(R Z7465 u54 54),(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),Z4156,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5125,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2017,(R Z6592 u54 54),Z2017,Z2017⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u47 Z728 47),Z4448,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1502,(R Z5514 u112 112),Z1502,Z1502⟩,⟨(R (R u110 Z2378 110) u112 112),Z6854,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R Z4776 u8 8),Z989,Z989⟩,⟨(R u128 Z1647 128),Z6093,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7143,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z388,Z3864,Z388,Z388⟩,⟨Z1194,(R (R Z4888 u8 8) u112 112),Z1194,Z1194⟩,⟨(R u108 Z1862 108),Z6449,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 Z2899 128),(R Z7685 u54 54),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4228 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1369 27),(R Z5177 u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2086,Z6716,Z2086,Z2086⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z772 u111 111),Z4520,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1522,(R Z5702 u124 124),Z1522,Z1522⟩,⟨(R u47 Z2408 47),Z6922,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3380⟩⟩,⟨⟨⟨Z173,Z3663,Z173,Z173⟩,⟨(R u85 Z1069 85),(R Z4800 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1733 u38 38),Z6138,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2804,Z7343,Z2804,Z2804⟩⟩,⟨⟨Z404,(R Z3987 u8 8),Z404,Z404⟩,⟨(R Z1226 u8 8),Z5058,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1899 101),(R Z6483 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2933 121),(R Z7773 u54 54),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z650,(R Z4304 u124 124),Z650,Z650⟩,⟨(R u91 Z1392 91),(R Z5294 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2181 47),Z6764,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u110 Z3192 110)⟩,⟨⟨(R Z799 u8 8),(R Z4596 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1542,Z5966,Z1542,Z1542⟩,⟨(R u116 Z2570 116),(R Z6979 u54 54),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4696,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u91 Z1580 91),Z6000,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z7058,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨Z1135,(R Z4834 u8 8),Z1135,Z1135⟩,⟨Z1813,Z6258,Z1813,Z1813⟩,⟨Z2841,Z7434,Z2841,Z2841⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4080,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1249,(R Z5095 u112 112),Z1249,Z1249⟩,⟨(R u37 Z1971 37),Z6540,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z700,Z4392,Z700,Z700⟩,⟨(R Z1469 u21 21),(R Z5440 u124 124),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6827,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z4755 u8 8),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R Z1628 u64 64),Z6058,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7116,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R Z348 u69 69),Z3832,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1177 85),(R Z4858 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 Z1850 116),Z6313,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u128 Z2887 128),Z7634,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4172,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u18 (R u10 Z1321 10) 18),(R Z5135 u124 124),(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6617 u54 54),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u47 Z737 47),Z4464,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1506,(R Z5595 u124 124),Z1506,Z1506⟩,⟨(R u47 Z2383 47),Z6885,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3347⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1000 18),(R Z4784 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u128 Z1651 128),Z6110,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2781,Z7295,Z2781,Z2781⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1205,(R Z4899 u8 8),Z1205,Z1205⟩,⟨(R u37 Z1879 37),Z6453,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7695,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4248,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1379 91),(R Z5201 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z776 u111 111),Z4540,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1528,Z5890,Z1528,Z1528⟩,⟨(R u57 Z2499 57),Z6930,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3386⟩⟩,⟨⟨⟨Z184,Z3689,Z184,Z184⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4806 u8 8) u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1752,(R Z6159 u54 54),Z1752,Z1752⟩,⟨Z2808,Z7353,Z2808,Z2808⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4000 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1230,Z5063,Z1230,Z1230⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6488,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4324,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),Z5340,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2200 108),Z6770,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z805,(R Z4624 u112 112),Z805,Z805⟩,⟨Z1546,Z5972,Z1546,Z1546⟩,⟨(R u116 Z2581 116),Z6984,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z884 18),(R Z4712 u124 124),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u91 Z1590 91),(R Z6020 u54 54),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2676 116),Z7066,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3784,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1147 u82 82),(R (R Z4842 u8 8) u112 112),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1818,Z6264,Z1818,Z1818⟩,⟨Z2853,Z7442,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z515 27),(R Z4112 u124 124),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1253,Z5104,Z1253,Z1253⟩,⟨(R u101 Z1985 101),(R Z6560 u54 54),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u110 Z707 110),(R Z4412 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u85 Z1475 85),(R Z5447 u112 112),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2320 101),(R Z6836 u54 54),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),(R (R Z4761 u8 8) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1632 u64 64),Z6065,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u37 Z2712 37),(R Z7125 u54 54),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z380,Z3841,Z380,Z380⟩,⟨Z1183,(R Z4864 u8 8),Z1183,Z1183⟩,⟨(R u116 Z1854 116),Z6320,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2891 116),Z7643,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5141 u112 112),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R Z2058 u112 112),Z6621,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u47 Z744 47),Z4480,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1511,(R Z5634 u112 112),Z1511,Z1511⟩,⟨(R u47 Z2392 47),Z6891,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3355⟩⟩,⟨⟨⟨Z149,Z3642,Z149,Z149⟩,⟨Z1021,(R Z4788 u8 8),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6124,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2794,Z7299,Z2794,Z2794⟩⟩,⟨⟨Z396,Z3880,Z396,Z396⟩,⟨Z1212,(R Z4934 u124 124),Z1212,Z1212⟩,⟨(R u101 Z1889 101),Z6458,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2918 57),Z7710,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5212,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6733,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z781,Z4560,Z781,Z781⟩,⟨Z1534,(R Z5942 u54 54),Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z6937,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3413⟩⟩,⟨⟨⟨Z190,Z3694,Z190,Z190⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4812 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1760,Z6234,Z1760,Z1760⟩,⟨Z2815,Z7362,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z443 65),(R Z4012 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1235,(R Z5070 u124 124),Z1235,Z1235⟩,⟨(R u101 Z1937 101),Z6498,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4340,Z671,Z671⟩,⟨(R u27 Z1401 27),(R Z5349 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z6781,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1550,Z5984,Z1550,Z1550⟩,⟨Z2606,Z6993,Z2606,Z2606⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z894 18),(R Z4734 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1597 91),Z6024,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2683 116),Z7074,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3818,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1157,(R Z4849 u8 8),Z1157,Z1157⟩,⟨Z1831,Z6286,Z1831,Z1831⟩,⟨Z2857,Z7451,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z531 27),Z4140,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5117,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1997 101),Z6570,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u110 Z717 110),Z4428,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u85 Z1493 85),Z5462,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u110 Z2365 110),(R Z6845 u54 54),(R u110 Z2365 110),(R u110 Z2365 110)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨Z113,Z3614,Z113,Z113⟩,⟨(R u91 Z971 91),(R Z4769 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1642 128),Z6070,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u101 Z2734 101),(R Z7134 u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z384,Z3860,Z384,Z384⟩,⟨(R u85 Z1188 85),(R Z4882 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6340 u54 54),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2895,Z7652,Z2895,Z2895⟩⟩,⟨⟨(R u10 Z579 10),Z4212,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1358 u74 74) u82 82),Z5156,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R Z2062 u112 112),(R Z6702 u54 54),(R Z2062 u112 112),(R Z2062 u112 112)⟩,(R u57 Z3123 57)⟩,⟨⟨Z758,Z4500,Z758,Z758⟩,⟨Z1516,Z5648,Z1516,Z1516⟩,⟨(R u47 Z2403 47),Z6899,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3652,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1033 116),(R Z4794 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6132,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2800,Z7333,Z2800,Z2800⟩⟩,⟨⟨Z400,(R Z3976 u8 8),Z400,Z400⟩,⟨(R Z1222 u8 8),(R Z4988 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1894 101),Z6463,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2929 57),Z7739,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,(R Z4288 u112 112),Z642,Z642⟩,⟨(R u91 Z1388 91),Z5237,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6739,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R (R (R Z3184 u46 46) u54 54) u64 64)⟩,⟨⟨Z790,Z4576,Z790,Z790⟩,⟨Z1538,Z5957,Z1538,Z1538⟩,⟨(R u18 Z2551 18),Z6971,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3425⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3706,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,(R (R Z4819 u8 8) u112 112),Z1109,Z1109⟩,⟨Z1773,Z6246,Z1773,Z1773⟩,⟨Z2821,Z7375,Z2821,Z2821⟩⟩,⟨⟨(R u10 Z463 10),(R Z4032 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1240,Z5077,Z1240,Z1240⟩,⟨(R u101 Z1941 101),Z6504,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2946⟩,⟨⟨(R u10 Z676 10),Z4356,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1421 91),(R Z5360 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6785,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u110 Z3204 110)⟩,⟨⟨Z820,(R (R Z4664 u112 112) u124 124),Z820,Z820⟩,⟨(R u27 Z1554 27),Z5990,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2618 u52 52),(R Z7006 u54 54),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z829 u112 112),(R Z4684 u124 124),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u27 Z1566 27),Z5996,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2626 116),Z7053,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3756,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1129 85),(R (R Z4831 u8 8) u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1799,Z6254,Z1799,Z1799⟩,⟨Z2831,Z7426,Z2831,Z2831⟩⟩,⟨⟨(R u10 Z478 10),Z4056,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1246,Z5091,Z1246,Z1246⟩,⟨(R u37 Z1962 37),Z6534,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z685,Z4376,Z685,Z685⟩,⟨(R u91 Z1428 91),Z5432,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6820,Z2276,Z2276⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3578,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 (R Z906 u2 2) 18),(R Z4752 u8 8),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1617,Z6044,Z1617,Z1617⟩,⟨(R (R u116 Z2694 116) u124 124),Z7109,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z336,Z3829,Z336,Z336⟩,⟨(R Z1170 u21 21),(R Z4855 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 Z1847 116),Z6309,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),Z7466,(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4160,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2028,Z6593,Z2028,Z2028⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z729,Z4452,Z729,Z729⟩,⟨Z1503,Z5520,Z1503,Z1503⟩,⟨(R (R u110 Z2379 110) u112 112),(R Z6860 u54 54),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z990 18),(R (R Z4777 u8 8) u112 112),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u128 Z1648 128),Z6094,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7149 u54 54),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨Z1199,(R Z4890 u8 8),Z1199,Z1199⟩,⟨(R u116 Z1863 116),Z6450,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u128 Z2900 128),Z7688,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z608,Z4232,Z608,Z608⟩,⟨(R u27 Z1371 27),Z5183,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2093 121),Z6719,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z773 u111 111),(R Z4528 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1525,(R Z5736 u112 112),Z1525,Z1525⟩,⟨(R u47 Z2444 47),Z6923,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3666,Z175,Z175⟩,⟨(R u85 Z1070 85),(R Z4802 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6140,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2805,Z7344,Z2805,Z2805⟩⟩,⟨⟨Z405,(R Z3988 u8 8),Z405,Z405⟩,⟨(R Z1227 u8 8),Z5059,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1901 101),(R Z6484 u54 54),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),Z7774,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,Z4308,Z654,Z654⟩,⟨(R u91 Z1393 91),Z5314,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2188 47),Z6767,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3193⟩,⟨⟨(R Z801 u8 8),Z4608,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1543,Z5968,Z1543,Z1543⟩,⟨Z2573,Z6980,Z2573,Z2573⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4700 u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1584 91),(R Z6017 u54 54),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,Z7059,Z2639,Z2639⟩⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1136,(R Z4836 u8 8),Z1136,Z1136⟩,⟨Z1814,Z6260,Z1814,Z1814⟩,⟨Z2843,Z7435,Z2843,Z2843⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4084,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1250,Z5098,Z1250,Z1250⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z6557 u54 54),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u110 Z701 110),(R Z4396 u112 112),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1470,Z5441,Z1470,Z1470⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6829,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z4756 u8 8),Z936,Z936⟩,⟨(R Z1629 u64 64),Z6060,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7118,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R Z349 u69 69),Z3833,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1178 85),(R (R Z4861 u8 8) u112 112),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1851,Z6316,Z1851,Z1851⟩,⟨Z2888,Z7635,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z557 91),Z4176,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z5136,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6618 u54 54),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u47 Z739 47),Z4468,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1507,(R Z5601 u112 112),Z1507,Z1507⟩,⟨(R u47 Z2386 47),Z6886,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1001 18),(R Z4785 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u128 Z1652 128),Z6112,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2786,Z7296,Z2786,Z2786⟩⟩,⟨⟨Z393,Z3875,Z393,Z393⟩,⟨Z1206,Z4906,Z1206,Z1206⟩,⟨(R u37 Z1881 37),Z6454,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2904 116),Z7697,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4252,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1380 91),Z5204,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,Z6723,Z2117,Z2117⟩,Z3155⟩,⟨⟨Z777,(R Z4544 u124 124),Z777,Z777⟩,⟨Z1529,Z5906,Z1529,Z1529⟩,⟨(R u121 Z2516 121),Z6934,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩⟩,⟨⟨⟨Z186,Z3690,Z186,Z186⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4808 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1754,(R Z6160 u54 54),Z1754,Z1754⟩,⟨Z2810,Z7354,Z2810,Z2810⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4004 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1232,Z5065,Z1232,Z1232⟩,⟨(R u101 Z1934 101),Z6494,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),Z5341,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z6771,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z806,Z4628,Z806,Z806⟩,⟨Z1547,Z5981,Z1547,Z1547⟩,⟨Z2584,(R Z6989 u54 54),Z2584,Z2584⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z887 18),Z4716,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1591 91),Z6021,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2677 116),Z7070,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z300,Z3787,Z300,Z300⟩,⟨Z1148,(R Z4844 u8 8),Z1148,Z1148⟩,⟨Z1819,(R Z6282 u54 54),Z1819,Z1819⟩,⟨Z2854,Z7444,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z5105,Z1254,Z1254⟩,⟨(R u101 Z1987 101),Z6561,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z711,Z4416,Z711,Z711⟩,⟨(R u85 Z1481 85),Z5452,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2322 101),Z6837,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3602,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),(R Z4764 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1636 128),Z6066,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u37 Z2714 37),Z7126,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z381,Z3854,Z381,Z381⟩,⟨Z1184,(R (R Z4865 u8 8) u124 124),Z1184,Z1184⟩,⟨(R u108 Z1855 108),(R Z6337 u54 54),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2892 116),Z7644,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z566 10),Z4200,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1355 u82 82),Z5142,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2059 u112 112),Z6622,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u57 Z3116 57)⟩,⟨⟨Z751,(R Z4488 u112 112),Z751,Z751⟩,⟨Z1512,(R Z5636 u112 112),Z1512,Z1512⟩,⟨(R u47 Z2395 47),Z6892,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,⟨(R u116 Z1022 116),(R Z4789 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6125,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2797,(R Z7304 u54 54),Z2797,Z2797⟩⟩,⟨⟨Z397,Z3881,Z397,Z397⟩,⟨Z1214,Z4953,Z1214,Z1214⟩,⟨(R u101 Z1890 101),Z6460,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2923 57),(R Z7730 u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z634,Z4272,Z634,Z634⟩,⟨(R u91 Z1384 91),Z5218,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2145 108),Z6736,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z783,(R Z4564 u112 112),Z783,Z783⟩,⟨Z1535,Z5946,Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z6938,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3415⟩⟩,⟨⟨⟨Z191,Z3696,Z191,Z191⟩,⟨Z1095,(R Z4813 u8 8),Z1095,Z1095⟩,⟨Z1761,Z6235,Z1761,Z1761⟩,⟨Z2816,(R Z7367 u54 54),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z450 65),(R Z4020 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1237,Z5072,Z1237,Z1237⟩,⟨(R u101 Z1938 101),Z6501,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z672 10),(R Z4344 u112 112),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1402 27),Z5350,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2258 108),Z6782,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z814,(R Z4652 u112 112),Z814,Z814⟩,⟨Z1551,Z5985,Z1551,Z1551⟩,⟨Z2613,(R Z6998 u54 54),Z2613,Z2613⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z896 18),(R Z4735 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1598 91),Z6030,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2685 116),(R Z7079 u54 54),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z326,Z3823,Z326,Z326⟩,⟨Z1158,(R Z4851 u8 8),Z1158,Z1158⟩,⟨(R (R Z1842 u44 44) u52 52),Z6301,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2858,Z7453,Z2858,Z2858⟩⟩,⟨⟨Z534,Z4144,Z534,Z534⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5120 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2000 101),Z6571,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z718 u74 74),Z4432,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1496,Z5469,Z1496,Z1496⟩,⟨(R u110 Z2374 110),Z6846,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z973 91),(R Z4770 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z6072,Z1643,Z1643⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7135,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨(R u85 Z1189 85),(R (R Z4885 u8 8) u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z1859 108),Z6341,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R Z7657 u54 54),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4216,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1362 27),(R Z5165 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2063 u112 112),(R Z6704 u54 54),(R Z2063 u112 112),(R Z2063 u112 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,(R Z4504 u124 124),Z761,Z761⟩,⟨Z1518,(R Z5656 u112 112),Z1518,Z1518⟩,⟨(R u47 Z2404 47),Z6917,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3375⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3656,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u116 Z1034 116),(R Z4795 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6134,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2801,Z7334,Z2801,Z2801⟩⟩,⟨⟨Z401,(R Z3980 u8 8),Z401,Z401⟩,⟨Z1223,(R Z4999 u124 124),Z1223,Z1223⟩,⟨(R u101 Z1895 101),Z6464,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2930 121),(R Z7745 u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u91 Z1389 91),(R Z5244 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2157 108),Z6740,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z793,(R Z4580 u124 124),Z793,Z793⟩,⟨Z1539,Z5958,Z1539,Z1539⟩,⟨(R u18 Z2561 18),Z6972,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3432⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3719,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u18 Z1112 18),(R Z4822 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1786,Z6248,Z1786,Z1786⟩,⟨Z2824,(R Z7395 u54 54),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z466 10),(R Z4036 u8 8),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1241,Z5078,Z1241,Z1241⟩,⟨Z1958,(R Z6522 u54 54),Z1958,Z1958⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z677 10),(R Z4360 u124 124),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1422 91),Z5413,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R Z6790 u54 54),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R Z825 u112 112),(R Z4668 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u27 Z1558 27),Z5992,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2619 u52 52),Z7007,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42222 ok42222)
