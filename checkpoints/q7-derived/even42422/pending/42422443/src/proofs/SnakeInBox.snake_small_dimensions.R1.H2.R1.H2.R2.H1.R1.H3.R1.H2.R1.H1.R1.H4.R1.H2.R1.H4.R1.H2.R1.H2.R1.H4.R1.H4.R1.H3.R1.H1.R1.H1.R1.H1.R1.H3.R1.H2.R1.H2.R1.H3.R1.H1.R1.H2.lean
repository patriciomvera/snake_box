import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 6789194545579406164104) (lf 8855446057362144362542) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123709085573321) (lf 9445723832432693313544) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107209818288) (lf 8117504250012521594950) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1155211) (lf 864774700667502616) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 98415686041612) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861204) (lf 8707800028486463782924) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727329366109)) (node (node (lf 50031738724379) (lf 125354795368476) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150449853405299277976) (lf 806241101328810020) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 14898937870) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002305)) (node (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 6051162634893771505672) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057873125) (lf 8707755003485306273824) (lf 132507057873125) (lf 132507057873125)) (lf 3424553))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 1144037464077221984) (lf 3288702989) (lf 3288702989)) (node (lf 6241820755) (lf 9395355660) (lf 6241820755) (lf 6241820755)) (node (lf 2056371) (lf 130855172161606) (lf 2056371) (lf 2056371))) (node (node (lf 1216014783430770703) (lf 954849991749959710) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 434227) (lf 1153019920293822476) (lf 434227) (lf 434227)) (node (lf 1135030266232471708) (lf 9445795892225754628108) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980549853)) (node (node (lf 51129505521691) (lf 95669054717996) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980123829) (lf 1112503468981616688) (lf 16980123829) (lf 16980123829)) (node (lf 15504007331) (lf 8117360110635189665818) (lf 15504007331) (lf 15504007331)) (lf 9482761497348356702400)) (node (node (lf 1008911880453079196) (lf 954873082366558232) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736546106338197510) (lf 6493947543058389352456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 7305703376888051138596) (lf 69826438324327) (lf 69826438324327)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 806221308240166920) (lf 15906218149) (lf 15906218149)) (node (lf 8120885333) (lf 8117288045344570212364) (lf 8120885333) (lf 8120885333)) (node (lf 16980549813) (lf 8781713142954398154832) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981059645553180676) (lf 1117015862219309152) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1515671) (lf 122053777408014) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 1153009474127265806) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099734106334)) (node (node (lf 14832378013) (lf 139649654702126) (lf 14832378013) (lf 14832378013)) (node (lf 8523358271) (lf 1112511167039520838) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 8781587012478017601562) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195149)) (node (node (lf 125906229469349) (lf 8855392004271011168284) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188972610) (lf 9445453616455050592264) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773452463) (lf 8707854084876131860516) (lf 140203773452463) (lf 140203773452463)) (lf 3342663))) (node (node (node (lf 1122313) (lf 12483387450) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 1112510063367127048) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 8117360102938608271372) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284664) (lf 140753461313646) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 13423018008) (lf 1677910025) (lf 1677910025)) (node (lf 4362543145) (lf 1112511164086730778) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 999907975236206606) (lf 6510321697) (lf 6510321697)) (lf 70926889590897)) (node (node (lf 122606352326811) (lf 131955757547606) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 16577708126) (lf 1581121) (lf 1581121)) (node (lf 15906726115) (lf 9445804907121590779930) (lf 15906726115) (lf 15906726115)) (lf 3162395)) (node (node (lf 15503515811) (lf 9150368781461153497132) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (node (lf 62129722499121) (lf 8707800048277673082928) (lf 62129722499121) (lf 62129722499121)) (lf 3195229)))) (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 1117002671636545600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1080987069898670280) (lf 129751499767816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395718072385586) (lf 8781587036667273412678) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 147337511018500) (lf 864776899690758172) (lf 147337511018500) (lf 147337511018500)) (node (lf 11216124835161333661736) (lf 806234502648332300) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441811996) (lf 120955675049996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17249050875)) (node (node (lf 10404224882845128286226) (lf 105563719991326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325083) (lf 990882084149420068) (lf 12819325083) (lf 12819325083)) (node (lf 1153045214564941984) (lf 15972810766) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751841)) (node (node (lf 10625756950164884652056) (lf 9371702677753190219800) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 8117197971152999383048) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 8707800039481580060704) (lf 132507057823917) (lf 132507057823917)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 9150666042126304673878) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 6493947545257412608012) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 8191345275000580702288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 679955) (lf 1144001176099864606) (lf 679955) (lf 679955)) (node (lf 1482931) (lf 87968916439054) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 936833390257324046) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023726687)) (node (node (lf 2214830093) (lf 126455380754476) (lf 2214830093) (lf 2214830093)) (node (lf 12148121757) (lf 1062946277069520944) (lf 12148121757) (lf 12148121757)) (node (lf 64328745918501) (lf 8781442897289941483546) (lf 64328745918501) (lf 64328745918501)) (lf 3293443)) (node (node (lf 303139) (lf 1117002668952191000) (lf 303139) (lf 303139)) (node (lf 963883583378350214) (lf 8191047997842755108872) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 110621361578709332567638062) (lf 7674737337554715590692) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 1138755) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 806229004821676040) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 8781370831999322030092) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 8781650099156684619868) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 1135039056821846128) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 129754385448974) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 990882084149297166) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 18144022454287) (lf 131954281152576) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341871) (lf 13960110160) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 8707854079378573721626) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 9371954881531346681884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 8191093033839028895752) (lf 1925339) (lf 1925339)) (node (lf 9372026984762365821102) (lf 130852890460196) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 14228217940) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635831471) (lf 1112511162878771208) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832853203) (lf 8781442889593360089100) (lf 14832853203) (lf 14832853203)) (lf 8389615675)) (node (node (lf 2214797321) (lf 131951596797976) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 1153019921233346586) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 1153030364848504846) (lf 8657838161) (lf 8657838161)) (lf 70926889525313)) (node (node (lf 855771900802187414) (lf 139653010145376) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11806492703664705568816) (lf 15838576691) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1126030764565946594) (lf 90170691190816) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326235)) (node (node (lf 26940786663433) (lf 1008916279237279788) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 8707754990291166740488) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 120958090969136) (lf 132507192107217) (lf 132507192107217)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 7181131823) (lf 9298167925027583557696) (lf 7181131823) (lf 7181131823)) (node (lf 131956429430984) (lf 9445795890026731372552) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007251) (lf 8707854103567829532742) (lf 2007251) (lf 2007251))) (node (node (lf 85771370446980) (lf 1116978478823964700) (lf 85771370446980) (lf 85771370446980)) (node (lf 132504104607913) (lf 936847138179645452) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218709) (lf 122055186694156) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719085)) (node (node (lf 6862900449933387776138) (lf 138549069316126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953542829) (lf 12013830180) (lf 12953542829) (lf 12953542829)) (node (lf 7181475939) (lf 8117288053041151606810) (lf 7181475939) (lf 7181475939)) (lf 141303956250817)) (node (node (lf 123705863954589) (lf 8855211858086892765208) (lf 123705863954589) (lf 123705863954589)) (node (lf 15302557896) (lf 8781280757807751200776) (lf 15302557896) (lf 15302557896)) (node (lf 1135039063399415980) (lf 8781641058972081029152) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3211569))) (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (node (lf 59926403915789) (lf 9298240000213807661152) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976631495) (lf 8191048000041778364428) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 9445723872015111913552) (lf 8389566517) (lf 8389566517))) (node (node (lf 945853788618670227) (lf 1080969473014235200) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482805) (lf 108863664209934) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 1153006175592333326) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711701987074490430)) (node (node (lf 88521223397517) (lf 105564793733166) (lf 88521223397517) (lf 88521223397517)) (node (lf 1135012671697354924) (lf 1153018270220443696) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1603345246266892324) (lf 108861986488346) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3383707)) (node (node (lf 1017911383462019235) (lf 8412724187497681911832) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399367) (lf 9445426594857286320136) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735783) (lf 8707755005684329529380) (lf 140203907735783) (lf 140203907735783)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 806241099449761800) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120967193) (lf 7674584201973245181964) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 140752253354076) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 85772107743256) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 140754065293326) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 936845484885409806) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841377)) (node (node (lf 52229017165839) (lf 14362935382) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 999920075568562268) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 8707863086577828479002) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260687)) (node (node (lf 1368103) (lf 963880282023968798) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9445471630853560107016) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 8117459201921619902512) (lf 70926084202605) (lf 70926084202605)) (lf 3244369))) (node (node (node (lf 110511187370117) (lf 16107266160) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189365801) (lf 16577003528) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846151899) (lf 8191246158425383026700) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 87971199107208) (lf 86871887822876) (lf 87971199107208) (lf 87971199107208)) (node (lf 12416622745) (lf 1112503467907874848) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212113) (lf 1062963868517138446) (lf 123710025212113) (lf 123710025212113)) (lf 70926620958785)) (node (node (lf 999903581552459926) (lf 138555109113976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691323553) (lf 15973376110) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930661) (lf 8117360113933724549152) (lf 68727060930661) (lf 68727060930661)) (lf 3211553)) (node (node (lf 10920724719606218145828) (lf 9371954890327439704108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 122057602613296) (lf 132507191877809) (lf 132507191877809)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 1342130966965354530) (lf 1008923977697722454) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14295916691) (lf 792710503452491788) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 8707863110767084290118) (lf 2023635) (lf 2023635))) (node (node (lf 43433863667727) (lf 810734803673841694) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880044) (lf 12013633548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1135030266232520916) (lf 129751768203276) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050861)) (node (node (lf 8043618172539877081226) (lf 105564391079976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550774941) (lf 1071955128611618852) (lf 12550774941) (lf 12550774941)) (node (lf 15504023779) (lf 7674584209669826576410) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171700928)) (node (node (lf 123708011454617) (lf 7084333434206809341976) (lf 123708011454617) (lf 123708011454617)) (node (lf 15302557828) (lf 9126920200) (lf 15302557828) (lf 15302557828)) (node (lf 62129856929895) (lf 129753110380576) (lf 62129856929895) (lf 62129856929895)) (lf 3391797))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11879686285) (lf 9372063014101892137072) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 9445426597056309575692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 9445732879214366670928) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704687645) (lf 123158725222496) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730989123072213014) (lf 114357195898894) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 936836688792256526) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887615)) (node (node (lf 121506572230797) (lf 126455514972206) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671294636188) (lf 936857586157355078) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16443613413) (lf 8117504225823265783834) (lf 16443613413) (lf 16443613413)) (lf 3260681)) (node (node (lf 88255274378863047984037892) (lf 900806797361922076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362699792520) (lf 7674566185375712411656) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507191861423) (lf 8707800041680603316260) (lf 132507191861423) (lf 132507191861423)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 11543273516) (lf 13355786375) (lf 13355786375)) (node (lf 4228243471) (lf 1112503466297262088) (lf 4228243471) (lf 4228243471)) (node (lf 1549304248956256280) (lf 8707601870102859120652) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2039929) (lf 140752387571806) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 891811142845382682) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 1071953475719790606) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 86441664369572614550798358) (lf 16913072252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 1062970470351863900) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 130852219371546) (lf 7449976939) (lf 7449976939)) (lf 3195157)) (node (node (lf 11342766243) (lf 1008916278968844328) (lf 11342766243) (lf 11342766243)) (node (lf 5436465167) (lf 8191147077034557440008) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202545) (lf 8781541988576371720240) (lf 70926084202545) (lf 70926084202545)) (lf 3277139))) (node (node (node (lf 900812293645844612) (lf 17046790270) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695688745) (lf 1071955126732570632) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675162) (lf 9445624755439914237964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9372081034554964132026)) (node (node (lf 101165808427144) (lf 105563585773596) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711688377) (lf 10738393120) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 14764703758) (lf 123710025113761) (lf 123710025113761)) (lf 116061638501487749844697152)) (node (node (lf 53328528793629) (lf 6198808653873847435288) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953460897) (lf 1153051258992459884) (lf 12953460897) (lf 12953460897)) (node (lf 13429734148749317144620) (lf 9445525687243228184608) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195173)) (node (node (lf 101716705222821) (lf 1008916279371497518) (lf 101716705222821) (lf 101716705222821)) (node (lf 184725470322766) (lf 8191345235418162102280) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419117745) (lf 129754184122416) (lf 141303419117745) (lf 141303419117745)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 8855401024664405458996) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 132505178595529) (lf 122054918258696) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731607728) (lf 8191291226307494019142) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1269899) (lf 109961364463640) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681343016) (lf 806229005090111500) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839366271999406669852) (lf 8781587004781436207116) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14020102025499227619436)) (node (node (lf 50029859659795) (lf 136349911810076) (lf 50029859659795) (lf 50029859659795)) (node (lf 1531963) (lf 891811143516471332) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1062971565098647566) (lf 141302345375905) (lf 141302345375905)) (lf 141304358904033)) (node (node (lf 53330676293661) (lf 6346391613663047041048) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 6493884492663606050824) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057873069) (lf 8117504229121800667168) (lf 132507057873069) (lf 132507057873069)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 1135039060915486832) (lf 7315267629) (lf 7315267629)) (node (lf 761941) (lf 1062926485121253388) (lf 761941) (lf 761941)) (node (lf 1859795) (lf 140750776959046) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105864873598982) (lf 1008893187278503966) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 483379) (lf 1153057303689166860) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 9445804899425009385484) (lf 1826911) (lf 1826911)) (lf 16980484317)) (node (node (lf 1946378253) (lf 105564659515436) (lf 1946378253) (lf 1946378253)) (node (lf 12953428125) (lf 12013928496) (lf 12953428125) (lf 12953428125)) (node (lf 1053968771944571042) (lf 8191147086930162090010) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3162371)) (node (node (lf 1008911880453079192) (lf 963880281621315608) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 7305604282303086018568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567834702) (lf 8117360116132747804708) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 630578722608611336) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167513) (lf 8191075021639542636556) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 9445804936808404729936) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 1135030260728823904) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1466382) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 792723697592205326) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106302)) (node (node (lf 14832345229) (lf 131953475846196) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 13289021510) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 9445669799132769419290) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 125905424130181) (lf 8855401011470265925660) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794255) (lf 6493992579054663139336) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017742) (lf 8781641061171104284708) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162443))) (node (node (node (lf 9740061028098481635332) (lf 12886040640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 999873890375589896) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869851) (lf 8191147079233580695564) (lf 6241869851) (lf 6241869851)) (node (lf 136905708437688) (lf 9445804952201567518828) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214797321) (lf 116558433779736) (lf 2214797321) (lf 2214797321)) (node (lf 4362543129) (lf 12013748250) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313297) (lf 13288128526) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590881)) (node (node (lf 122606352326807) (lf 131956428636256) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356162593) (lf 1062971569863491678) (lf 35738356162593) (lf 35738356162593)) (node (lf 16846266603) (lf 6493992592248802672672) (lf 16846266603) (lf 16846266603)) (lf 3195163)) (node (node (lf 15503581351) (lf 9371729710346070769708) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 8117459179931387346952) (lf 6375989263) (lf 6375989263)) (node (lf 70926083956785) (lf 8781587024572645507120) (lf 70926083956785) (lf 70926083956785)) (lf 3244381)))) (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (node (lf 828759099802157192) (lf 9371909865326282195008) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 123159329751240) (lf 130851011411976) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023669) (lf 9445669823322025230406) (lf 2023669) (lf 2023669))) (node (node (lf 147337511141389) (lf 109961632899100) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751783081) (lf 806241099718197260) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890978005) (lf 8707854071681992327180) (lf 123709890978005) (lf 123709890978005)) (lf 139105067180253)) (node (node (lf 10404368998033204142098) (lf 13423067166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16845856923) (lf 990890335318802468) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564843680) (lf 17180917774) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304224686305)) (node (node (lf 10625756967207516225564) (lf 7822194189957278826520) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369674953) (lf 8190984947447971807240) (lf 15369674953) (lf 15369674953)) (node (lf 139104396091565) (lf 8191345248612301635616) (lf 139104396091565) (lf 139104396091565)) (lf 3326251))) (node (node (node (lf 729663413244969092) (lf 3449251) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941055082509) (lf 9372026971011221946454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 7305604284502109274124) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 120960238452816) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 109962706640940) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 135800423710734) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 999883785980035086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 115457138711704186634747998)) (node (node (lf 6241394717) (lf 131952938975276) (lf 6241394717) (lf 6241394717)) (node (lf 16980025501) (lf 1112518862144634928) (lf 16980025501) (lf 16980025501)) (node (lf 1603345246266892386) (lf 9445525683944693301274) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3318163)) (node (node (lf 6644080675) (lf 1135017067461705752) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177416278150) (lf 84671522357256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090855) (lf 8117459195324550135844) (lf 132507192090855) (lf 132507192090855)) (lf 3506491))) (node (node (node (lf 1543577607) (lf 10201686040) (lf 1543577607) (lf 1543577607)) (node (lf 4228259887) (lf 806232303356608520) (lf 4228259887) (lf 4228259887)) (node (lf 8120967253) (lf 9445453618654073847820) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 9445732885811436437596) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 1135043454868357240) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 130853897093134) (lf 1564839) (lf 1564839)) (node (lf 6510338141) (lf 999889283538255886) (lf 6510338141) (lf 6510338141)) (lf 2105473)) (node (node (lf 52229017165851) (lf 136352327729216) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 16577593424) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526567) (lf 8781641055673546145818) (lf 131407143526567) (lf 131407143526567)) (lf 3162383)) (node (node (lf 8412526037914533249156) (lf 9298239962830412316700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 90169080578056) (lf 1794187) (lf 1794187)) (node (lf 9372026984762097385646) (lf 140748495257636) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342667))) (node (node (node (lf 1188972293469052932) (lf 14362435670) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1071961176731410598) (lf 9127223304) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846135515) (lf 9445525676248111906828) (lf 16846135515) (lf 16846135515)) (lf 8523833403)) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 806234503990509600) (lf 8120639513) (lf 8120639513)) (node (lf 6510223393) (lf 990906273405468686) (lf 6510223393) (lf 6510223393)) (lf 70926889394241)) (node (node (lf 999887088878043286) (lf 136355548954736) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11806492703664705568800) (lf 15839158380) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 8707601881097975398432) (lf 1941613) (lf 1941613)) (lf 3440927)) (node (node (lf 26940786647049) (lf 1080973873275338796) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 8707854091473201627184) (lf 132507192107185) (lf 132507192107185)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 7181131811) (lf 9150666030031676768320) (lf 7181131811) (lf 7181131811)) (node (lf 102157552558725185994768402) (lf 9445804897225986129928) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 8781641079862801956934) (lf 2007219) (lf 2007219))) (node (node (lf 94567463469188) (lf 1134992877333479452) (lf 94567463469188) (lf 94567463469188)) (node (lf 864788446912544936) (lf 990890333708189708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890928797) (lf 8707863078881247084556) (lf 123709890928797) (lf 123709890928797)) (lf 141304224719069)) (node (node (lf 8043492070650799079562) (lf 139648580960286) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542813) (lf 11006828580) (lf 12953542813) (lf 12953542813)) (node (lf 6778806307) (lf 87971265249306) (lf 6778806307) (lf 6778806307)) (lf 141303956119745)) (node (node (lf 106113677893785) (lf 9150359763266782461976) (lf 106113677893785) (lf 106113677893785)) (node (lf 14228717700) (lf 9445363544462503018504) (lf 14228717700) (lf 14228717700)) (node (lf 1135037413930598572) (lf 9445723845626832846880) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260721))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 9372026976508780085344) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631447) (lf 84671790792716) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 122059750096976) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946361875) (lf 1116998270033264704) (lf 1946361875) (lf 1946361875)) (node (lf 11363716797751741530148) (lf 135802974158862) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202833862871) (lf 738678302235164686) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985967)) (node (node (lf 10805813403) (lf 13423198254) (lf 10805813403) (lf 10805813403)) (node (lf 1135012671697354908) (lf 1153018270221000752) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15906676963) (lf 8707755000186771390490) (lf 15906676963) (lf 15906676963)) (lf 3178761)) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 6051252706886319079432) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 8781541981979301953572) (lf 132507192058031) (lf 132507192058031)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 10604339230) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 891787497708085256) (lf 61027123601455) (lf 61027123601455)) (node (lf 1549291054145634328) (lf 8117306059743079727116) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089207) (lf 8781713149551467921500) (lf 2089207) (lf 2089207))) (node (node (lf 14429708439) (lf 86871619387416) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 806234503587856410) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 999895880608120846) (lf 6510338129) (lf 6510338129)) (lf 70927023841345)) (node (node (lf 17044242358287) (lf 15034024032) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114341567) (lf 14764703795) (lf 17114341567) (lf 17114341567)) (node (lf 1108012517094375590) (lf 8781650062872800903194) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293455)) (node (node (lf 3154452519) (lf 6420241649148895789096) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 7305703361494888349704) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 8191246178216592326704) (lf 62129856946257) (lf 62129856946257)) (lf 3260753))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622125) (lf 1062947927477813256) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070875) (lf 108861046964236) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 101165808427158) (lf 92369446043676) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622837) (lf 1112511164489383968) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 1071971067906097166) (lf 141302345490653) (lf 141302345490653)) (lf 70926084087873)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 16577839214) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129722662957) (lf 8191147090228696973344) (lf 62129722662957) (lf 62129722662957)) (lf 3244321)) (node (node (lf 97318121824421) (lf 8265006131814288850990) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 114358336749576) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 8707863098672456384560) (lf 141303419347153) (lf 141303419347153)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370914) (lf 1117010368754810966) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134419) (lf 891789696731037708) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8781650087062056714310) (lf 2023603) (lf 2023603))) (node (node (lf 1215997190170861574) (lf 837756401438113822) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564880040) (lf 16577036300) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1008927827197329564) (lf 130851279847436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249050845)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 16980074669) (lf 891811144321777712) (lf 16980074669) (lf 16980074669)) (node (lf 15772459235) (lf 90170288537626) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171569856)) (node (node (lf 864779649745649816) (lf 900815593186639896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 1062924286097997832) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 130852622024736) (lf 69826572574827) (lf 69826572574827)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 9372081028500401651824) (lf 15906250925) (lf 15906250925)) (node (lf 1108003719927611542) (lf 6051252709085342334988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 129756331606096) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981046451145162756) (lf 131954818244720) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515699) (lf 135803645329422) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 10737680398) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 14832345243) (lf 131953073193006) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 936857582130823238) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 8191291202118238208026) (lf 134706081079461) (lf 134706081079461)) (lf 3293449)) (node (node (lf 88255274414894044026257412) (lf 8264852999531353325596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745551) (lf 8117288043145546956808) (lf 745551) (lf 745551)) (node (lf 140203773485287) (lf 8781587017975575740452) (lf 140203773485287) (lf 140203773485287)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 11678081070) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 990866690986631176) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 8781388846397831544844) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 8781713150650979549278) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 1112503467505221658) (lf 3825639465) (lf 3825639465)) (node (lf 53332689952801) (lf 1153018270220419086) (lf 53332689952801) (lf 53332689952801)) (lf 70927023743073)) (node (node (lf 86441664369572614550765582) (lf 17047289982) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 1071977669606621276) (lf 12819226783) (lf 12819226783)) (node (lf 893035) (lf 140747824168986) (lf 893035) (lf 893035)) (lf 3227925)) (node (node (lf 11745435815) (lf 8855446054063609479208) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 96766150443016) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 8117504237917893689392) (lf 62129856716849) (lf 62129856716849)) (lf 3227993))) (node (node (node (lf 7379454317793297612932) (lf 702645114081869848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 1112519958971924488) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 16577200160) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 1062970465587003406) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002361)) (node (node (lf 35736342749209) (lf 6420169582758764707864) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559281) (lf 630578715562180616) (lf 17248559281) (lf 17248559281)) (node (lf 13429788193594314407980) (lf 7674737335355692335136) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227941)) (node (node (lf 97318121808009) (lf 1080973873409556526) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513271053890756686) (lf 120955406614536) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837136) (lf 130853695766576) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 792726454291169416) (lf 963880284305670208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 8707863076682223829000) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011597390000) (lf 114362497499206) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1155085) (lf 1008889888743620632) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126824) (lf 1112473779751305228) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441861148) (lf 9445669791436188024844) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14020102025499227619420)) (node (node (lf 50031738740763) (lf 94568603549726) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 1112497970618089508) (lf 8254873627) (lf 8254873627)) (node (lf 1153045214564942032) (lf 1071978764487606286) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358904001)) (node (node (lf 53330676293657) (lf 6420178589958019465240) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 7305541231908302716936) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127639725) (lf 8191291205416773091360) (lf 139104127639725) (lf 139104127639725)) (lf 3195179))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 8855401042256591503444) (lf 3020201997) (lf 3020201997)) (node (lf 14832804051) (lf 1152998479010840588) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 8781713137456840015942) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1116979578335592478) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 98416625664014) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 792718200033984526) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 6241361947) (lf 13423181868) (lf 6241361947) (lf 6241361947)) (node (lf 16980123821) (lf 16577331248) (lf 16980123821) (lf 16980123821)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 1008911880453062808) (lf 1008916277895102488) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023044231) (lf 7674539163777948139528) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567834670) (lf 96768029491236) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 15906218125) (lf 1112466082901360648) (lf 15906218125) (lf 15906218125)) (node (lf 8120967255) (lf 87970325725196) (lf 8120967255) (lf 8120967255)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 1144037459983581280) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 974862) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 891802890870751246) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099733975230)) (node (node (lf 990879889489084556) (lf 131953878499386) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 16577511494) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219110) (lf 8191345245313766752282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260685)) (node (node (lf 6641602578041397330052) (lf 8855446047466539712540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925327) (lf 7674584199774221926408) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017710) (lf 122056797306916) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195211))) (node (node (node (lf 1188963496369373188) (lf 12885450816) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 104465417232550) (lf 999897532694511624) (lf 104465417232550) (lf 104465417232550)) (node (lf 6376087579) (lf 96766418878476) (lf 6376087579) (lf 6376087579)) (lf 140754200477880)) (node (node (lf 270361) (lf 123155503644696) (lf 270361) (lf 270361)) (node (lf 8120705081) (lf 1062947928685772826) (lf 8120705081) (lf 8120705081)) (node (lf 53332555735073) (lf 1062958370958917646) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590849)) (node (node (lf 122608365609119) (lf 136354475212896) (lf 122608365609119) (lf 122608365609119)) (node (lf 35737953509409) (lf 1112518865231642718) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943843) (lf 7305649331493499338784) (lf 16040943843) (lf 16040943843)) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 8265006130714777223212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 8191246156226359771144) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161132323242032) (lf 9445669811227397324848) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 3154485283) (lf 8855446067257749012544) (lf 3154485283) (lf 3154485283)) (node (lf 131955422773448) (lf 140746616209416) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056437) (lf 8191345269503022563398) (lf 2056437) (lf 2056437))) (node (node (lf 1206988891270258692) (lf 954848892238331932) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030849705) (lf 891811141905858572) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890977949) (lf 8781641047976964751372) (lf 123709890977949) (lf 123709890977949)) (lf 16980599021)) (node (node (lf 10404369013426366930962) (lf 123155906297886) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004372998078618) (lf 990882085961695268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214430625952) (lf 1071986461069115406) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224555201)) (node (node (lf 10625756967207516209176) (lf 8264916047727113371672) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 14295834757) (lf 76974940848136) (lf 14295834757) (lf 14295834757)) (node (lf 1135039063399416036) (lf 120957017227296) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457327))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 9372062999808240975958) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376054855) (lf 7674539165976971395084) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 8707854109065387671632) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 1080958477897957420) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 98417296834574) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 10334978062) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 115457138711704186634747966)) (node (node (lf 51129505521677) (lf 98967723868206) (lf 51129505521677) (lf 51129505521677)) (node (lf 16979959965) (lf 1071955129416925232) (lf 16979959965) (lf 16979959965)) (node (lf 1603340847750594596) (lf 7674737332057157451802) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3326211)) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 8707556831907562078216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203907735787) (lf 8191246171619522560036) (lf 140203907735787) (lf 140203907735787)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (node (lf 3288719375) (lf 1112477078017802248) (lf 3288719375) (lf 3288719375)) (node (lf 6510256153) (lf 6493992581253686394892) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 129757136912476) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1144050654123114616) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 135805658841102) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 11006148622) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841401)) (node (node (lf 18144022421519) (lf 138551351017536) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575611) (lf 1062963873282097232) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 9445723842328297963546) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 9372062967922403770396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 8707601867903835865096) (lf 1925259) (lf 1925259)) (node (lf 9372022478413690945710) (lf 9445804912619148918820) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178833))) (node (node (node (lf 110511187370119) (lf 15033524320) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635823270) (lf 12013600776) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853147) (lf 7674737324360576057356) (lf 14832853147) (lf 14832853147)) (lf 17114833147)) (node (node (lf 101715631349897) (lf 138548666662936) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 1112485875721568288) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 999913472794427406) (lf 8657838113) (lf 8657838113)) (lf 70926621089889)) (node (node (lf 999903581619609754) (lf 138554572243056) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788228421268019740704) (lf 15838666860) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930667) (lf 7305703374689027883040) (lf 68727060930667) (lf 68727060930667)) (lf 3490079)) (node (node (lf 31338833158153) (lf 1117002670294368300) (lf 31338833158153) (lf 31338833158153)) (node (lf 14966972615) (lf 9445624753240890982408) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363537) (lf 8781641067768174051376) (lf 141303419363537) (lf 141303419363537)) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 9298239982621621616704) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 693631310173945868) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 9445723866517553774662) (lf 2056439) (lf 2056439))) (node (node (lf 94568470126730) (lf 774706006654812190) (lf 94568470126730) (lf 94568470126730)) (node (lf 8855301943827497320616) (lf 999897532962947084) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218653) (lf 8781650055176219508748) (lf 139103322218653) (lf 139103322218653)) (lf 17249050869)) (node (node (lf 8043618172539944263818) (lf 94569274638376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980123835) (lf 16577232932) (lf 16980123835) (lf 16980123835)) (node (lf 7181492323) (lf 6493992588950267789338) (lf 7181492323) (lf 7181492323)) (lf 141303419248833)) (node (node (lf 123705863938201) (lf 9297933715856727310360) (lf 123705863938201) (lf 123705863938201)) (node (lf 15302459524) (lf 792708304429236232) (lf 15302459524) (lf 15302459524)) (node (lf 1135039063399366828) (lf 122056528871456) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309873))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 9298276029010826690656) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 8707556834106585333772) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 8707863116264642429008) (lf 16980582645) (lf 16980582645))) (node (node (lf 3556974611) (lf 1135012668542779456) (lf 3556974611) (lf 3556974611)) (node (lf 12416622757) (lf 114354578415630) (lf 12416622757) (lf 12416622757)) (node (lf 123710025162911) (lf 792721498568917006) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985951)) (node (node (lf 121506840682651) (lf 123156980039726) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135012671697289372) (lf 1153057306105086000) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 130307497681061) (lf 8781541976481743814682) (lf 130307497681061) (lf 130307497681061)) (lf 3211529)) (node (node (lf 55528894308389) (lf 9298239960631389061144) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 6493974564656153624584) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735759) (lf 8191291207615796346916) (lf 140203907735759) (lf 140203907735759)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 11275427880) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 891787500996575240) (lf 61026184060943) (lf 61026184060943)) (node (lf 12691900407449786155032) (lf 8191093036038052151308) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023655) (lf 129757271130206) (lf 2023655) (lf 2023655))) (node (node (lf 14429642887) (lf 92369177608216) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 806241100657721370) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 11811553294) (lf 8657838175) (lf 8657838175)) (lf 70927023808625)) (node (node (lf 34636696870927) (lf 16107765872) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 14765416540) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720617126) (lf 9445732849527552720922) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326223)) (node (node (lf 6912548903) (lf 8264925063722461151272) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 7674638242969750470664) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946225) (lf 108863462883376) (lf 62129856946225) (lf 62129856946225)) (lf 3293521))) (node (node (node (lf 756688309476966532) (lf 16644137080) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688749) (lf 1062924286836965384) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569883) (lf 8707754992490189996044) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 101165338640520) (lf 94568469331996) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 10737836064) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212065) (lf 1153035862406725646) (lf 123710025212065) (lf 123710025212065)) (lf 116061638510497148659695712)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526449) (lf 17181335680) (lf 12953526449) (lf 12953526449)) (node (lf 68727060930605) (lf 96767761055776) (lf 68727060930605) (lf 68727060930605)) (lf 3277089)) (node (node (lf 92919941079177) (lf 8855301942174068244526) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 8707800026287440527368) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347121) (lf 8781650074967428808752) (lf 141303419347121) (lf 141303419347121)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1117015866312949856) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 990868890009583628) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056419) (lf 9445732873716808532038) (lf 2056419) (lf 2056419))) (node (node (lf 1216014782356905990) (lf 864777999202385950) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1080969475564863656) (lf 1062947927746248716) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1135030266232520860) (lf 140746884644876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664527069)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (node (lf 16980074653) (lf 1112497971423395888) (lf 16980074653) (lf 16980074653)) (node (lf 15369789603) (lf 7305703371390492999706) (lf 15369789603) (lf 15369789603)) (lf 9482770506746634698944)) (node (node (lf 1008894837821505688) (lf 8264925054926368129048) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12027736550504854511682) (lf 1071931485486956552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826572574823) (lf 140748226822176) (lf 69826572574823) (lf 69826572574823)) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1466487) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 6493974566855176880140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 130855843250256) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645553180690) (lf 136352864755832) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564857) (lf 120958292295694) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194702) (lf 1062937480237678606) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 10805813389) (lf 136351119769646) (lf 10805813389) (lf 10805813389)) (node (lf 4362592303) (lf 1112503470458011718) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 114359544709146) (lf 15906676901) (lf 15906676901)) (lf 3326217)) (node (node (lf 125905424130211) (lf 8264916049926136627228) (lf 125905424130211) (lf 125905424130211)) (node (lf 876623) (lf 87970057289736) (lf 876623) (lf 876623)) (node (lf 131407411994799) (lf 9445669804630327558180) (lf 131407411994799) (lf 131407411994799)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 12080734260) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 990890333439754248) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376104027) (lf 7305703363693911605260) (lf 6376104027) (lf 6376104027)) (node (lf 140754200477940) (lf 130857722298476) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 204823) (lf 102264782405656) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 990890334647713818) (lf 3825639449) (lf 3825639449)) (node (lf 6510321745) (lf 936857579513495566) (lf 6510321745) (lf 6510321745)) (lf 70927023743041)) (node (node (lf 88521357615255) (lf 131955623329876) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 1153042462899437660) (lf 17114325167) (lf 17114325167)) (node (lf 909419) (lf 8781713113267584204826) (lf 909419) (lf 909419)) (lf 3277077)) (node (node (lf 11342766215) (lf 9150593959243499175976) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 8707655911099364409352) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186193) (lf 8191291214212866113584) (lf 70926084186193) (lf 70926084186193)) (lf 3277145))) (node (node (node (lf 900812294652502150) (lf 711652313336627224) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416605737) (lf 1153019920025387016) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057749) (lf 8191291194421656813580) (lf 68725987057749) (lf 68725987057749)) (lf 68727732019293)) (node (node (lf 32437673631771) (lf 117658213859356) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1062947929088426016) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474257) (lf 1071977664975962126) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002353)) (node (node (lf 53328528793625) (lf 900805697581842456) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559265) (lf 5682227753418909384712) (lf 17248559265) (lf 17248559265)) (node (lf 13429788191944845590572) (lf 8191246169420499304480) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309861)) (node (node (lf 101716168319113) (lf 1117002670428586030) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 8707854069482969071624) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837104) (lf 140749300564016) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3424615))))) (node (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 828755251310133384) (lf 1008916280579457088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 132506252353737) (lf 8781650052977196253192) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 8707800060372300988486) (lf 958563) (lf 958563))) (node (node (lf 147336437276676) (lf 1134990678310223896) (lf 147336437276676) (lf 147336437276676)) (node (lf 11216124835161333678124) (lf 806232303625043980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492372788973043740) (lf 8191345237617185357836) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768221)) (node (node (lf 50031738707987) (lf 95668115193886) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 936847139790258212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714698912) (lf 15838576654) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304358772929)) (node (node (lf 10625612834976808796184) (lf 900806797093486616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 7674476113383164837896) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 114359947362336) (lf 139104396091621) (lf 139104396091621)) (lf 3244331))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 9371954913417183887446) (lf 7315234853) (lf 7315234853)) (node (lf 16443482325) (lf 5903651734897633214476) (lf 16443482325) (lf 16443482325)) (node (lf 1728691) (lf 9445795924111591833670) (lf 1728691) (lf 1728691))) (node (node (lf 221203) (lf 1134993976845107230) (lf 221203) (lf 221203)) (node (lf 417811) (lf 98417028366350) (lf 417811) (lf 417811)) (node (lf 69825364451359) (lf 891797393312530446) (lf 69825364451359) (lf 69825364451359)) (lf 2089087)) (node (node (lf 51129237069837) (lf 123156845821996) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123805) (lf 1062947930162167856) (lf 16980123805) (lf 16980123805)) (node (lf 59930162520101) (lf 8707655920994969059354) (lf 59930162520101) (lf 59930162520101)) (lf 3227907)) (node (node (lf 1335331) (lf 1026930676404617240) (lf 1335331) (lf 1335331)) (node (lf 1035945575865450695) (lf 8117261021547782684680) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 110620845065368920025317422) (lf 8707655926492527198244) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3309953) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 98415417606152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272537) (lf 8707583855704349605900) (lf 6510272537) (lf 6510272537)) (node (lf 16443416757) (lf 8707863122861712195676) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 1117024658312331376) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 2023438) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 936838887815544846) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881518900173848766)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1062958375723958342) (lf 4228243487) (lf 4228243487)) (node (lf 13208400238163494748198) (lf 120956614574106) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293453)) (node (node (lf 8412526040113757855906) (lf 9150593952646429409308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695883) (lf 8117306057544056471560) (lf 1695883) (lf 1695883)) (node (lf 8855513644349823500462) (lf 129753378816036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363))) (node (node (node (lf 1188972292462395396) (lf 1638539) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130853696299174) (lf 999873892053663752) (lf 130853696299174) (lf 130853696299174)) (node (lf 14967087323) (lf 8707655913298387664908) (lf 14967087323) (lf 14967087323)) (lf 8523849851)) (node (node (lf 204809) (lf 125354526933016) (lf 204809) (lf 204809)) (node (lf 3825541145) (lf 1071955127940530202) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313249) (lf 1071965570347876366) (lf 70925010313249) (lf 70925010313249)) (lf 70926889525345)) (node (node (lf 122608365592731) (lf 138553498501216) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862469153) (lf 1112519964743286878) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 7674584212968361459744) (lf 16846282987) (lf 16846282987)) (lf 3277083)) (node (node (lf 1384489) (lf 963880282963492908) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 108860778528776) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363565) (lf 8191345257408394657840) (lf 141303419363565) (lf 141303419363565)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 9150593972437638709312) (lf 3959808045) (lf 3959808045)) (node (lf 131956429430990) (lf 8781713103371979554824) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267))) (node (node (lf 774704907278172292) (lf 963856091493089308) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030833321) (lf 1112497969007476748) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510733455517) (lf 9445723834631716569100) (lf 121510733455517) (lf 121510733455517)) (lf 16980599005)) (node (node (lf 102815008792731) (lf 136350046027806) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542837) (lf 11006271524) (lf 12953542837) (lf 12953542837)) (node (lf 6913040483) (lf 1153051255569743886) (lf 6913040483) (lf 6913040483)) (lf 141303956250849)) (node (node (lf 88521357631641) (lf 8412490000317058220056) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369576581) (lf 8707493781512778776584) (lf 15369576581) (lf 15369576581)) (node (lf 1080994218402152620) (lf 8707854082677108604960) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 9150666047623862812768) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839052823) (lf 8117261023746805940236) (lf 5839052823) (lf 5839052823)) (node (lf 8121131061) (lf 8781641085360360095824) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 1008911878976176192) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 98418102239246) (lf 1466515) (lf 1466515)) (node (lf 123710025195735) (lf 1062934181702746126) (lf 123710025195735) (lf 123710025195735)) (lf 115457138711704186634616894)) (node (node (lf 6241361933) (lf 102266258800686) (lf 6241361933) (lf 6241361933)) (node (lf 864793395117523100) (lf 1112519961656279088) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1603345245797105700) (lf 8191246166121964421146) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3547567)) (node (node (lf 15235063971) (lf 8855401009271242670104) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865442438) (lf 8781343808202534502408) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192090799) (lf 108862657576996) (lf 132507192090799) (lf 132507192090799)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 10470121500) (lf 4764803079) (lf 4764803079)) (node (lf 7449485359) (lf 806234502379896840) (lf 7449485359) (lf 7449485359)) (node (lf 8120868889) (lf 7305649320498383061004) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 130856648556636) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 1144052853146370172) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 140749501890574) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 891809487940616206) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841393)) (node (node (lf 34636831121423) (lf 139650862661696) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575599) (lf 1112518864292118608) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846534) (lf 122056126218266) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244303)) (node (node (lf 8412526040113757855876) (lf 6420241643651337650206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491869834) (lf 8781388844198808289288) (lf 128657491869834) (lf 128657491869834)) (node (lf 1974385) (lf 7674737344151785357360) (lf 1974385) (lf 1974385)) (lf 3211601))) (node (node (node (lf 110512261111943) (lf 15033172035) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 9127780360) (lf 1450033) (lf 1450033)) (node (lf 14967070931) (lf 8117459182130410602508) (lf 14967070931) (lf 14967070931)) (lf 16980599019)) (node (node (lf 828750302635278472) (lf 139648178307096) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 936847139521822752) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 13959299086) (lf 70925010214945) (lf 70925010214945)) (lf 70926621089857)) (node (node (lf 999903581619609750) (lf 139654083887216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575585) (lf 16577822828) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478821) (lf 7674638256163890004000) (lf 68726792478821) (lf 68726792478821)) (lf 3178785)) (node (node (lf 31339370061833) (lf 9150593961442522431532) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040714439) (lf 8117504215927661133832) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 9445723854422925869104) (lf 141303419363505) (lf 141303419363505)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 9298276011418640646208) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698586323) (lf 720652908340822028) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 122059079008326) (lf 2023651) (lf 2023651))) (node (node (lf 25840603750407) (lf 783713205909569566) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080961229026328744) (lf 1112511163147206668) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103053717661) (lf 9445732841830971326476) (lf 139103053717661) (lf 139103053717661)) (lf 141304224653533)) (node (node (lf 8043618171440365453450) (lf 95668786282536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980074677) (lf 1062947929356861476) (lf 16980074677) (lf 16980074677)) (node (lf 6913024035) (lf 7305649328194964455450) (lf 6913024035) (lf 6913024035)) (lf 9482770506747171700960)) (node (node (lf 123708011454621) (lf 9371720692151699734552) (lf 123708011454621) (lf 123708011454621)) (node (lf 125358554284164) (lf 999873890375286792) (lf 125358554284164) (lf 125358554284164)) (node (lf 1957999) (lf 8707863089876363362336) (lf 1957999) (lf 1957999)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 9298276037806919712880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 8781343810401557757964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 8781650092559614853200) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704687641) (lf 1144019867797536832) (lf 5704687641) (lf 5704687641)) (node (lf 1098979476296319140) (lf 114361222430734) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862863) (lf 891800691847462926) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887647)) (node (node (lf 10537361549) (lf 125356003328046) (lf 10537361549) (lf 10537361549)) (node (lf 1135009372759752860) (lf 936857579513495603) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 15369789605) (lf 9445624763136495632410) (lf 15369789605) (lf 15369789605)) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 9298275989428408090648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399305) (lf 7305631303900850290696) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 114360215797796) (lf 140203907735727) (lf 140203907735727)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 11543863340) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 936847137911209992) (lf 3154436111) (lf 3154436111)) (node (lf 1549304248956272664) (lf 90169349013516) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023639) (lf 130856782774366) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 1112485875318915098) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 1062946276330831886) (lf 6510338081) (lf 6510338081)) (lf 70927023808609)) (node (node (lf 52228882915343) (lf 16644636792) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 14764925020) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227)) (lf 3178773)) (node (node (lf 6912598055) (lf 8265006128515753967656) (lf 6912598055) (lf 6912598055)) (node (lf 7449747535) (lf 8117360100739585015816) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202577) (lf 8707755012281399296048) (lf 70926084202577) (lf 70926084202577)) (lf 3342673))) (node (node (node (lf 900803497552822404) (lf 16912572540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 1112518859460280328) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 8781541968785162420236) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 828750302635278472) (lf 95667980976156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 12013797408) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490641) (lf 999920069864292366) (lf 141302345490641) (lf 141302345490641)) (lf 116061638510497148122693696)) (node (node (lf 35736342749213) (lf 5829873772398985314328) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526433) (lf 1112519965682810988) (lf 12953526433) (lf 12953526433)) (node (lf 13429788193594314408036) (lf 8707655924293503942688) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326241)) (node (node (lf 97318121824393) (lf 963880283097710638) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 8781587002582412951560) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057660081) (lf 9445732861622180626480) (lf 132507057660081) (lf 132507057660081)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 3288703013) (lf 1135030264822464608) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 999876089398542348) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 129755660517446) (lf 2056403) (lf 2056403))) (node (node (lf 1216014783430647814) (lf 109961767116830) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466419) (lf 1071955127001006092) (lf 1466419) (lf 1466419)) (node (lf 1135028616763703452) (lf 8781713105571002810380) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16980549869)) (node (node (lf 18143888236557) (lf 138549740404776) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953493661) (lf 936847140595564592) (lf 12953493661) (lf 12953493661)) (node (lf 15772475619) (lf 7674638252865355120666) (lf 15772475619) (lf 15772475619)) (lf 9482770504547611443392)) (node (node (lf 8265006124671624773784) (lf 8265006119719660945432) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027664488512300269574) (lf 1152996279987585032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856897071) (lf 9445795903220870905888) (lf 62129856897071) (lf 62129856897071)) (lf 3359031))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (node (lf 11611185293) (lf 630578718045208584) (lf 11611185293) (lf 11611185293)) (node (lf 6510272597) (lf 7674566187574735667212) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 140751448047696) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981059645553131524) (lf 1080987063388209219) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1515687) (lf 122057803939854) (lf 1515687) (lf 1515687)) (node (lf 8265145767599913156766) (lf 1071944679626637326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140203773386943)) (node (node (lf 121506840682637) (lf 138550143057966) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592287) (lf 999907980940656710) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 8707800036183045177370) (lf 16443547813) (lf 16443547813)) (lf 3178765)) (node (node (lf 125905692598437) (lf 8855220867485170778140) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 8707583853505326350344) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 120957285662756) (lf 140203773485231) (lf 140203773485231)) (lf 3260743))) (node (node (node (lf 891803995751907463) (lf 12080144436) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 91277957943850287122137102) (lf 990866692798906376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241869907) (lf 7674638245168773726220) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 140753327095916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639541) (lf 999897533902471194) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 990900775847247886) (lf 8657838173) (lf 8657838173)) (lf 70927023611969)) (node (node (lf 105014166282395) (lf 123159664394326) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 14899634270) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 9445795899922336022554) (lf 16040960235) (lf 16040960235)) (lf 3326229)) (node (node (lf 15503532199) (lf 7084333445201925619756) (lf 15503532199) (lf 15503532199)) (node (lf 5302181903) (lf 8781442887394336833544) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186161) (lf 114361021104176) (lf 70926084186161) (lf 70926084186161)) (lf 3178845))) (node (node (node (lf 900812294652502148) (lf 783709902542848024) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695672361) (lf 1153057303420731400) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057693) (lf 114358605185036) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492573)) (node (node (lf 50029859676187) (lf 123155772080156) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 1112518861070893088) (lf 16711622809) (lf 16711622809)) (node (lf 123709890896033) (lf 1153042459476590606) (lf 123709890896033) (lf 123709890896033)) (lf 141304359002337)) (node (node (lf 53330676293663) (lf 7822122132363240767512) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 5903588682303826657288) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788193594314358828) (lf 108862389141536) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375401)) (node (node (lf 101716705222793) (lf 8855401021365870575662) (lf 101716705222793) (lf 101716705222793)) (node (lf 184725470445649) (lf 8781641045777941495816) (lf 184725470445649) (lf 184725470445649)) (node (lf 1085498367919390896) (lf 8781713125362212110384) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p32965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12cc424c44910d520ee6f788528e271e7438988628f53020c0408cd3185204b469047138e261c5438386cb1bde214c43c887110ea2124325834b0cce18ac3578839107a20ec41a88310f521a14341857510ae0c8c188884f10c20484183c2a3060d37be3ce8173010605ac25a8def10d6218c1a8871302d221d40658449109537be0b9879d0d56218a6f2c08305820af40b446ab81061aaa3cec1731bca0264369879d1de621e23cec79d10a53796365879d02e6020c4298ef302d6128c43c864b0cce35e41a086af109620e4171883b0f620da26bcc08302e634ae065816919b70af40794cd3823e04846304c6b907620e23cec79d06c205cc0418081028e05140bb47998f320da259ac40710cd1e763ce8b3509e602640bd86d30dca21e443a86531d792cd63ce8b3390a62cc604188491a46052466948498106052c0a88ca48f3b05cc0418ef302d613cc04c86d310f1197e77488b285fb194417e865e8d6311940ab810a860b0504431884b05ee064c0e8c2cd0709063e39f882d0ec20556053810a8133020c040809910a6063c785884f0322051404c8853031e020c785884f032205ac25a886b166a124c4348441088621d475e884a8133020c6958cdb02ae37dc0a48d7902a60554599808118d62cc404c84f51bde049c4278195032e212c43182e306da1ed43d8882b10761e8c41c82b903a2095c42d826704ca165c1ae86b110f1026642480831a56336c0ab8df7029235e40a3808118d60f2c1e38f0b1e1e130c436879d10c205046f78035010e1d243d787cb0132216c775840f0609026604c8de49ccf1a8c24e4de5820a3c12182c4dd1bc9063e041818f060a218c355c351070a0b040b443059e16336c0c78d79109e020c0b584a3166634ac1e583c71e0621e425e834101a605a41ab835b10c2216c182825b041e1aac42b8839065220ec42e87b11ccd063e787818f1e253c5e0858f159cfa1cfa789cb3510da212c228844d10ea21a431c865c9e23034c7864f0f9e16213a786c41508753c2e0418d2b0102048c6354f0986b6099416881689e0f1ef4411874e9e0b08441e04f0382e6020c0138019003e0f1c780816b09760d7c0b48ebf10da06144254f0190a605fc436417b90a605ec425479b90561e6a77fc17f10f93bf60bd81851145221e4618185110d3bee1ad8264984f12540bbc84f02ee214a60bc0830102310c6138157182d3be643188750db221e2145c34f05152326464884e8517076c14582649de3194432f4eed8bc6177c2ec8e409d2b194433048c586ba171a3c6c8c50f191dfe0f882b91d2a1dfa462ceed11891e761ac8ef08e5f1cbc3ce4ef790c61bbc4384d118ca619b4360417782ee218a464c083010234440418081119130be2498144919304a408e812b185d1ece32a87b2904b20ec41248b191921b9437088b09193232437788b49deb1b8443b4ef3810612e40b54ef181060aac33b830c918b22dc37888c490531ed441588289ddf05f444e4eed8dae1b644574eeb8b6e099a774cee911861b944574ee98dc61bc445a416d81960d7c0b4416b82d60b340b64d119a2204bc0928c269dcf06243a08ee5905e1dc2688c083010231040918d109037351c644811f1b191ffe40d87fe9dc7194431d82f30cbd3b861e5814109351ece28c85528f331ecc41a87988f3f19dc36247318e621e7c15c47818f6a20ac3c047f990761fe22aac1e30b66155276fc645056d3b760418081028939be1558e6e856f0aa415b4edb844a089c63348cd9196233436988b29cdf19dc7374da79b4e08a462649b38dd6232a4d8c2290ab615ea134c66d0d85099e13382cb04d126364c689b30ae626c23aec8110eb93b6623681129daf195c067841508713b5632886371d813b3e3288ece867b0cf41b682b91d2a1ec275dc6511d753b4e32a81e10a42154207cc60d0c3e10a2078c0f9058203c2768c6970e421264767c2fd0c72198a51bca13146e1b4c51c49f1827e010c04849e593ca1b644f84ecd8e0e0d4c3624ecb81ee059416b40938102090c02080929d930be43324ec780860e5241fc651107d3b160408043012520fe17e86648f1b233446086df1165082e10582cd0d8d08d611a809284bf192c1a486b104be20fc40d878c9d871adc27b85c9079212f2105c6530872187c36041df83be1552102c205057e082a760c2fd0cc53afe06580c9097e0f2c0154ebd85fe199275dc2ff0cc53ae60f185190aa13ade31b865c9d6b00dc11580891d670a14758c741105e1e42757c08101253ab641687829d571d143c4c8110fc91cae39587889d5317dc207477d8fde1df2753c46f0c513a962f4855f0b1d1e1641787849d47095404f4ea1813e39e673c87849d3f11cc1e74e75806e39d40444e9d8aba093c10a46618c6a198274dc2fb04051ee641687b89d3317542bc4e978ab615e23cbc2b90f2e3a5641d879e9d2707ec03c4e9181c60622747c783105a1cfa746c053013d3a2e2f48e8987d61032743c09f1d0b0ef410a4e838e7e3a06416874a9cff03ac16b4e7d905a1d8273dc7631cf320bc3a64e7790121fbc3a34e7583721d0c3bdc8230ef539ce1f885ca9ce319540ef82d69cdf0d6418641c3837a070c0154e6d85f6033c21d8e6901ea0fb402c80730755064e17b819301e539ae0ef85509cd3033c21c4e6785b20da2732c50f0a89) (ReplayFast.packedGroup 6 0x3e527c8c0551f213e5611480889f270dc4131829a9f23015c16b4f8f8452022a7c6c5590b513e2e59980651f130b9c3bf4f87845202327c2c3f1097d01fe018807e9e33020409f8f189f07110c0324f7d805e3df27c0c0e70fae3dfe032873d8f5e1cf27bec0870e931d243d787d707f13dee01a87cf1ee2021a7bcc0870e8220bc39a807f81ce019203ec07d002e01fa7bbc4fd081d3dd60278b329eab03a4270818c839f013c7ae41c7839e00740e34f2b88d218a2772cf2b07b60f7471b47a785721edc3d34763905e1d8a3bacf550ee91f8677287e08fcb3d543f24f738e6a3dc641787409edf06fc1024f6d81d203c44744f6b80623d727b4c04507293d9e233849a889b11342434f658cea1b12758ceb105113d8e75882869ec314940e54f5f8e8220bc39a8f5d81d201923b0c94f128e1b5c4a547578ec202ec41687568ffb20ac3fe4f5b8cf63d127acc4150c51207640e86088fe7008c0e4476d8fe61db27abc5250af13d5640887389ea7108c2414f5181ca00c405d4f4f89063d3677f87ce900b201441787ce9dbb13940968edc9d933b24044488989ee22223acc82f0eb11cde41187371e713d2e21384251e613d263a28f01031901ae04680e70e861c240354f47808a0e627a2c499084e3d0e2128f329e23195c7884f4181ca02ea21dc4bd0cae034c21d4f3f806a00c45c2475b90461d6a79ec0a702193cee0738f39806201aa79bc1871e6b1d84416876e90d3119c43447778f5e1dda799cf31079d3c3632b8f0c9e63159c2b286289e5f3cb470183e319b93cb61ec83d519c13cae7948e0907c2380a794c3d707aa386a793c2230af53c9627f840a93e302044f849b389f626ca791c6bf09853c8601e80ed03fa01fa78fc4ff1e3b0edc2054f1b8d6e172278cc03b01213c3e40887e51e1d3c4e28188889e1f108c2434f0b80620192784c4f7081d3c163d787489e070eec0aa4f0190221dd23c1c783105a1e3a77fc82f0fc13bf632b843a9def13ac1ff4ef388ce130a777c4670d6e13cc2614eeb89de0ffa774c4e907fd3b760458ec98e921ebc3eb83fe9d7f00bc0444df787fe0a246f7c7950fa937961de88c69af3195c32984c699a7195c32984bc984f0b1c3128550966b05040d24b33805e019a0c7c11f031e22923b3c8110ecd2cc62f785c893671adc26148cf807e01ea344c6890d2a18a2466c05907660eaa465c2650b99231e45b8088918708cc149437386e60e0416b48c1855e0ab401548b79cee15ea45ac1eb036d22ce26e84eb1b151e563f7879491631f5c3f383f7115f0eec24148a9915222bc26984dd1c9522be4548e31099638e2454c4d509d2137c71448a79ce20b5c1d583ad03b20f1c1f6802b083610e2452c0350252021a44ec07900ee0bec079489b807e0e5244ac035011a202673b8578898b1fbc40440f785f603da260c4c5078613022dac3c5079212fa2d6c5b50b5a0f3a449c0d108711e7e32983590f3d1b1632986c4911317b42074887828210a2442c8cd110a22d436688b6910b1b6437288ce910322c445988cb0dd2231a43cc0650e971d2c41687328cbf197c77489b3118121ae16082bd02e121a627a849c90c3012442ec0890e8220bc39a80648f971f2c1e04839811220961fb87a98e921ebc3eb470d8f52225a384c8230e6d1aae43a86e310d919963288ec8860b19443324099860a21dc355832701311aae384809902e62094355870d013205cc38086fd10d12096386830507962174449470d860a21dc384809902e61c34355c6ab10a51ea644a820f11351c2604c817316621c24427817902ea1ea4436884b09e61e7617b8cd28e130264182832710ed1bf61e583c70986218425e4185904a20e20bbc74d02db20bc402409982da05dc04c817301060f2c0b583c7097a034c6f2886d10c60614079884a81330c1443b86fd02ee020c0b9816b096a37940b6879d01321c24424c8751092212a3cec6cb1d2a3be237ecd7902ed19860418f0882ef05b41828173010602040bb879d0cc222d437e889c8cc3026418283cb078e21ac59884c710f21b6432b817b10ea198443b486b9152229c36c88a50ca219840bd479d82ee02640b683cb078e130c59888a3113a1b7c454417782da0f2c1e3886b02e6020c040886902ee13cc0a2416d915e0c140b9879d1de605b443b86ff110905b60b9879d1de60c140b686ff09ee2cc4453416d860a21dc04c86530cc205b477b88748dfb2cc444284f10f520514444416d860a05cc04188810dfa1c0c45a88c302fe221c0b688a6915f1e740b98ef302f6218a440c17311023bcc1828877166a22160b98c270a19220604c84ed1e0622ba330c2ff0cc121ae261886890c3020c1a880d302d120ee41d88af1dfa221241dc83b1dfe220241dc1851ddd1e7678188628e0b0d4c3828384860b0c14436879d10762184425483b90d21e741828173107521a60b9808302d62cca430c173010605f4429835102d2034c223886a90770bdc41d80f290bb12743d4483b804e006400f83c7019e3afa3cec30502e621b44318f01030a37944258713819603ca182c3050f3a218a182c83b0e261e740b988611bde0c1476e884e860b0c14427831f0926217405b88689bdf05d442548618e2605cc4308cd3870a0b340794305860a213a430c71301320be417b883b166221d442586cd10f2)) (q (ReplayFast.packedGroup 6 0x3d72850c4cf09013a1e12681a91d0d427e01d80908e531cac39440b58352087c0db80b50e4d42761218041011d426e2af8fa0a13308f404a475d8eba1d1284bc22b011142560ab882c8d7f0f8c0ab80a083ef1afc0fb50938a021272848c563211f1584314508d814e048c358508b8bea1a5c2c85089874209242a185c6a10f0934746874d1ee208847e850858f7a1f8a841c42d073d42061128fe58aba06a47f2507f9e5618a42b183cea0fb0b34134507b8aba1e9283cc1e700cd41761f1905ca0ef00a40e450758a7a3da2839c3a11e0e3a32838c22b03d641be75f8f73166541b67b8906b84420222834c2210119419e1128ebea0cb11d4314505f809200bc1f2905e82ab048c0aa5063809e3de6017812f1ef13dfe7bf87c0a0c33dcc04350358abe08dc81a505f84b63ed40738878a0bb055c04e505b844a3afc39f90599d023ee282bce6d0e7d3e6e022853d1f3541563f584aaa0a710b44a850519ee20232811c03f20453b0e34b858c914f1d1c39f872b1d023b0a417c3b30a7a226a35fc5eb07de157c02c803f0766408c1c98079075203b40758ed7114e1afc13185c883ef016401f83b32046226c1c980790a6607dc2a8882ea09f39943a68f7101154126391904880d307ac0738068a09b08f4762504b8cf61632824c73f0119411e022853d07314116390871f0cda1b22821c3590cee1b22820c5190aa140fe7428fb49f730f947dc47ff878a163a15cc7ff057140f61028914a0771d0c3848f3aa073105421c50378abe40d62f5858ea06700ec7574fe987ca3fa2818cfcf0fbd40be22e84829cff03b473f500b88ba402a816cf05010d20be41783aca05712ac3f687bea05314e42c9863f073121063b688410c95409e2c9849707314096005809aa0470ecc810c05900ed407e35b84bca03b029c092810aa0373a0404e50198ece1d4404e50178e9a027280ac67b0af9404e0518e790429404609f8094a01f19fc2ef857ea01b06a410a500b8996120a804c3f11d3d036e06d8062a00f0e4c802c6430a81400e02c802aa0030f2440e4fff8cfe177c2bd4ffd84463f0e1268fc30e9a027a7e1c7850ab609347e187a49ff7156c0d4872d8e5a1f2a7fcc7330f720e7a7fbc24d1d42085a7facfef04293fce3ef84829fe33e4403a4fef8f161f2a7f6c04301213fae10e8ec49fd301247514fe78706068a7f2c25b04290e8e2e684c10a8610ac1d14fe3849a026a7f0c3830bde0a6a421c7ad10853f7e2a485229fbb0efc2424fdb8a6e14fc3144fd988e620727ebc6b70e391ae635c8fd581d607fa7e9c03f1f5301647d44fcf9cfa118c7e7810a9fa304bc0454fcf80221e8a7e6c42309113cf62318f3c9f9300f47e44fcb809201927e4c1fb00e90dfe1b8837e9f8f00bc0434fc5885a3bba7e1c01304293f06024809c9f7f08bc75f4fbd845e3ec27ddc3ef07513ee60248fb784b6027a7dac049013d3ece3a68f711f6300d40444faf8112000404f4f8b849a028210bc55b049a085a794c2551d193c8e0ab86b11e2f002404e4f138ab209542d441ff83ee07fc16b4eef80a60e7a772c0490e7e3a0404f4ecb808a0722761c09f00160852736ce811ccb093474649b388560e7a444ce81108f0124422c24d013d20d60178f8a9067032c765482f882a39b2416c0351e2d20ae1e983f890470fc4761482187d63c4a40fc3f1111120761f889b290230fc479146af843e3b6a105c653041508d604082348cb7193473245478c9a151a2a2c64d0a891926324865a8c97192c35746ad8c961ab21d1c38707450e761c3839c87430e1c1d042b385420aca1cfc387073d1f1677283d31e511ede1f88eee8f5b1edc3d647af90561f123d0c82b0f411cb63d7872c8f171ebc3c547698f5e1da23afc7af0ebd1d563d787548f4b20bc3d24015905e00523bcc82f0ef1203641a881c8fef20d441947ef906a1fda3f4c7ef108d104e40884128fbb204442247db90221f72393c8230e4d1f6641187da8f7b208c3de47a3905a1e8a391c82d0e451f26416880c8f8f20b43f44609904218223e2c81f0c11104e3ec841287831f241e047c38f8e0f023d2c7c507811e8e3e183c085731e9415c47a18f460ae2392c7a10571005639280148e5b1cb400a47298e520052393c72700291c8e39180149db3020c0b54e8d87be3a32388c7110cc9224e20d889284d3194c13445558caa1552766c6531d993b060418ed89d7b194475e4eb78ca23ada75cc6511d8139ae32a8eb883bf19540ef411581060452088c0830221045e04181168233020c08c46c18ca61b02186c2ab06191b2632986c88d87194c36141138106044a04ac0810129023e040808e8cc71944331465d8ca21972363c6530d8d02c615780b08aa719542a9454f8caa153a734c6551cd5154632a855083630ab40d8409181020242613c6571cd110de32b84368873195c21c443d8cae10f230dc61b184d3eb620f849a8fdb20443f64f178246029c78b808c9f57016401e81fb1f530ecc03c4fa781ce3e96017804900ca1d0439a4fa3808a109c29f83989f430fbc1e74f2b88d63caa7cfc0ed03fe01d27cec42d07820e7c3e2882f0f75204e3f788129f370ee41ca4f998ab608a444a4f978d5216a23a0c82f0e810dfe1bf8f90818b014c1c387350e9a1eec0328067013a027c1cf80c5068e074c7c547418e82) (ReplayFast.packedGroup 6 0xf5426983f6a4870aac1549242a497050419a4171819605c2064c0cd019200aa924c3d9013d491e1ec8879809221e404f524582821a6c250524382820df434d8332a4831f341fc4f239cfa3a041f18f22a43b1d9c3e950518bce46f235fc6bf243a1d340019050a47f01240298b84a47b014c8df523b81a200aa91cc549075d286e32382b69433199c8e286850fef1fdc41e49a99432286c4d284451351286e22484471439286650c89a308a2286a91bc3d9014148d6269923387aa0ff24c8c3d907f1263e4ca89910ae2263a41bc3c90bce163216fc62f05bd1cbe3978836a4630f241e1922f8caa194c2e1522d80a601245e9522b806648a60248066a44f016c1d55225809246fa911c5e1237d48861e582c9243f017c460521d8d7e486e73d86b0a4333e4403d521787d617b4204521588464812909c55907ae1e8a908c5e107f5483e2b687a2a037012480d873e96631adc598520d845e17542bd520b828e12fa904c12f18ad481e09384630215481609791d324073aac24152018f9e0fe28ffc7cf23e947f622e83d50f4947ee7da8ccca3f3014c1d051dfa3be3afa8fbc4eb1ad147d626e83f6a04b088c12682870f221e3c3c28e81204a44ca87dc11d21f547ce08f822f0115476e7b88e8123b6021a8f8c07700f2076c74d511580764452256c6a9095947be0a191ed8472025245bc8b7011947ae1bc8298a3d304d476051e788e6058425f501d88c640728f2c4232015478e1da840aa3c31ea41fd51df805e01247da809d166601941a380c304e2074c41a51dd8e8e1d4c04491db800202728ecc55b0431475e3e791d59ee2474e01a812f010d4746027839e8f0311cc08a436d8f020db21a4c3490d59473e00b80230399473609f849aa3973b5476783969d731c7c38e86351d71472627f840ea38f19ac18351c58cce1ab28e1cd991b3a19fc6c651c18bc220aa8dfc3d907f245f404f51bd8abe1642336c66d0d8946ee23391b987e20f3a8dbc03704620222739c6b71ce546d61af86c8a367138c2eb83f4a36319ec24c51af878a16d425e835f0d8546b609a91ab88da126a8d4c4f3203d429685287cea34f13ac8ce8f5ca34b3c1445851a3805e46860968086a30300bc8c0519f87a613ac0e7919da2e60fda8cdc30308da045a8ccc4630fc6120a8cbc70900fd4656027807ea03f0fc480f5193a0361cca8c8c7851ee2156c11487a501160224080800504310f061e0908f8f121202337c5950b1e19bc847518f846e0a72824c2250352412287cc0350246029c043873f0e861ee43ad90f8a31b04d48c650f9873e43e422380baa203402c22e9100a31b05840d0518b828e1eda8c0c0891ee246043e783f6a31312648c3c5630ac2109c8c2c4250c514606027873f0e861ee43849180a30706a400a4f8180623e028c0c065088e0e7a8bfc383053945f63aa87d6a2f7051c2615179814e118c7fd5017814e405a8bbc4e507ed45d63e683f4a2e71cf43eb5171814a0052830c02f20c145be34b8498a1ab14f486a516d835206e28b5c7bd0fa13d367a68488a2d300bc2bc8e770111459e41591658f5202228b1c4630f49428e01890a2a2c33a043c7515f8a3a146401583ad07560fb4449515d89e612728adc00b226545661f68ed6a2af0fb41d551559d0245028a9c47302dd454611183df1fed1f2e3aa87caa29f0e4c1d48425087145361dc8ec6a29710b425551498a4a3b1a14bc1e7052d41ee1ee907aa28f1464314514588e211bc88351438ab61e8a8a0c05307be02723e1c7bd0f8544fe0b68770a27b1d5485b50f381d243ca89dc55b0f4944e6255842b075144de1f78f32a26b095405051338ab6088c10a5131849a44be2ad8214a25b00ec88c4ea387ca3a8a895c67f09ce1222894ce81224d0b7e16f8648a24f096c7465123a24602ea892c49d093618fc3378628a247002403250d7814e435a890c67706b21b0a88fcfc121461d3a88ec46d02de0d5c08b511b84b63a847f251198272024288bc7f70d05445611e8eaea2271f6c3df5111882a10a2887c0f90ad1443612d9012a217054426890c4a21311dc23a91078a6614e431451058856440e35b84c6a2031e241e050ffa05e42dc3aa87e6a1fb3f9473c8e8ca1f700c40248f5d0e6a1ccc3b18e81217541563b19054a1f310fc1cf50f782923f0287ac0e3006221e2879c049218d43c609c8feca1df1ef43b25017870e014c0a48015202d08d602182349ceb079c2928e74a1db034c21e4e998ab23a627f9ce7d1fe543ae31e8540a1d30f843d150e78ebe1f9a872c4430311438e20d8efca05f134481750e1a1ba073a7fcc1cf009e0f6c2168ff8a1bf119c24c50dd8e6a3dc47e350db805e429c0e747ad829611940c74609860e1eb430450d9835a0b5a86bc14b08ca042a830c12920c23d7286ac237038d434e84883cea1a3118c0a4810b1e6b3cd40c44f5f80923d7a80cc4630292406408550cf8046072a866cf312011432e0528f4188463d02864c1470139431e0a884d7218b42dc861c1891e021d42860c7331d0242da85fc03d00ed42de1f190b6a17b03c446850bb82923c0c04e50b9814e02ea85bc151013942d607888e0a167014c1ef8149023e42c604e8e83010d42be0528118a15b096c05050ab8abe40260419008a06b14f481a50a981d23f2a853c735214b3dc445250a38e12))) (q (q (ReplayFast.packedGroup 6 0x23142e1533f807a4cfa9d9c3e7076a3c929d8c5191cd14ebe23384f509354eb627183faa7570ecc44d53a9876e226a9d3c4fd081122d615282a111694e962359106a74711b409d849ea74304cc184815f02213f569d080771faa01e29d0c05700aa39fc0ff807ca73f0584239939d8266044a9cdc2451d5d4e6622e9204a72f1f9c78291d2a72b10b44e8539380121dc43ac80baa723135c21683db09554e3e278840e9d2700f4749538d8bc24e2e11792eb0f524c329c4c7cf270f0f648fa538589d64b7a0dcc07903ce06e29c1c3e707514876932921d21ad4e062868952a52b00ec02c83e7076a4a529bfc3ed079d456e3e68e810f9e1e14126915b10893e0e7c1839ea6fb44ec3e7537b87aa13341fb526587aa49929bcc049216d4dde22e8484a18343047ae50d7823a435a9bac2430b251d7e458873d0ebe448a85cc11d2171257e472844912bd4dce31c865ca6e34ccc3994f33884a122c799536f87ae174c1fc536d845246061e991808e830f5c1fc87410f9d0a5e1248296a6d717c47445369809e420a8cbd1970e854d9e8b98f3aa34b13748e9812f084646928ffcf7123fd4d961d883e7081944e61f19138a6c717dc2065361807e0ecc1c9535f83d6087c02480331d0e019a967c15107c6134422e92cea6bb046c885535b805e42a29acc3d922ed4d5e1f1809c9d0f1ccc74087350f0a3a1a742c24d1d0a21129aac3e9081d4d4e09490f2a6a313fc208534f80924bd4751534d882a10da9a5c3b708194b962f883b71d114316115808c9087054486246ad87d24b922e5c8430d5917162e583c50b89420e1ed9082a693033c07953478d8e1e7c1a983348d0b19a43424c2f8106020461742e98c5a0ba4324534586aa09929a1c227188d4d060a0932ea67f07ec0e4533d8c6a197299dc083010232c40918c248ccf0d74363464b8da6199c325533986aa0c3299bc02700323b8c41f81caa66b0f6480dd01b1f8d45e601c9178a5a7048404d52c187ca4b4a0cfc4f5033d3c5623192c11e2a022a997c69b09394376168826ca07f19ac3254645805e012486e806683830bbc32281c1056d20ee31d933482174cbc085436d8e7e3a043a3872b207d0b860b98ed9107507c6170836d03e14cd61798662a6670f7c84453318be24722997c3bb01394cb62fa86990b214cae1128838a65320142bd53278d461642992c00d013d4c8e1e584f51ccf0504733504f8442413a990c4eb263f176c1ff531d8252022a98dc13902d54c6631c8ebaa62f078c13546bb8d7605942615315859a10e2989cebd107e01f2967d2cf09554c463aa87f0a61f3bbc3e6514b88ba452a986c12d01154c2e01e82b503fa0712984c28505c20a1a983c03520d54c160a192e6a4df13741fd452b8a5649bc324530383523a7284bc037212d41b683687cea60322243e652ff81123dc43e7926ca5f31a84314527b88ce0fa497c428983d608ac144404b809649ea97ec04b00c54bee75d81a4a5f313c426152f19fd2095497852f780924bd68cb874ea4b70f8c92d52f3908a4bc68b08284a5cf010497352ef9e6246ea976c74d0ec64072975c4e507f54ba6020823f1d5d4b9e11f808e9d2304ac74852e589f2102a971c24d05094b8627592daa5bf03940c452d3a5a6027a96ec4eb07e9447e024911ea5b742941ff414d80a2053404e5193a326019296cc14701b2067a96bc0491ed53c2e0248f0aa5ab1b7c50447f3802e1fca969c753102616a240ac0231da60eaa3c5c78b10294b461f383b500b20eaa2a7c5190a9d4b3e3f8875501393a3e11290811d1e3f42966c7cf1ee24b22965c3d900920fe48b98066a147428c3e852c9844a02227dbc7331d023eda963ceb301152cd61bc8b34a58b04f411c808e813705240c587710ede1d8c74080a101360eec004810a82bb02ac0ae8112a58704f404752c1824e042a95fc4851d56022a95ec1fb053914ee29d85350c514aee8f091d2a573133491952b786fa0de430152b585e203d22a3c1d50a1e151a959c3d70ba60fea777c3df1ddd4ac627580e923394abe1eb83f8a55b157c8dd8f65079d42260298e810f72422404f52ab848a025289ecfc500a644f43e052a988c6048408552a7844617842ad83fb100a15e2952c4e907ed482e1d88390a27311743e38e8109a242dc0a8804722713bbe3dc8e8100a63bbc04e842b24150e8602783a0a54713c420552a1845e022293cc36724f14a7e7958498a53b0ef41188578a53708bc6f250e1805e04b4870529981d2238294bc3b107254a5603b83a92527033c44e5291890a40b681687e6a51f02bc20e528d89ee17cc204528b8c7e10a2944c4eb01d249cc1ff52878d321652942c37503f20a728b7c46709e645ba901d20301154a0e017919ca50300d404387a9105546ae09c91aaa4ff012483043fd89d20ff293ec043073149ee0268730a4f313b40c64825904a021a93bc5e307fd49d6024807ea4e745cc79c5271819e3bf2937c7ef104d240e48188fb088223f28cec04907b24674032526d87ae176c1fc526b80922176017885ca4d30f4c933c4eb07ed499626d83f6a19f433c03a5263807e0e62930c42b24bf0f7c777525d87b20fda39bc7370e85496e0ab8fc0a4b3124431f86a4a4af0d7c36352558286023a8abcefd22ae10e2929c073077149467ed8f46a49f01248c98066a49b) (ReplayFast.packedGroup 6 0x1a3c97c5415827650526d8c2291b6153de8f08088a9eb0bdc07954f390d6066aa78caeb025a2c2aa50d4ed20ed3f260fd87f3038e3f2415894a0a9df032c07a5497838e41dca4b54ed83f207cc16b52a982be0c24a064f1782923c5c95454eba92635429c1c059076a4e0aa74c14106f208ec351833927f607049e554e5857e5392a73c1490141524e1f484f12925539615e826c83a701247da809d03a60d1c3984bc189d613a45e053c7829632a2559c4f1278d289e21684d50d52289a558cab1156618a2a71c23b250d53861e4849ea9bf0f5c68254dd8f9e499aa6dcf5f010d533e1ec94cea9b30f8c8c94f6789e23d9aa6bc11f277a021aa6ac2251b8136c61128db09ad708946b5418182f206048c954d39322173ca6754d18d46164aa67d229052e3ed2256c3e508ca055c25654cd82a24502a20c54328810d5e08b811306ae05ba844c3df07e24222a62c26129894ef67b893bca9030deca4054cb86f60a72a64c2a9055a0712a63c1472281531613182d68b3f3a342cf91f8a98704a40464e959d2a3bc431c849ea9831cf47e5417d81123dc43e7873f1d020f644308fc102fa4972a5fc233027641dc76054bd84524392a5dc37b052905d61ec87cf0f9a1f447b88e810e123f1c7e081751f9552e61bd8298a96f177477554b59ee21f3c9f052f5a5ea3ed2a59c6a70ec21b6436f8964a94f174ca5354b188b60462a57c141293d4fb611993eca95b1f549b748c386f2230aa1bc67f286d52ae12488a6a953051c3c054a78ba238faa52c789090d528e02c83ac94db29c453682d6a9430364060549f89fe12728c9c0492325527632985c4a937048c654533187d64cc2a4cc4e32809525e18b8116a92b0f644c8917d0141524e2338eeea9231774a43548f89d217741fa54378ba250da41ac3791069523632886530e3d522e8a08daea913230473f548787b2459212ec3e500921cfc3a18e810e12027404f825d00c9032e0d280cb034152162fc9476a907439468454818d361c72a3fc67b0d4e1c72a3ec5590ba615e2a3dc25b114f229c0445479a0ca0462a3bc5030821516604487470e7e1cac7409458a8eb1d3c3de8822a8b3516404f54739cfe3fc241ac23305390976061834704ba20d2a38c2bf01e951be27e9216a8db11b409d849c9f07013c7c150df89e2437aa35c123010d4f862ee8ee8a1cb174c9f0473783d61cdc84b45a58a8e0d042d2443f887e4392a34c11f03114dde26893769de713d4779540d826a503245bc12f0cfe22daa33c5d51c795026a048746a8cb0d9c0c653bf8bbe4efaa31c2b505ad51862368118a41f483c2424eb39d664a82a2fc141094151761158db0a8b7048c6ab52c380824b0aa2cc00b225d515e07381250175515627a84671021514e07a81a2a8a3174c1eb9174a89f4df495c5083a46a45ac84152c3847e4b0a7fac24f0aba06a47fa544d8e0209a2a25c5df1e4d512618482d69e6f052c79b90d6a88f15641ee87a2a88b15641ee87a48f273c043c9544386a61b1aa20c2490b8950fe2a683ae8df30d9c33f86f8a87b435c68d543b835e148a793c55b1e4d50e626e83fea2bb119c8ae54378ab215eaa1ac6bd0cf150ce0238f6aa72311749c8543188c6484aa17cead226550b635b84f30e3d50ae055802aa8530aa415681ca9bcf13946f3542780064aa26f7c3f91bde0a12a12c2d1057e03ca4eac1fd03ea0b5a13ec27d04e62752a11c55b044e4032a04c813281150862e98dfaa83f17746fe541d8bb63972a0dc4db116550262ae9408a83300a40e25417845a13142ad94171d2f088c74b54178e561df48b682792019120e23184828fc306343f08488890704842415415819602ac760541388c64bac90987cc8eaf038c86b811d014e1d5a255c14b08ca12aaa08c16d0f21503e09c940d88da0452a05d125079d502612785a6a0ef006c83b540785520ab40e65079808e41e43f9540588c6049c242540386f20ce2a00c3c90b214ffe1eb85d707f94ff6231845d17514fee11d86a30b2945968b283f8a7f304bc6c653f78caa0eba9fac23b264d4fce096902ea7e316341e48498a7df08946b450e988ba157487453ed83f24f7a9f5c2a905560cda9f4c2af0556045a832c47720c948ce26d9232a7cf0f242c953e58f9e4ae29f1d1e1010d4f8604483d70e914f7e15a81c6a7bb0f142c953db866204cc18653d98a1612729ebc6990cd94f56351814110d13e5e1f08f96a68f1aa44b7515f8c2e457a824c0372091405e1ef9016a177047485d501982424062868c12121a13fde1118ff69d0f087c74353379a224d1a7d7c3d91f5d3c560938f14a27b0f7c89e522187a645da84ac465212945460299150a3670f5c8d94f138baa3c4a45ac03311693f1675b93368d7713ec35d482387be3f12209c2c724410e261c48412842f088c10b464b8bda208a1a0c3410c9547e61ef91f8a07f0d1481f51e387ce478a946c3e9251948e61f79238a7a718e433152458a0249128e3c345238d3f660b08fd89e7b049479e53d180860e4a50dc2f114354f3e0678f0c9127195c44953cd878a16424bac6a9129f25cc4a786e512e94f2e1bc829ca79301641da8e92a78f0fa475453c587d213e475453c387ce0ed420653c188da04d424e53bf86ce0a1a9dec7cf277713ac92e53b98d464e8a9dbc45d09554ed60a38118918b)) (q (ReplayFast.packedGroup 6 0x299453948a3920a02849de88a30116046c8a94a6587b20aac15791530236022c39f87451ee23a043c487cf013a42dc0a3889902322a0caa9490581420874482822914e65414a80490587b200bc0ba94d307ee06047e340978142025c48290f51491241604b80a107b2454c08d88a50e7e1d147b88e811e021e243e78905045205f4532800d150a051c9c24a8585560abc44c811914ba2a0e22d84e5241e4baa532c2ab055e29920bec02f02f924165398049266a42dc0a38904812f028404b873f1146020c8a9811b010e022c0168037043a400ca828b0291472b948db8ad30466541244cc2ab055e518204bce8107b20aac1578097013a42dc0a388a315c6016444c490585560abc572953f16c5025e023809711322b9204bc04700163ab405082c505921fc40418169045244bc04b88529133020c3f840a19132228405048a395b254fc59f48a1807608e475740a191463a0445080a107b2241452e804915ce3f02482c8991fda04dc0508a490092428c9ac48a391421f349ac8b5491432264050954715c5226605083d915065554041915302362b743b7938481430f64050952b15261c365a887cd26b115b601d9002847b3bfc1ec84e50242118c97587a50ada1212050d1ef0141062e0d48039202d04263a88f01016f04749c240a1953a047405082c5059203ec0b4814911e1028616282c901f605a40a482bb016e0284aa68a40816f0aec16482a9113213ac4518c2f114203cc05b887c814302841198a89035200e480b8a8d00b21fc2050c1492a0a2a24113890481372bdc59182c505920aac154823d150a03ec0b480a115020f640a4810904761a8c19b833102360d841bd8aa109de026c0c582490ede1c3456ece812a8104260a480fb152604840a288f081432b74050811f1616291c0848fc69617047ca9a8aad006e021c084cf710f9e13ac1fb83ff07ae173c565855f27e9028608f82c5059203ec0b480a1043a4ef404540a182920f6408f88a50e7e3a0473e80a1013a0024084820f12092b7656e83d91616535a5a8ce811cfa3c5a585c001000600b401b9019161608dc87b4add957a139455e80fb114a05143a28789280a19ec11d93ea950b08f45918af7150a4fa4aaa88a51ee21f3c5a88add26b22a925a8c8a51ee21f3c3a287890252051c15582af023211cc11d8b51157a2afc9bb954525712d4622d812907b205445a884e52a4e55142425555828e0aac1578a811506054408c847315294fa69f48a8115062a4c1ec80832a8204acaaa55458cf6173ca0055419f82027452080470fe14fa60949544a2a70b1416482ab055e04448a993e8950b2bdc11e82c505920aac1578a85010654dc236811b0232051c0b790ab2a822a04aa2c8a52a8a1d12aa0c3d92a822a7c12d80a12aab1d44aa2cf01270955061ec88a5266a1cfc74080a1013a011c3f8825b14f12a1616382c505760b245429433154954d611b9504a8674ef44525155a2aa1cfa87bc2ad055214f40e650f5805e4ac211ecaf7047a2c8a573d0b7028e554a11ec23d15bf0f64561423d808602044608047047a025488a82ab055e2b7c5238ae7149204e452e93590f9a3a04532d0b7013a55045324ae7948e010c04088c1008e052404e8e810f9a4d64a9a8a5c95bf010c04088c1008e2b7caa2953515792b7e16382c9222a010c04088c100be011c11e809521ea3f0487b90b7013e051ca1987090fa24d64aa9813915be119c12d909b15cd554e15582af15ba54fc5a8543380860204a1950f580860204460804721e9534e01783d90e7e1d0c7b88e810e121f3ca69550583f65412aa8c3f722d64da2aa7c3b911c1553607780e311a5552e9bd87cf1dfe5522a19d4331181552609591e4904b00d44125003855a0abc8015547827254daaa2d0a322ed550e01892b0aa83051ca9fc473023154f609d9536aa773e041fb46858c621a12047c245011d54e60539018aa6f11b49f4553582861a8c12293eaaa67003490950158a4a405424c55318ede0622a97c53f1d753eb633d88c6896b119c21584b51f5a114a3e4d039093d147e28f85508b47168c3e487dea1cb41dc0894eab9d5612222a7c02f21c9077e0ef854f1da60722a96c23121c91cb605384630e594f968fe93e4aa5708e4762517589ca45d2a94c41f27a146c67d180450732149429b85771e5646c2a93c4e5257554962e98c08aa470e6c7cd55218cf612229f8ceff091146ce34b93f0900b46cc4029436a74b11a49d2551f80fe45cc9b75049814e4122a8ed0a5177d42be1818147215d546e27785d707fd1f0e1c3845d0f864da2a8cc239026e0252a8bc42311c554563c28005225d3d867b0912ea59b4244a685055806e4b3492644ab8956435a0aac46520aa0552934c8a51ee21f3c9345513914a3dc43e79264aa2304bc7e89507aa0e1d123f8c03f11811da628389528b330e742cc92348c1b146c2b4860d0a8112ae25587690fe1543e8528d68a9bb5374044508b878a422aa86c0cf0879542e1eb90a4a9bb3dc4a6e50a5a14a499aa84c80528f9541e3c491e4950b2a1454182d6aa0b00f4a6443f589de0fd22c2c585079d522608d91e480e301c4a445503870614040d24f61834e3d82a80c225162d53fe57e8aff05ad53ee11d94faa97308ec2fa94b8a9fb089458854fb8bea532aa36c6a328d953e634d946ca5f3) (q (ReplayFast.packedGroup 6 0x4dec5af82af15c6049c119808b2a0a07143a18a6d03ce1c2401a92289593490c04b4abf80de025c1188037157e173c2ee85d315860f6404487470e7e3dc439587cf16ea2dc42ad942304922b249218b549593025c9bd8b5f055e0fc435b8ae30b92049c7e783c9028e207255fc03700de08c4a438ac2957b49b42ed87cf22ca1e14552c0051d3925161ec8fb4855f11cc15582af12892a0e1f88f1a94bb1a8ca2f4a4f8faa4aba51ed17d224d274e09e92aa925f08845914817962242045b847f7826a54da14fc55f2375081e93687cf0f0a087c7f2420185560aa41bc8233065d07b612681d38062039c923417f8262427a037cb6b02fe2b0c0378201209a09bc41887f7006606cc02483d9053e2a64a7e8a3d011206a41b6825b0e7e1d0c7b88e810e121f3c04e8b3303da21848b280c303a6205c95285e484031fdc0d9883100920f6416382bb0402274c103892f1d7e1cfc74088451645081e16382c504ca2a2c126820693a70b1c15d87f703660804162826510622c8c10f824d03d609144e947f796220a7616382bb21ee1fdc11b820880df2b0c0bf829d058e0b14588953520ea1fdc1328b2300de093442d87f0853b2b0c0bf809703664e6c54c8037149e53f40d480890e8e1cac8408b710abe17ac1bc823b053a39d42c74a4f96460b1c15d81b304062b0c0bf90970e7e3a047328fa916852926136829292870894a43492f843a43dc34247f7855a0aa429e81ca831710a493e417f812e0aac154802d008600fc022817f15022b24556822501121d143c4818b04760de43fb8331065e2af433d869902662b3ca4c8aa483172ab45238a8103162aba103c1eb122d05fe5248b6b008a00fc0bf8249049a096c1034213847647aa103cb23058e0aec103809704760de414a85eb16e105fe0bf83d9008a00fc01682c7058a0aec16482ab12861a14132892f0112229c109836d14d9250e01f855f07b200b404b82ab055217ac11d837927ea46f4197867b0236021c39f87451d021e247da8a5d09ba3f320bfc3d9008a00fc0168097058e0aec15582a9040e05fc11d8379065e046c04387470e7e1cac7408fb51286293a0bfc2c5058e09b40168685122e229c2ae817f165929261ec8045007e010c04b8a9d1482012497a82bb058e092412d824d153e2a2c2f5823b06f2081c14a494582c204624a1ca47210229e2418c2bb058e0b141648a6c8fef0aac15486a302820cda39bc78305091a161108225160106d626693988317039c39b417f808a292204bc18b012e05fc0da824d150106d60da80970d0a2a9c564822f0fee1f3c7b8808b23e6046c8a98aa48fef025c0da86851592178477b8aa68d0b025c126817e86931f3c3e68f711d023eba0c1ca81029255520bfc1b50316025c0bf822304422a720bfc097036a05fc2f08b6a82ff025c13782c7058a099449d83490f2a1f5441886cb07fe251404b826f12420aac49782a9125a0aec27284db02fe24c41928705127e250434287f7207d05fe4a2878f1d021e447b8818b030605fc0459237150120c61a489450f223dc404b826f058e0b1413282bb070a24c44a18830928b1e3c74087911ee2062c5438faf154d250e0c5809706ce060c0458aa0906306d404b894306ce2bf44188aa6928706d404b8b79159e20c61ec915b07f50d2604b8287036a062c04b8af716d62a64561855b07b2229c8ad800500020fec0bf9012836b025c1548ae515ce2c2c1a488310e8e1e544a18285127624844968589048224dc0da8b109287093c565483195d62b9457b809704de022c84b8b030236047ca9e8a8304822b4a1a4c0970ad62b9c5858adf0d961a642f38ae90b2e2bac5728af705560aa44958945128624ec4b682410cd218c45568683212e20c47b88c6b0f9e0d24919896f0d6e2afa574c24d12752b7e5758ae515ee025c13782c505760aac154838515be1a8ca9e83330236022c39f8e8116322ba456783d9049a539a58ccae515d6022c7b887cf16163bac57b4adf95ee2c2c5818f710f9e2b7c1fd92eb09de2d72585c0970bc62dd404b8aeb15ca2bdc16282c9161654f458c81690f6e2b0c5718b5f049a047c35f4b47823e413a58cc0970bb62dc2585c0970bb62dc42e78ae70abe2c2c1e883d50b921adc5af4b0b96063dc43e78af722ee2d52581caeb15ca025c137808b212e046ca78824115052bae0c58a9895cf025c13782c7058a0992141d16105052b2e1268aca95cb062c04b8ae7043e2b945444ae78442025a572c045048243da56ec03b27352a0e16282bb05560aa419783370d320e12525c3d922b647020c5d2e9012e09bc16382c50592099456e816903162bac5568ad3049a0524483418b94962b742b68ec5048a2bdc5418b471592062c5724add826e454a549ce7928452a0e04b85e10142011c5418ac29497292c5494ad982863fb2549c2c9057603bc04b8aeb149e038c13782c7058a2ab41328a85849a2362525c2bb058e025c1378201058a2a1452581eb04ca24145534a8585920aec0778097058e09bc10082c514da07ac07488d4950709348df4a65849a24c2524ca7903d62c62482c24d122d228e126923c81371ca48ec409796462bdc04d80968adb02042b64097812e2b0a050c0810086230204bc3d90142025c0a4811f27761f3c8ed87cc812f028404b838700a62414451817d1492) (ReplayFast.packedGroup 6 0xe1c1f884e70e7e3dc43e783f70992156c3d1845b0add138e0868dc70452022c39f87431ee21c243e784e31b5e103c6db847307e2139c1fb84c90adf3bbc666440f83de36941f885f125ca103c5e584f9005e073c6b444e39b8e07bc6d284e31b6e14462f8936489c7139c1fc83f70bba372c7ec91f6821b07bc6d2855f0bd6043411d8590821b07bc6d2823b0cf6138c0f78da50bd6157c1f88b151622215c47a892b079e402414f8f1b1a3636fc6e5810d064e1bcc49144e383de36942f5855f07e208748de867b0d32372c3518dbf2012346c08684c909c63aa46db41ef87e22c5458885851b7e21b47eb8c57025e213c0f785111a36118c2b7855f079e4514319808b043a164c78d867b1f6a372a319c55f0e8a3dc43c487cf090e3ebc825456f8b0a36fc2888d1b08c621b43308d691fae315c09781ef11f621442738dc7045e022c901873f0e8a13243d18789090e19ec2b7867f1202372c32186b706fa06942bfcebb0e3514462c28dbf1fae315c097886d04de14420f7c5851b7e3f5c62b812f1fae315c436826f03de346c288d0090abe091c11088f483df21b4427841f0b0a36fc7eb8c5707e207bc39f808b15ca08bc0168dc70732157c56f83ce83df16146df846310da21444278fd718ae19846b483f109ce2c545888e7d0f46155c1e781ef0a4a45146e3822f01161d1c262900f1b96208427d8db711fe178423e857e83df107c1378b0f1626240493186330a222f2c102852f11e63cf480e87f5199a07bc0f4834302a61cc27ebcfed10db19846b4886d027a315a7dac4df02193ea627d8fd695bf2c54588914490db16146df808510da116c1e4811b04de2c54588822101161cfc7b887cf15be3ea41968faf228a16327d7c4e70b9e17a42f38db7275a372a7d4c86d0b0a36fc2738b1516223c6c6e58fa90b9e17a49d68db69f532c4458a83c9228a163a78dc46f08e20f241f886b70bce41442c785c30d22451a56fc4e71b8e091c2ad88590f4521b61f886611ad216146df811b15be04f462b822110da022c6db8747103e103c2628dcb0b9e17a46e3867f136121b62c28dbf07e219846b4826f09ce0214110808b0e7e3a0443684e31b9620740a38f8b199921b64368927079e157c1234adf8cc235a408d84e7099213ec27c8dcb1b6e178c1fd87cf1ee204f462b8221011516163308d6915be119c1f884e71e3604fc78c901110d233345e5867b0b0a09340248dc7013e1a6c3a68dcb02da512a78dcc57044219846b48adf09ea119c13783f1162a2c440a0886909361a8c34d8dc7048e372c2ef892b079e16b42b29125082a12f256fc26f0102315c11088572646091a37cd15b07f1198637c84e70cc236fc78d881f076e372c5e580e9199a2b7c68d90090aae157c77b8dc69e3719846df86f909ce36dc8bb87cd1d023c6c1d98daf1cca333278dc4e71b6e45dc3eb87770fa21c243e68e810f9e3dc42728bcb234603a462b8f391fda046c0c6827723f519863308ccc8fbb13b449a46618cc246ec2b2829f1b8e139c3ee88451cca01246d78e9d17951f7612682230e9a1d4c3c2879522664efc0058dcb103e488c6db466182e609bc0418ccd1a3609340a4885b0cc2214a37cc7dd1b7e1be4433829e8df31f746df86f91b6e2c545888dc70bc23c6c3e78f711f52315c04093d11e973d2c8dd4fa9845e4c7278dcdb709ce4b723eec6f91b6e139c3ee8c571e364e346e34f1b8fba315c37c8db709ce3c6c6e585e325d61f3c7b88aac9e37157c27385e70d32164410e930d0e7e40247408e7d1a363c5c66647dd8df236dc272847b02e61f7478d4f338b8617240f1834f04c91f763ee8eeb1b953c6e6db84e509ce371c8a492a69dd70914765c69920a11f7636593808df30fc440f8e8b08163a246e58dc7099213c42e78dbf0cfe3c9c403812b1e021e243ee841b0912113c37c44e79d9633341f18dc507b236dc27386ad1ad1139e66683d91b6e0f946e48ecb26d636947758dbf07c637147888dcb077a139c1b3824d1dee371c2af900925a6346a788c4f7242d3bde111824d1ffe50449df4eeb9d9633341f18dc507b236dc1e892a29d9733341ef8daf07b20ec46db4eaf884e3cca74ed3ab200a4d8217bc2f701e9083e2f4840e821b049c23194050fbe1f9c73e8f0515ca022c0008003005e04349038bcb1d3a36dc6668e8107b2083c04f4e9d876e33340a481571ad21ab46e24e75848a3b12635c02f0119148609b92e683c30784290855296c705248a04b5d843e3fd25a8c3e3085a40ac92f4b2d8c72444258cc53d27512c2e093904e960752cc4b445238ac2148a580c2d128e12bf6233901f1e221eda575c5db1d462ba68be83fe896f12dc9fc8c44896f04ac0948c88896312dc25883ce95cf14f47654ae5824e021a56fc0490292406400191928837139ca3240b1883603440584ac980924d5a55fc6391de109ee48e891904f6245a556c2212619153e01b9486840308a42a740ff957e03fc1008aad00de17745ba4aad95be2642100caad00de15ac04b86210c260aac1548379040208cc0a086a5066103fe55f8ac9158503f61ec8acb0e9a156c1148f95011600140008007013a03f407f8fef23b12b265648adf8f9e3dc40378ad384523ec2565cf711f2a001c8c84ac9812e01bc16382c505760ab416482a9162201141148ac916aa))))) (q (q (q (ReplayFast.packedGroup 6 0x284209fc2c90c4e10e2098c24d05062112048c4d725bd004e42f8db709ce315c0098d6901220f9c6d781311999004e0098dc510be36dc0488ccd07ce36bc02990b7027e36fc22e874d070e0fac83d8dc8827f139c62b885f1b6e004c6e28091199a0f9c6d78053216e1d343b1813f213e2f2c0188ff88e6304ac88540918eca2f2c00984e718ae010c6668049162235a407187311a36371488c809126ba36fa3b2c7311a362c446b484e718ae217c6db80131b8a427c1db9295225a046c66693d11b5e36fc20f8dca8e632c446b484e718ae217c6db80131b8a435c0a587670ea21cc45e5929529163332398c0131b8a2c446b490d70eca1c242738c5710be36dc01887570e6254a26e5c05321fd2c466668b111b5e139c62b8131802637144f88fed1b7e04c468d8b1582ae407473d91409623217c6db83b110be36dc2738c57081633345888bcb01ce3fb42738c57002637140988191032a346c0ab88d29623427c01d8059032a01da273c4e71b7e004c6e28671a3a604bca8344e7806a217c6db8f1709ce2f2c9d98dcb1b5d139e73b885f1b6e3c5c27f8ccd002637142738b151622012478d809d24b6051c68d91e9281a020c09a846d00360084057949f09360e5431f867101ce18a48af8daf085a3dfc8e84f1ba5ee333278bc0131b8a33346b4815109ce3c5c88f8bca9e2f35a40098dc5199a054473b885f1b6e44f46d783e700b20ea401f9361229e3b5c07280d3130d39de42f8db71b960ec46d74dcb999a217c6db80131b8a208c89e87c11ad21d5427f9141028e055c68d8135281a11b40d08315293d371e02793690f821cf403f45bd8b7a078c28f4da5a7e604b487f87e700023c148d0485f8026371442f8dbf26f6371c62b8da51fd9371e0098dc510be36fc22e84d3242936963e78eff10be36fc00994891b8924ae9d583b300b2457c74e485f8026371442f8d1b09a6139c4958d6913e2315c589c123104924ae0098dc510be487468d485f999a217c0098dc509a624ac5e58b0f87fe2b7e3e88ab38e1249d2495c92b199a00fc42f846d0106004c6e284d307e6139c58a8b11006a0fec43687cf1b5e3dc402c936127560ecc4528089010e1094213915f1ad2087408d91370c523a742b1886503ee180c9934aad806a41b41fd490182523b9c452485f88da020c0098dc509ce217c6e385d31b9224045e58ccd10da36bc7d085651d3924ae8968c5692032ab48788c5690bf11b4041885f1796240484d8dc90bb636944958c57155b004c6e284d301ce4a0c666492b82724262480cbcb0026371426984e72aa236ba42fc46d0106004c6e284e7225a315c42f8da50bb6372484d8daf10da333242fc4e700263714666886d1b5e2c54588885f03ee35a2436c4d307ee45ac41148658d2e424a42fc4e7214904fe0098dc5027e04e4a1e8d6890b3500424e4857807e226c1c9864310a3146c2a0475f845e0934a2c47318762073c6d746f3800204ac0048f408cc311cc041937e8b0b091492a456f88461d7a12ec5db1d0245d2080c7631d023c5a009c4e7002637240808c570aba19845e5802f0b0a19845e5825d1b6e15bc1d88daf009e040462b802f045208846e38da5278a2acc6b48dbf1eba3dcc8d1425d8202315c3308bcb00263724666802f297a371c5878b131f7209743a78e8120d61c243e68da524524ffc0f394fb1b9519860808c57002637242738661076e0ecc6db8daf199a449c74087cd07ee1bcc26e8dbe8de736bc27391271d021f349b7926d07f2371c6d285cf29d2543a330c03f002637242ae810118ae139c58a8b1110ce15bc44d83931b6e190c3308dbf084a543c01a84f5297a254c6668dc709d2096c2998dcb1266229c83f8267043a422a330c013007e226c3198daf0ade36dc6e484e709ba0fdc3e68e81224e3332319c3ed00b20eac9d880788b0b51ec666456f8202315c0098dc907d207bc356840b081a36fc6b484f70b9e372c2b78da526c6371c114930d1cee50da2b7c24f04422ab41b38f6286531d343dd87cf0651138e1db86ac881f005c02e904107290cf61db81ee84bb1cfc7408fe904b90ca62cf89908203004c2738ccd0202346c23981370122427c04a92ab00362f2c11c8dc7022e01246d283031fed04066668dc909ce0ca46df91ef0286369484f8095255609545e5821d1b8e01241338ff711ee04047e1432989ce118c19481491ad204f484f89d3012a2f2c6e3821d047201247e18da486534bb427390ac83df0fa4951410d81e2234a009c1ef1b4a04346df801323de315a0a9c16123d1004e0098153025235a20a9c10d1b7e004c08d81ef1b4a13d41bc81a102c2048c68d410d802607bc6d29209023647b2009c01318ae07bca958da4802707bc6d284e7021a371c20785111b6e15bc7b887cf0b0a36fc00985dd2759004e2718d1b0b0a36fc23181ef021a371c2b7873f1cfa3a043a3872b09ce2c3c58982290ab63f3c3d1801310a2216489783230652333412b886510be3c5c0a982d9067916160f78da5021a371c20785111b6e15bc7b887cf0b0a1d1c26283f109ce2c5458884670c6617746e586b709e65202319c87107f626c42648f5a8b0b139c2e785ef07fa372a2b7cf8f1b8d103e2718d1b03de36941f88daf0ade36dc2f892e5081e4e3c5e587351b7e00bc7b88ae48adf36bc0868dc71f1e) (ReplayFast.packedGroup 6 0x3f49bf8b1a81fb00fc1d990031136020c2928ad50ab6202407e478f8b9e17c42f488310f1e2a2c593803501121d1c262855b0af214949d4478f906217b42f485cf16d642ec81281e715422a9c12682850f221e3c7b887851d022b8a553cacf154e0d9c01a8eb0a04b173c2f485ed106242ec5b582ad0552507c01e81cb0a4a4fe4550caa115022a1c0c1836720494fe69fc8e96a83f17a4418941d8c26189492d50bb87d6189430990bb24b715049d44de5806a37943af50bb807a184c31383b707263c9421448318bda17a42e7941d10622daa5bace971006202c7408ead1e0a2b8e74292a090632b0c418804915323efc3a3873f098a156c73e8e810af619ec5ba8fff16aa54f4571925b16be13c4233849d028242ec57b541d8be22c8aa0dc56b0bd601bc58f54118ad617a4a06c06f169150160229428a7f3202c7828fb098af427c78e83b718ad062e309862703153b6e1c383df1db54fce09e8feca7d7438c41853e981ce3c6a37cc3d90df1294652883d91e2d4dfe01a9166952709345498e64820f093455b40158f0a06a489d8015020e4762869c53921a534566b9937f1ae121462c0885098a7538499349cb98a608841128da2938b30a41128d1493830d4c362447d9382271423e89caa75b1864214538f807a4e3a95ac07325693bde2ad8ef6a73704946144da78446369a3aec0350eb935ae1148d6a9e370f6478d5343879a00aa61dd34318754e663668a18a72708846d3538f83ea4d7240dc81b271e30cc0968d12a71f206c090812718894e360928123191d314e630821f18a54e2626f84cb192d1d7609791d30eba0302758d06b04423ac29c0c88b00554dfe26884cd1add22ce26988b2a6ef06bc314488d80ba0fbca1f4441911a2244220888ea6bb06b40e451c587ca445e2ac8bca8cd3528c1d483ef1da5077632886530e2d07660ee81d8868b19a41a291c5107a088c88b53578062108ca2b53559dde1cca7f9c4630d6213347f95335823a4c8e0a48f232a6118ce319807882eb00bc0ba531d9cfa1dbc048530387624a5c249840a9ebf00bc7af45bf82a213449bc87511e023a421aec3c9098e16d42df835d09ee1b0a97bc567079d4bd627b85fca5db0eec90a444d88c61134a0252df809e3e0296ec151218e4e4c0484fad9f5a437a589d0f916254b4e0a894d8a57f0f7c92f8fef08564a8e1e4901ea50b524c399526588da10f27ebc05307be3f5a923c65d1d6e18d42c64f49a34604b47a4515b87b2456c908423d87b2052480c809d00221d3474087cd047948ce0a88ccca457450492f84a507ed488e7b88ad283b3076401552138a3a00aa339c6730d81483e2f48408a41b3f6c92886290c8e07327a6c4e51e9a45da74ac2f91d2918be31782df222e209a904c0131bd207ac5fd510d8aba4432903cd5102a232ba8fdc51d03611876311861d08f11f0e1ed87c2a3ef05440a48d4e887b0f9c1e743a5912600ac1d280d5087947b62fc8304a1a745148694775824243440a4800303121dd4854470d87b21c328f5c16302ca27528efc231107146e62af91b8a3b7107ca9045538b92170c0f18552a39b484ca2851c1876e3a2a7fcc02f1ff105560ab81549cf7423473d925aa10b42148f25191827642f28bac42313594586a8492b2a29f04ac2b751499dde0f249995147844e3f9289ac15101214496278912387d2102288fc0e521713b6e02991789053106420b811686d30da441482de9b4f3b6c6d3407980b20ecc01f902300f23b5c9d894a2a1ff49948be90b6925700fc49550f7807e0ecc02c807aa1c707ac0094f3582963cd2141c6d905050a76022829ca15b00d4a35420f87d6083a851c5e128cd42662f0941ca1271784a10508b8bc2507a3abc0310ead41fe0b9941aa0f708cc9425073870e41ea789c3e51e253fd627a8ff49f1f087c98145358a6a3e3a836c3e9271d41662fa94e2a0a30594a2a40d181a2438a577c09715dd2d360378b4c818b0f7c06243a387e20e8a768d48d1da1412e0189122a07f0f24892502b8ce60f3a80bc74d1ee2425a7afcf5f23453d4e26e8f52a0273fb408d856ea023190c2144ff780621374073919c96a31ccc03f446582ae11942698b5084bb0f4c12e8f289feb119c8e64fef80a61adc1f88fd78b92170c124854320e521b61ec886c9f9f13e49aa4f35a1ae136c08e80e31e693f0e1c3944696630fc45984fb99ee24e22742c001000a3a127dac5db07ae3ebe110916482031f3c08087cc80d300cc0344f8f835e148e2a485229eff17d434b940110c93d8e0f5922a9eb709548df4f1b87f245cc7e54f17805e459273bd0590f9915be01884dd01ce15ba6e5c6230a81372646282648e7b1eec3e08f710e7a1d5484b91de9b8b140c90b4dbf8ab248326dbc3c50b1936be3a3872b2101183e311860f085135a60298f789a370f9c1d88f24999b0f9489a4c5789264f425e5c22928f52c462c390ea9477016c05583a901a63b0217bc3a7244e40e20cec03500c2039c8c98147033a0bdc0d04a37845e517250bc2bd04c9285609792be90bf08a4a8847679e0e497a3b2ceef0e7d16de2db835d0d851b3e00d802100f1008e1ad8170803b008c00e8078869f0d3c1ad81a289cf253c3678a3709ce1d92367c6d50dba1b3c50b44e78dde1b6427347658daa1b3450a44e78dca28ea141c6cd0dae)) (q (ReplayFast.packedGroup 6 0x4a40918d13006a2d0c43080891ee21f3c5af4b6b9e563d0a5afd24d195613d49ea8aa5195e4f846584b4381ce048c01a8085043a08845a18b5f0abe2dac4e2c9c50a7a53425b5c55f0bd64c9a5afc229195d2d0e10e83d925063c6c7e5919309d2134c2e78735028e3dc45a18b5f0f6e3e546a84b5f8452357a5a1c55f264d2c9e01a8fb4963f176c7d74b1b85820af40b74b178d46314a583d14523712bf623384f315fa1262571c45d0cfe428237cc5e10df11eae0f58033149d1db616582bd04110c1e1a1830702b21db43d5435186a205ba553c55f0bd2491a552c46726812a861ec809d22fa4d6254fc033233d005601c8014953b096c11390fc953302044954a8b8ab20f64114825b114e00140008809225d2a261178e991006202c7408f051d4600049504a87899a4aea319c03f0c652a068c38ec294fb35ac61d49cd9e9e48424e4c21d04423b1462349c787d211bc1e746df9392273436f89c693931b6437889c88a9b0ec483a405d80ba15341d54a738bd21722536d36707f1295ea04906a94a3105c21447378e6e3e3a527c04924521d2c7514a478f9e29063c28f8e899f1174807867f099e423c40349e38bc2459a4f0c4dd1071277e06480f2930b3e041fc492f8092547a467c37b0e3123062af85eb27e922be1188ebe90b34ea428c8e9c902f0edc9b14067a6e2019a3cbc221154a41aa19fc0ab29410a86150833f0f2e18ea3f6c3531ec918ee31882b283b300fc0ec88ce85e718ec17982b681ab035491d47d3882a455a3c8c6731a221642393c24502861a8c42c45a182864aaa2cdc3e7076a10222ccc42d077e0ef426985990fda12a42cd85a1246a45ac1ce4599885a0ef43df87d30b31184e1c18fa8865f15643e142bb814e4342156c25b006e089445342aba6661cfa02fcb2300be0aa61558b49007e01049d483b7081a0e4c1e280410822189430982bb0c4e0b2421484ff01e601f40fd93f50a81017e59182a9055a0b1c16282bb059229b400980451586012402f810500820ec48308b43065e2bda156c2a9055a2c8a02fc041058e0b249b2805f081916261189202892b118c90a42ad80824d9408282bb058e0b241628a6d006e01045a182ad065f3f3c6e38b5e855b2b0c57b82ad1ebe42a49428b54855b2bdc7fc8b5e855703fc08242a996461e44082428f95ca0a363a1875b0317029c9ab418380923de202fc05f11810416a958a9881df1dc43b78eff1d0222bc04e40a1a6f611749be4015814e089c0d48ffb002a1c9c3a68787013a04148ec404181422c8c020821f002603bc0508041043a0b1c15d8209055903be0508041043a24bc8198a98814301040c585f7051e02840778227153903be020818b0bee02841188b6a8143062c15d86130bf23bc416286210be21b0c2fb8041043a0b1c16482ab0552060c5bc8b172a0a0ab4539829101420cc419794ff0d4a125407789848307062c2fc85f70c42184c40b86a5051e010410e85892a0a0ab4146818b2a7a010410e85f70bf202840c1498581c652cc477418385920aec077828f058a062c2f8804104522a7c5208a8701c62a040b4818304b6261240bc041043a0aac1548817055a0a4419842ad855a0aa402281c4902f0a3c2c48040851f3fac020418b94a201047f5818b169a0104147858984522a22147c041044e2d32050c3790141062e0c58b4d008208d41148a988317010410e9505053903f601788c68143188430982ab05520cc419781410d49010602086250c26028407e85f70316541492d418b808203f405085f70466507207ec18b169102860c5858901420a3c55b8a57152203f482d8b068c373b9475f40fd808216240c5828f156e02845488a57005e186c07e82c7058a09b412d89208c370f9411b8b4d0ab251ea147c0a1008203f43108613058a0aec2fc86c31de2186c0228a99051e291c53e82330b120104a64828d0522096c4ef89e30db22782147c0410c360a3c2928589102e15642e79168902f01042fb8b6a8c370b1c15d82c501fa02841648ac314da2a6475f87470e56205a050c0410c4a184c16382c90142017c11a861b07623b1c2fb85408c37010411a818b160e062c55b858907ca0284023911a8317186c2c4806f012e01042e780ff03161494527947c8317062c544828f808a50141479406831727c40c5461b808203fc0d9806f0ad6025c312861315162a622c4c0fd16e10106591804101fa186a020caa101fa173c16382c505760b242c48b71158629b412a83e51fd20124979874d27d63dc475f8a99008208fca64493384aa24ca2c4caa725a2162407e8b7115862d0c0098aaf9f1e1cac3a98f288b132a84557803d2992162429285cf047e2b0c5b58b7515312a8607e8aa70c360aec163820925a2079c2e78b2316e22b0c5508b4295ab09541f292f291830f1c4604acf865a0692557c03d285114be3f7852e949f13145274aa781fa2d24037856b0bfd2a8602983df04aa4bca07ed41101f905de74b817710892a2e313854124fa27c4214483187623b1a07ec83101f929462b5940c906318943098fed25d2050c2a0818a8f1f2a4c00940fd95861e3c07e8a991692093403783d90ab61d7c0028001042a202673c924881fb1e3c2e780fd10122c7c5578a51151503f63c7941b169a173c07e880995321e3c3c8c0ff169103f658f8aaf1516) (q (ReplayFast.packedGroup 6 0x111450240bd8182000c05e501980a60f7c80c800321651b26165805d0d913d967b2902b0d89502e01a807901193e761c3845d1f3950269d48c591aa9501e02b81e49ff73fec390523d849248f2207c3e707620ea420783a6a80b40141ca504b80f2412a9fcd0e31be14fae1be8720a7b3044c03c41858c560612920c3d31dde490291dc12d24754e96a6a8c8a8c93055c8c9418585ca19240c28340a59f014c967539b9c9a37a42ea8e4ea72f28f49c34ffd88ba0f54a27472f88c63ff2341c6310c761cbc3415393826e023a9bec37d0e354c6e98d8506a6f74dec6ef90a31c754dee84c9371a12637e29b3c83b0395194632886530e314d66127825b19a14d5e16082d104114d0677e80d3098546be1e491ae8217047c0854639828218e2309c5ef0c254cb611d932c954b13cc552466980b219a2907c3eb241d35561db8d5480bb0fbc02e532f86a65132989c0810d5d031601780c4816b1dec05a4fef87be3fba038c06d00e14bee2e99412a5ef11a49ec48b7806a22da7a0c12b1e814bce01b952c9e6f047479b52d9870e5112955c1571a250bbe17782b684d30d7c134463b85b218ea94dc2250a9d496e0178ebf1ee2031291dc151216148e61ef8004a3c34dcc32e86350931467e97c93a2a2d717843a44fc388c63f0a2cfce810f72167a43cc02f10f10da616c83689197195416782d30ca6232a298c4e50a61040608092eaa2d34ccc3e64fb384423ecc42250ef8bb63982846d08d21de208a085c00f001639f4740810aa2bf11c497b41d1858207428abc25b246d444e8898452a28b00fc237889b20220e4a4f6c2a903fd27a63078e6893cf27a44f3844513d9446e041846d213543f623181251ea51e0609981610f0129ce2af83eb14e53c262f98f08a1a33ca48be926c8217052408550bb8872198477e50a188c64a42847c3eb20c31d7c3d985c2a04b4e5c243500f87c611747fe4eb3a6d253043e04ad58baa08bc56a825500023aca61dcc3b27363182382c2f505221c127f5c3610b9e0a0413d4ec98df232ea73cc2291b110bc60fe803d00fa007417881c49abf020c02a942a98b3183c8024abf88ce12723a4c74901150be617c8abe83c719540f182d68ebf170c0f185c88c0f14f42c7453187b204041fd42158bd21502002c22f049a1d7c2ad80050002085473c88448a5b14b430385308d5f369c9c986af18b1355601f83929a6f0f0c2054b7984821652011c023034127162ac88c692eb0904966496787b253da4a7c30305620cca3e4c3d509b2178c1fd419d8ab6231a091ca2f14621b945064079833a048c03c8baa8f3f1c6c8da81a08c731404997457f8c724bea0b8c3db0ebd01e65bc80791abd03ae114916680f304a40918d13138a046c61d8975006a01e434d867b28b608a40448747098a26c42ee8d5a80f3046c09181291a2630ec4e2837900f214040d084a12a06109c434817106be15fa03cc11b024604a46898c3b138a25d43cf8cb110d235544368d3700b23eac811900326c24eac07587c9084e01e491c85408f3f046c09181291a2630ec4e2897506f200d43cf811b024604a46898c3b138a25d401a84e9129e3b242ee945a929f3b8c10e94028f3f253c274896709ea1e7a4b3c96712ca1b944a3479f89d21e7c7f583ff0f9e3dc4044821d24953fae2e788811fd5253e4a794b309ea3be47f5ccad1a9e21b46988fab125525d635193d529d20de411d8b5f0672492c2fa90431076353c6ac89751ab53ebe8f09096938b3ebc4e28c3b0252048c689803502363faa801d361084a109c9d58059076600fc1e183cb08d63d0c801915f0c513fee2d8871a9fd7355c2f0822f25423fa43a383bd07aa0f4c94d84c50af219ec2928869275634ba7f4c5e1045e45927daceb726e60e627d7c1231a493b961be8fa89d6b0f54657c4d315c308a441c49c58236048c0948d13187600d457089c4995741ac7b887cf24992b869ea8ae1043a02247b887cf249a353a570d3d5044202247b887cf195649345704caba7aa1a8c2b5806f1de2127424f84c9230e4c9c2e783fb07b20f5465549c58252048c6898c3b27aa1a8c08d856b00de00d40428ad71a460f542698839043a3bc424f918713892de60978b79024606746578baa9d633a042ac87a3001a3a8a657c11b024604a46898caf0b2e13fc1db84111e4a0f0ca4f8d6b024604a4689833d09fe0edc9d9803f0726109421b9485262626a406c81290246344c27f8eb0995f04a40918d13023632bc9988d58995f0edc27f84111e4a0f0c1f58b439ad6527a457d3e7093921861268eb4833b30ec5a181290246344c08d8caf1a7a06740738035115e1a8c430949f07863c92430c4ff0d46527ca2f83c90716534410e8860833b067429e86a304824f9ca4f419d89fe346c7728fa71a4e34cc1bc83df01960672772c0491dca01fa7a7cf2b28153d0e32b8655074d3bc69d293e69dcb00d439a87331ee24a846998dc729d522be01a80e7115d3ac64708953290a1ab4a868ebd12a211144ab48af9f961cd47b88013115e355a6b5c6a30d3617f26afc1231a792176117885c995f048c6564c538cf636fa61dc12f16f3048c6a34b4382462d0c0978d4696eb08a4a434b71a5b202725afc5eb23792d0e0918b431ab2048c0948d1316be4f540738d4f195a134c9414b5f806a52f46ab4b4381ce) (ReplayFast.packedGroup 6 0x33e497d85211959097651e92b28497030c1e988090496322464d8f4d1841092e40482d504963974683825d046a37e2125c4e507a60e1c1f9909d0a7a411c08d841f116245dc3aa87cf049612148938137195912166848e65229a44546fd42d5901233e47268e4f00a641d480f9115154237a2125ceff213a046c8b184630aae121433d937481870f4c4048097049643fc06184eb22fa0fdc3e787cd02da3a040098a9b153e2e34610913d16c645046488c33028e119c1f88eef010640243db8eaf0aae327493182270bba3d5a0b4c2d5059e05a46bc517d9932308489e8c912156193c6194aeba27a3152061d0ff0186326ca288c20818743fc125880922fa326489e84eb00a6025c64d8aeb00262a6c6488c6524ce32748b786970bea461c0618590a4cf28f4a8d517da1fe3082277c4ef09b6325a87fcad90495407e1f983b89db7157c7614b318286427a327c64f27752a862758aea8c9f45f45b1462f99aa3e3c684424b901218bc12592671db6407c87f864f124f44f4648464f80a608f44938c3308e60fc40098aa104924c3c35b8b310aae17bc113864ea61f0fcc286930f270d2a86a228e8c924f004c1f98053047a13941238da7272e249c9c385070a1a4c845505397952630a287fd26710123b6c80f862f049651ac029823d272e50dc23993870352089c2ad8aa10f9e051c3ac878504320c0c87f546ba8a2316aa1bca9d0ab6182464a53298bba19fc99492eaa72f2a7461b53218f9a1adc0a383f108e61ee493084c6a4cf18bc1258c20a1ff43fc08c5231a6420462899c0a51e81407e317824b19113b6e317824b19310a8e068811884970f4c4048edb203e092c0099231054606a4113855b0c12546409b8df12266499a990c0d1098d48c6404870d054654ac692424ba03e202476d8013049654ac66a424b89ca0f4c2f0824aa443450c3ef51338f9e1f343c28e8123b2450418194a8a1ff029401c8f40a03f3b6c4048d070e1a511c6ab95191bf13b6e67c80131c9a2a4ca958de88f9704dc7f6464fa70e3b6c3e6460987a60e1c22e87cb29990a8e272915a849748443e787cd0f721e14116838703524764151824b0a531934327839c88bf03c407288e884971e140b6822d0352156c74b8f27284644ec8ec91630a4e14a433e824b08be1822783c6b71fde0f2480f84c30856051c8e88f0722812ba61f8923119a5291e12791328c5f20243178a4721fe4454610922115d2326a910d115272e308287fc809148e18bc8268b8d009e48843e693211936157c2f58c2121fe4ccc1f88c90a64348843e68e81224e30827a9c41f28d53d3651e9176948f18bc8268c888ed3449c5ff462f901218bc523876918422ba689e870d192242ac619476995ba202427283f307723b1c9e887690a722942523c62f101213ac6f48cf9227a391485594371a8e39445b185e315d118be4048a4707a620248bb87cd1d0218bc6fd912719a918be1e991770fae1ddc3e887d90f9e1d6477f84e50ad604ac21180e51ea602f47a68459083611843174a478026393c6f48a472641447e01c911e8ed302042af83cf07e21da2753cea7079d51ae33d8f4ca8cb13749954809901235faa08c4dd257545a62f5946495f700fc0fd82a6949708cca6548099012292ca08803f22d207ec62283d3197621b46ca8afb206a3664a338d8d24461d343e79141254a051c3db8d9ca8cf475c9c34afb95f6025c6cd93971b1a0a9c5458d98854f08dc823853d084a461c2c9868b054d517611994baa2d3292ca2e8c4522d232ec0098d99006e08c443691671b2a50f62e79440a2d3292c404945d0bd6157c1e98cbb287a21b495291691b29519611d868d237951766228cbb002600dca2e546187a62782a2ed3ef01121d1c39580131fca366aa2cc4d3107145a61f89168a8830fc41e9808910721cfc2649148a6ff0c0c9bf543f861204629bfc1191a2520266ba945926fe20221d1c14704920e8a9bfc22126fe50fc2f1943d19752026a2c8d751012510255ec2211579516e35b8506a8b3292c62254578bc25106110937e8f531ea4572521b8f9e1e5e7b887850f2d42268d28d909eb717ac2af90889db73ab43dc900d288247e20f0c1e10b99292e56c8a4a9ae3176c7ad4d63a4364172525d52b1afe3fb47628cbb048a4ba409b8d13149635c46bb8edb1ac5515612485cf237d5146893917d26dd513ea3a8e64a89b156c1e9838707ee1f3c3e68785227647f474087b9043211848a0925f018e0c1a525d4471495512e3e790fd9dfe43f2a23ce65288b3a043e69386a87f17846cc4a4b9496363aa1ecd9d10da3654a1bc55f0bce3fba900c5e122764802a08d411177950ae7c794298e5652b2a10c7e30eb602f2a0fc655293908e611c92548e030d4c380866ca83b096c0e952a3a5463fbaa0dc469084a4a3a8d4c4672351272611189c89f1314f42ca40c3843a030a404cd9b0bb635d2061c25b10123f9204ec04907b21f343e88e810e12027c04e92291f96096412b80c31f11504e0d781cca82301841f980f101ce553a39bc24f03d6087c39b42a78392071c0d786470c510a9615282a70e450bbe32382eea81b13242b5806f0bea1a5c299853903ba3cac24c918727e9401e803889a9eb3190c7ac4a09a7064b449d48d5527623b5c87b4a0788c6063a502d2bb07764812060ca09140e)))) (q (q (ReplayFast.packedGroup 6 0x10ac06385dd0cfe131c0ac86a70ed61bd437b82e50f4115de050916d1032005454f839b10123d5c1e98387183a2dec0fd8c1f0ab613741fb87cf1dfe05b489d916308b630540b08fd9184a108c2ee867f091215dc2bd811b0a4a0874872516f8bba2e4a050d16d1eae0f4c1c3886d014230728b6cf57002a2a7c40c903519313b6e2f38eda9cdb39b45a851499f36326240cd00110322a7c1cd88091eae4524436916d18c60fc423384f50d66422c920516da2921be480051679f4601141cc943b230945267ab806f1932400440c8f5718ca005483a8a9f073620247ab8a9b0ece39b464e87cd203d1d9e2f387669faf1af47eb4c679eae326240ccf57200232247ab8a9f10321be463249e39eae278a40ccf5707a6511c633886d10312a7e7ab8a9f193543fe9b787d10e1246547ab945116f5415e099830b02292a7e54f8f571842514464c4a9f953e415a868c425208d420e57d8f9a9eb7005411b81fb2796230c2e7923c953f0e6c00a83f3153e3d6c0308f9a9eb715ac03780151eae2e3454d8afb1eb52a7e1cd8809002a0fcc7cd80151eb608dc0fd8f5707a614f49c79077118609b49d08c89153e30ca7adcf5b1eae43446104f5b9eae319212ec56304b92a7600a8a8187e6548a4afd253107e257c4b2481998c642ac54f8c288ffb051ca3c47678d2e3b6c28085390a660e2c94f47178bde13ec0d546b38f6e46a40a3842b0ece450232dd33316a119461e9874d0f761f3c915464d8f9e17967b88fbc8b8b1a8c2fa837b265a2c5c3289186894b1a5c280940103ba46242c84381884a441c35987170e3a0e0433144658252202216dceb922fd075e2f3928683773bc424f41ab87e245220a9c04f19460fc49aa807e818714144b14015802600540d584651eae326461080c319124e1c43687cd19223a048938f5b1935030e0d5839b01864f547ab886d192100561cd81ab018605cc7ab83d3070e308400a81bb191100560d58f5710da3244029839b01860f4c1c38a9d002a326c619808302a506ee26e93870f9e089c2ad916321fd06ae00981ab044a00dc0dd946101123dc48b390830652173c72294411c9d06eea308cf8835706ac1cd92c483570894252856b006e119413783d3070e022441c91650e8e1cfc7b8877d1d021ee42e28053065247e492f8e8d22820a9432681d7018e0d1c27485e510321ff43d0865b0a8a06ac8b682db0375171601b83d322ca173c41c84a50b8a119235ccd0b0bae34222e2c26f00be134c2748ac71a02342ca068a8122dd129611284652302089401b83d3011220e48b2873f0b9e3a043dc942b2282497c2cf84a50b8a302ca208c028b8b00dc1e9883901121cfc74091410f72497c25291f90a86051c746824922ca167c2e784c904de017ca1b94410b8a39545b085dd1cb23f8435c8fe6a86f397472b85dd08ce18e4730542b806e0f4c41c91651a0e17742698d0b154a34029cbc4e918254dde2368638a54b01e49f149e390da2e2a232cf5708ca278c6324afda34a37b24f1c46513c62bf46fd4b13a3ae4aba57ec46515fa1194589801307364a94962537587a65372952c037254a08c46f893d51bf14a960448f7106523352589cb1300253fa69a68950962700dc112908288cb1194009822b006e2c4c2ed91669627119400990971ee21f3c115803713c60f4c1cd8fe91c9e459c84192a51072426472b8e61099213ac34b84671012127409a8d091ab2014c5894fe9845600dca3044659fd2004c1cd80c313c63d5c82b942b193230847ab8464a0af3d5c64d4fe98026278c7ab8c891eae0f4c26e83f70f9e1e147c78c9a948329043a64cc9806e519257ed1a51bd1278e57e89e319a92bf682b89e307a60e6c6648013006e425c1158f710f9e420c9528fe91a02342c683869715f94c8601a8fe899930f4c66480370456278467c508387a65162664d1a51991415e4f190019eae30821fac5dd07e9278e800801300a60f4c4f190571bf221b42af8df120122c4c69249e3802600dc11889e310da459ca1e8df093c7004c118803713c5400600990011eae0e6c0618c6515263264232c46527aa3242232c0531eae420c23285e31866219464e530f9cf6349297dd0a510114b169348808a4cf0c0c8ec486588da04d4432525ba626091c45551778452496a800d177200237a48c1d057002545f618180a5296140068d291769507400454149eb848e27aa8bbcf5718ca3d5ca238c888747014c74087b9013e0e8c8a05057a0ae425a7dccfb9236d45ae1e9915f845e45aa2dac86d1809054e0a991bb09ea058406885b4a29b00c496950ff835251327abcf57260a0e6c8a6808521fd45364f88f56a03f178c7744f57810a0e6c9f9823c88b31f6422c4f4d80864b12739c4e51011358e09e808e953f512c8fa4a3d8072460a4f9d44b07f122c62af827107e2164c1e7832b0d3e11bc9bb81cc8c13014c6b142d586064542138c3f122bd097623883ce849709c44f9423d8186202412592e904ba0b5481a8c211932156c029823d0c1230cc648847307e20fcc9c387cd1d021ee4327ceef1d1a47e428682490a8612162f78e7285ab3194a238c2084bb030c9748c888497030c404824b05aa308424284e504ba326a242cc2128a2323216ac80905aa014c24284e5047a09742908d58890b0b54290864f1a8d0b561e983871a12) (ReplayFast.packedGroup 6 0x132400a8465206a01d44518bfd1092014c7469141028e08343dd865124be301421584671f092a7600a8465206a01d44518bfd1092014c3e787cd1d023a348a08147041b3dc403a8097070e0e6c01a88a51f6242b4404820d175a45c48f448a39092519c04b47e98fd21f3a424c07517311fce3e787170fd3488c04b474980ea0f4c3a487cf07ee0d2426e8bfc8e9301d404b834923aa2ff2232c07508ca3dc43e7882b0e2e17845ed471780ea0d2460446198a7a1c5a232c465012e3ec4114809688cb01d404b8349260e2f721a4c075153903ae13f82751eea03163a58e8c8167025c017804f002a06cc1e983870e7e1d0c7b88e810f720a9438487cf1d1a14a459983f904f20312050c0971d7e3f1c017804f070e1f343e88e810e123a34032820d01661c8a03ac015014207ec1cd823300ea014c075880927965154194c1fb118501d600a80a104660ca4137805f03f601d42b5809707e60e6c563812f00f204a467c808308da278c4048fa30c7205849e587e90bf50ca61948015014207ec1a4432987362024075c09700ea00d41149374814302841948075012e0e6c01a812f00f204a44048de908da18e484580ea8653119403a809707a618640298749006a021c8588f71028e4694436948f065237a46f88dfd0f6e37ea3a4cf7b012d186666a846580ea45ac04b43a387920e8a050c07528ae025a03ac465002a07ec0508075012e18642cf864780de025c00a839b16de341c03c812910da20244518e548c33025c6838035010e44a439f4465814211946fc459f825e3932050c0750b2e01bc04b801507e60e6c050859f03f608dc29e9083271e0b3c13687170b9e4a0409488c31011167e05080750b2e01bc04b801507e60e6c29e84650b3e04a403c880910ca180c38b459f802a411c29e809725022c942e785d7230e3b0c6fe446580ea025c1e98abc814301bc00a803d012e0e6c050811b08ca07ec11b90d50a7a411c32387f3271e10a430c8417025201e4404882902ba3e7ca244465814201d404b83d3006a04bc58f8de8814301d404b80352502021c39f859f234a33e203ac465012e02840378075002a07ec1cd8749109234345bb886d025201e472d8809114705844f148498e92005404b80a108ca07ec1cd8849101201e4041846d106a230c2d785b9079d1fa646185b90fd1212604b812908c91d261cd809700de028403a84650252202400a81fb1186092411993cb0b9e20ac3e68e811d1a228a232c015014207ec1cd8849101200541a4c0972502075e2e7883480eb025c00a83f3073640d40eb807521062b347ad846480eb075c00a81fb21aa411c32382370a7a1fcc9c79077007a025c1cd81290852202430c80751cfe4e8403c41d7802a08dc0fd839b012e212440487492795028603781d71bf202841a448a3825e33ea1a4c06f1a0e075e04b83d30736075c54f834911464294436880927aa37d2451c0150a7a1c5c2e788a28693075c54f809715fa025c126822106924e1c7274a9f8abe005429e803d048215dc30390290b9e20ac3e68e812282051c00a9047012e10a420b8419153e046c9ec4a9fa502025a0ebc01503ae14f454f90d11f4614f45668974953f00542af857683af075c04b91a519f9212693480968e93173c94043f584421d220ebc097002a41d42af82410a7a075c8239373007a40a41e983f3073610a420b841507ea494c4248a438a0a22a44af4849909246e21fac55f0a7a09042c981d707e62b9c0e38027065646e4a4b88a900f2209211ec079209d0286029809707a63eca04bc09707ea43fc04b80151eae0fcc1cd9148812f400404b945107e9025e5218f57047a00540508173012e326454d8afa94873d5c800805301420fd45508c6487eb3d5c1fa8c9a8e2f1a8c5bc43f581423d5c80089271eae2a6c38b9001047a00547d180a102e6025c1e986b3193a0fd43e68e810f722d8c92f8c33147f10ac40c47178e2e319a4f1c46d008a08cc09d94bf1d82045429b8029015e0c2c906481988ce020c8668f4b251d1fa6236813b079e15947988b6b015e107487681128f4b0fc423391a909e61a6c32b8f448e2f08f400a86f58abe14f42bbc24129a10b9629e8592847b0e6c05081730479054e23991b8818f09040eb40a19eae0f4c54f859722da028480082e50aee20ac1fb85dd0992031c23386b302a5031e0638f5719210b9680080c7014245b454f8f5707a615dc41583f705ca173c2ee84c90dea4e1c64746f587e23c1a2bbd2df014345b440c826f00be005454f839b10123d5c05080c70aee00f40fd8c2100a61bd438b83f108ce13d492086f78bba327237ac6b30a0217bc7f08a971f26098473f8ff12a063f9c2bdc13510d515de7ab839b101202840638b8b09ea3d5c54f80a1018e45b45c58b7b07e2119c359916f2481031e4369000814302848b6801510320e6c4048f570aee014c06381fb0af61bd437b8c8e8deb00541cd8809103215dc06381fb270e1f3474086f51d191c5e64b86f78bba46fc37ac249118515ee40c8a9f073620241e985ef1fc20924746874f1d021ef43e6925f07ee10ac26492a305cb3d5c9c38c86818f15dc050916d153e20641cd88091eae0f4c1c38a43147e2e244f1855b07e213749c387cf0faa1f343d291630fd23a043dc871708b62df4746914124be2e4c0b0825704b2)) (q (ReplayFast.packedGroup 6 0x4a6c5cc441d8d460a7c01284670abe148c993838b0a7214cc24f841d063250d234ec9450d3a21224a2ca8102ea1a740848945040a02cc42a909b08d611a454d856b00de31948838edb193a1364073927324ed2a0634e81750212230410280b310aa0a7c631935f183d21b6073926a8d3b1a7403489451baa21b46714945918205d234ec68b0d3921b602490708d3b05d44608109040a1a7442a81eb27f202649ea8d748d3b0fbc2af83cf053e11ac2348b610ad601bc6f89097220e3dc476d87cf203e3962345c3d5006621b2291c29f004e00941f7855f245e163434e868b0a46107623386290862109420e459f81ce4a0a0bac01302122a745fd8a8120aa2a0454e8a9f1c8a01248388de9006e05d495884e91b1a167c72841758bd60f6401b925d10721f343e88175043a3a043848945245209240f3829506f2363254fccf9153b469454044bb89760eba540cc8914ee3fdc6104a7782122e32462c3d923ea45cc7b148bd809248ea101c22b2a21042645e810900b200fc1d9820300be0aa408387f123e2216a45ec56b00de080a3e4c00921611ea607284528e1b00dc1ec932a8bcf3b5438c420382120fbc02c936127560ecc2998fbb00ba3d0c7ac916920463a6c7e941f789c2054e07282ba82030f646e881011a3904260348e0500d2338c2f381f71012054c03482031a6205241268109246d080e404806901323474101829f243a374a2f3c1f702a6004c03487690e1a179c671470d844a087c62e45e787b21da440480690bcd0e0601b94dc840737443868d1c82a707dc034911502a6230411d82031b5231b46968d7b1c0200dc09384e108c64a4433d8b5e8407202410187a9044a0e023d4ccc51a2e1c346d54381806e02249de8ce28407306c615870d18dd054e4608083222a07dc034820302a631b46bd8e01044a138490a951108b646e470141539182020c88a806910120e040a9822518de552c63843819012230488a80690abe4024796907f0701179e2758381807220e46394203998a313c6d494331ac907de0fb803b1ac507de3d48381076601641f793611f7601747a1842503ee4f5410141f7855207da1c0c7a900d222f47028b4518e615ac037803f07024f542f380128ecf00d411094868bcf00dc11280891ee21f3c7118e170f9237521c0cedb0bce1d9c28086970a720e041c948bd91821ea2436c22528b11ea63d483b300b24d849d58fbb0a724442101ced721ee080c1608438905730646318c29014e3fca3d4c7a900d238123d4c0691c1e01a4415886d002631cc85580370f5222f41ec8ce2917b47fc84b47a9999e34743d4938690db20ac4368848836b06d46e9486d80d221b46d08cc51b5a493411087cf1ee21f34740878511473a14044486d80d23cb4664484980d231ca422c3b320463f4c02e8e9a905701a4154882b1c0a0ecc1f78f4303ed20ae15485eb00d2157c422922f03ee383c15485eb0abe01a4422922f03ee20aa422c3f107de21146d58e0d20aa31ba422c3ef105746946394811a7b6500a3f9c86b03451fa69a6843708d2127a2cfc5e70d323b9207fc24127bd01a607f855f0bd64fd403440ff80d2167c2d080fe81233c04048476980764e4a37fc0a5233502d601980b48ca30544955459f802a33bc328859f289e1da237ac0530dfd167e2cf93d500d1167e03486f5002a361c00a87e90fe636d42cf8cc68fe71fa4328801519de014c3b49017216d1fa632880150abe40246778b471a791da600a8e328e933f1445e4717824e11320b2c165102102d60f588451d0e1d3c05a806280d300540348e2a8dff51d482e465b806e42ca328c0151bbd167e89e8d66842344f46b740698b3e014c0348015070e194410890350cb604bc00990491a79196e3288015215619c4719421187be00541c391d30e7e3a0474682110cb6347a108ce7d08c63cf410887a28cb742ac3388ddc8ca301a400a8ddf209a31fa323d085104501a600a8e2b0b3e09bc2b5908700d200541ef80530086358c9c98d872a7234f2121cf7318d501a62af824300a603fc1f585e90c8e01a432d8b8280d3191c12180ff171a17a41f5855f00a64ccc3998069041a004a140c85510e20a044314647a38203fa2e3c6ff0cd916d66e485c68487341c610859f2382010c2af808107d60f3c1cd8413048a0fac2af85e9245e020475291bd211e2c1c04b93d680eb090c03a459f802a33ba1a4c08322120f3a0c0c0f101ce2352075c0eb17e503fe00a8c7e81d7438c6ef40b3a1c63192050d04d1841025e16587b3118901d629e8ea4802b025c07f936d0b3e0d241cd83d301fe025c03a80b31f8e00bc05083f70302202408d806f002a03ac5b78079255211b40ae94ed0c8d03ae1a483d301fe025c03a80b301423afc1fc80eb1bf1167e07f809700ea02cc7e383490b3d1196868897480eb01d400a8a811a0d08362af82410c0d06ae5458c0a81ff1c5c0d580ff109201d404b83d307361fcc415936f0bba304c43690a5180e2a9440441ab83561d2407f884900ea4dbc9c38bfe835703fc4248075012e1f3c3e68f711d02474c3b440ff812e03fc56983d3041a0fdc264882b0b9e212403a873f1ee206ac3288c02841b1fa407fc01508ca40d403a88a317fa3e8c53b8849012e03fc106874d0e9e3dc43de90ad24be2eb421588190b6908361e98a9d07ee) (q (ReplayFast.packedGroup 6 0x32340928c3686b31b2c034823b0f220de41ac453b84de017c11d853a85f308ec35194010d96126407f82f90ced14ee35193b902764c9c2ca92f70c86424229ac6730d8219d41e744ef849a27d2273c50b0e4d12b626c896288f31b2c061432b8aba0cac7c7443384ce24ea1e9cc61187620aa1b7c6cb0d464fd40a0823b06f2500c3398ee309cd0d762ae825b21020cae3c585a8862f0f940ab84ad2622028a13dc3171bbe176471e427782660452056c27b04ee3fac0564277929209dc49d4321846e3e2218bc5e30bae37ea17ec41f208d0b9617286db12d61b5c4b742e592d2259436a8962854354d457d428ba1c6302a140c467228909f675b82fc84f3195c7ac41858db20612132caa700d1041e083805e84bb0f4c796424b8ad6369a106c2d90541076602b81d883fb0e2c31941e190b24b420e6c3e5221907261e2835c818f0b4c06341c7aa2238020dac19500f9035e1408dfc818f0b3c132941e815b09e4498406b825e0a2a034c2e50d32071c2af806b206a0fc4465853d008a06d42b58069018e035c172820d0b1607240e68321015a1c140f041c785ca1a8c063806b208e06d4172820d0a0a22a49a6858b20ea14f4190895f038d073629e80450642071c0e682f503fa4d5c3b690d8815b00f434f868d06420dbca0980ac8413009c0e541b580d6024c17286a30abe01ac81a81b507e2232c03480c7111e15ac06b82e5041a162c125806b20ea15ac03480c701ae0b9444781b5206a01141f890ab041a162c0e4847900e6173c2af88cb04ba12ec464820884bb47ac0cd424b808a092c013832b0399092e02288b08413157c1f883cf08de0974855858b0d3e22c4314943b0aaa206c47a88f904e623da0e4c3f10abe071c0e486411196009c0d7825d1d4d07f616182d3041106d617286a300d606d40639075208e4d3452141b5911e0b9403584330b16071c35181b5065642720dac069018e07f403582e50866162c5738027208e107c44781c71dc619042af832b062e06d428288a90852105c41485ad079e16e412589bd13de27942e6424b84fa092c4eb4433841a01aa0fec06b0bd6463a06bc06f167102b631481fd03ea27548f58f911cfe10cc05680d685cb01ac120806b0abe0b9225dcdcf199e04046b644b980f20a2e6378125185506d66e78c5d036a37420f0c55f039a0a2c0f04479818e0ee448f428392b611e414192d488f3288450f86cd14390dde040824d18490cde2778c4309aa312a063c0c700d6157c4478576818f01ac41780c682ab0f8c0aa43018ca24f1c65c42b587de0164460805d1cfe01ea0edc1fd056a0ddc076830081ff28bc5088a30818f01ac12085350abe076c19b8479111e031c17e858f0b26010434f868d097603fc25c44bb897610c4237888d1f4208244a244b98abe01ac12085930d1a1a7c2c78041215614d416182b50c52473c237891b1f4214ec25c8ef88d3b283c34e86e90dde25c234ec94b0dc2253223cc33703b601ac12085350abe223c2c7859300821a7c346847909772244314447987de10c423784bf1f4212f400f84ba81ff0bd407f42fd9dc620fc0e341db866e0bf403582411d960fbc2af829d111e164c34683211382071c17a81da88ef1aac43b42fd80d609047658505066e11dc03582410abe0bf444785930d1a11e429dc55f00d609042c98ecb1f4200640138081039a1734195884e88ef01ac12085350abe020c84d889108ea11dc14e90650a761a7217ec33700d60904765855f111e164c34f868d05fa1bb423c909a8de31d84a598b030de225ca376c019004e1e340e4876d0cd90bf677182fd038d17369c680791871076e3b69357041239c40ed85cc8dbb20ec38c44db9a2a136c6f346d392d625bc366896c8cef28cc51886d314190d664a389630dba25a213fc37906620d6433b827e8db71bb436d897284ff0de4408427584fe09d448b4a8187de0164460803d00f63eec0de80d513a929de390945b0e3128d600d941894231b345194a0f92da25ac372894888f311e420b9046928b006401381c8923f41d403546e7816200aa091c1230dce28d43778a108dcf1ba437386e1141d23ce13b88f292370fbc218846f075e16c426344bb87de16c425d48c18cae4fda448c3ef119517263af82650b91223e29e806a90f7419408948558d6e13ec38f434d9122223c224887a866f40d403542ed85da0af41a68edf06710bb619b833505da3b7a34ec69f0b2501ae73a806a889b038c6c5413187b20124098406b80d6004a1b6c35f0cd905d611581a9049a0db2035c17500d201ac70241098d961412035c17518fe11340ba810911821a8c075820510aa426c035822b16421a12035c8c107de157c465806b058a0b1c02f810704ca245a035c855213611a4235829f0d46247c01b911b00d6441c76d8079122a0234479873f0646123434e89190dd6246a342c21d0d0a3bc2035cba500f201aa34eccf51e4638e2226c17518fe04240ba822517e60424226817501d600dc81d8088889b05d463f817502122fcc0ba82251c5600dc044874519de1e241f7926b0d3a34f4093844d0cf6212611d8b5e8d3b157c2f5922f04de017c1a48523847640da0bac1750025107601a92a482eb0424034869d17ce05d434e8a7682eb05d488d83ef0d3a15ac037810920aa300c14f846710ce4f540b4841d0b9e) (ReplayFast.packedGroup 6 0x10c4af80eb0bd60c0409c8211196a446490e8ca4842304e4021821102a2134488c816b1161134637089468423134c1ea804307ee3fb488c87cd02363c8c68941399ade334426b82111b9e1b845ea80e91fda046c09c93231a3d0c060758cd512be141c2f580eb0dfe0c046ba84db02a224343e5816a8603257c37f80eb0bd635bc6ed84d10a0e1f2c180495fa7e61bfa4a6cff719a9252e00a8da0928f00546ea46ff81d631944a585eb128e03ac37f951309a60f544a68bb48dff17ac4a3894b0dfe257a45fc5d3117d257e1ea92fa929b00bc570494b8bd603ac6fe8c650afe19c46f4494781d637f42f58c5f128e35bc4a58bd5129a04a445280e30e7e39f486b91911a3d25364a385eb01d637f44a58bd51ade317c6ed91a30e7e3a049bc8cd0929735bc62f894b0d361bfc6e784d707b610b409484ab1a3e04ec3f488fc9297317c4a4c6711bb5251e0758dfd0bd6251c2bf8dda928f117462f84cb242925161e18638875b19541d6491fa7560ecc01f892b200e0f1c28c88cc917f22fc8e6491b8f2a204c74082b891eb275415a48c9802a306a45ec2471cde0cd2458c0e502190b1e16482c7243d05de0bb8803001650ba3b6c255039514ee0008ea2894f129c75844ad87c61db2075c53b095a03ac456c0151c3d223e11089e08a7714ec370888e9147039c0728bbe911f17ac07584ad09a60f5460483f72602341a29dc53b111e12b437f90030c72397a448d0030c71223e2568c9901d612b42f58c09005e32aa446c6711c9921de12a89fa90b30884451476d805e22f229dc0eb095a32648d28e4c895b1db429d8b31095920ae8ad8cc4895b03ac25693f30a75204630593ac8f5b438c944478ba2b6338a3b6c53b15b21db2253cf13094e33323b6c53b0eda03ac2f593f30bc208144598507117e276c7fe92088edb14ec07585e10bd60f543b68fed095a134c4b1849324fa1494953476da58614ea326c01518e514ee2f580eb0c9a14ec3c8801509a6456c60d464d81d619343b685e10f16117e22f8b7e8f1731142f08f6c8c9b193464e876d8bd61e44075464d81d617ac32687910bc208143c5891c8c9b1db407585eb0f5a13243268c8907aa178426492110f9e1174439913a8c9b0f5432692108f5b03ac2f5879119120f542f084cd08ba22fc900479187aa4c823c5d0e317191b6e02c8419082a19a4015457f8a0205041be86db0afe49123b0c12f23c903ae0758e3a8eaf088497140eb8bd603ac3b0875713e21e2c5f947578eae31fa3c5ce2b0daa33ba3b6d24306fa06be280948d035d1d8607585eb19de1d5c63f817f1e3234f43708e2b162a38123abc63319dd1bb69d583b300b24d843768fbb03f91bb602c88931dae1bb487b473b8cee24aa393c03f27a2183c80341c7838e31b2376c1c3037e088c4564171802633bc01b81708db7140434d93ea8db3381421689af1452113c51242778c22372a0afc15f061209da33bc2471159175e0978f9888a719dc63d40eb8bd61b6c04085d708a61bb48518b491696361c5f980eb083e1b642128427226e11b43ab8d3c8db3361c26b850717e61b646c340eb97e6361c074927d0a4a1c9c98280ea8e4f361c26b85071c562fcc6c380e901e245d2075cbf301d6004c79c8033282e1cea229c3b927a2107c6c38bf308a638122ebc6db010217ac37690a30e4e01641d993ab26c23eec54c88931dae175a393cfed1c0a10b46c38cef259e050c71546e1a6c24eac7628fd30dc207f2376c6db0bd63fb40a185070dda258a36dc5eb0db631fc6c38bf31f7e1cfc740937919dd1c4e074926a8db71bfc36d47058ce238aa37fc3b311364d842d381fc8ddb135c2658d828dc306fc42246db8bd6361c702913d19dd114e9b4842d0f7e1f6c22946d981d203c4472445381d2135c22946d58092403a355c785035228f437f91d88d3f091c46b468d85fe03d233bc00519d50c060b58301121919d658d87128ce74c449db466faa2233aa320cf2f000918ce1f1800485df286c177807a8c5308b41178c508bd737c472a8e330df23402058c0591dae02c42ebc1c321ed14ee1d9853a8b730f6400245a7807e01641d9902325263eea2c5c0f904f114ee2f0895489cf09740028ce0895b1784234c5071166258a15cc22f0baa156412a83e515122b547518f131e52333498485a703aa151c028834b0571072e1338a00835f1a6c7d1804506fa18e4922850108d611a479587211fb606bc41d8ecf039512461178de4875f4b0c63e8ced06df4bb4002435984de017c11b8fa30a7a434433742c19b6631dc7d78dd882134eac0fe9360818701a436582c11a220d649a3836f002a01a416080c3021212449b08e2081870dbc03482c106b2030c0848491208e08146fd828b12390dbe1ac84ac858301a41ac86cb05820be43694359818601a413d43058a721632160c6cb00d24dcc75b9247060a19747da92631b6e0e4416082bf0c22005c1dc84390a3e0eba17cd4430d39030e1b783590d9601a411d879109b2030c28582f886df01a41b780c386b21b2c26c80c286b31b2c03485d706b2162c6cd8b730a76139c6ac87ad1935162e1ac85d700d2162ca8c91151b36356479a8c0a8b1701a42eb858a8b1f04a40958c8c8b17326c3388e4e86b3175c034817306de41340348359211231221acc6cb09b214141ac455580f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31fc2488cee81734fcc05c8c6500d61b6405c86e707fa330c01a824b29210ff69d585250bba46dc3a38f71098a1f3c94e83fc8dcf1b6405c894b00d61b6405c803704620054a488cce8db302e46ef46778e8a1e240978fcc817301ac05c8677262624aa33bc5df0e7505c61ec8c20817305c432680b882e302e40358013212e3dc43e785df1dd102fe1ec83d5183d02e663f806b0bbe1b9c1d980bf1c561b640768141007e05c41cc82771dbe49c49d78e051c6610b45018a250172270a0b8c06b0bbe18a433b86e7076602fc7158141006a05c236cc6e7007e01ac05f83b31c56177c314867702821b6437f80128db31b2c7da839904ee4ebc21b86d91c651bfe01b83b30bbe05c67028b49169605c471988691e9619ec4e28e3c8dcf18a403585df13d502fe314806b0bbe02fc63f4449825e19fc7e888b70e8a0efca524373849a508a05fc4df116e0efc90a406ba7e601aa043c5db1a1101ae05f844900d601a40438dfd002a43bc1b98c2518f2328c1f683b3119a4eac12a8e6b13f50dce68583011cc1021e05f806b00d204244a3806b00d2042422480bf00d601a400a84fb02b6021c1b984dd27aa31ba1b9cc770eda306a043c0bf00d601a400a815b08920e2495787cf1ee200d41b9808687130054710415b8bb63882035c0bf089201ac6fe8b230712335c59580151bae0fb41d988cd02b60a046ff86bb262e4dc412d89fa871301ac05f844918ca2c8c6fe894700b20fb4460815b21260e2466c80350e810e264a383ed16460164460815b006a424c5ba406b817e11240358b4d193222b472f83ed076601644668543050223040ad86bb262e42641c48d0d006a1bfa1c4d0990b9221dc5528e5280d702fc224870500d60e241f683b3050223342f086bb0dce4c5c3cb86f9154a30723cbcc210bc21b9c27d84dd1402095464d406b802a306c63c83d900d631dc3cb84fb002a137445f8463056630aa035c0151fb230ac0358797954a31ba035c01508f61374211806b08c62732382c0bf002a17842dc87970e0a33a23cbc449017e16e42f085eb0e0b0ecc7de8747098a3a5c292889a8dff0f5c52b46e780b20fb446083b302b622ec3f845eb802a17842e48aa519bd172621184dd140916761ec915e88fb31bc2dc8cde8007049c78a80030f910e2637c8c24833f0ea440a86e6817f4fcc05f4125824a34fa05fcddf18fe02fc22493d5033e11241b9812f1c610dce27d837d01ba01e20cfc0bf08924f540cf434380d20c042318e0907be014c16ec42321f248120cfc0bf033e0c04677419f8a7601a4679904f1c1102fe22480bf1bfa317c0cf812f154a376a0cfc449017e37f462f8de1033e33446f183e50ab208a401a9359114d0ae680a839885670df427d80dc833f2c84591815b033e376c3db814718be37846688dcf045208420b2c67b1dc9056e27d83b302b6017473f828102c9067e7ec8d1f08c6317c1be8fa90cf6108c81240bf817e31fa0adc6b700b213ec1d990f71f76017475c843506e502fe71f85c9017e1bfc72040bf8b9211240cf80bf0bd611242e4819f02b601e415c87471f79056e1be80bf045e13ec0458747098a204c3828aa51c5d02fe1f6859d19e604bc05f40dd82c204cc0d040bf86fa175455a8ab9045e13ec251817301161d1c39f87430e8a131473e875b1b7e3a6433d86810cfa1c8423e8ca908c600d421180a7203a3cf490a80bf01760d0c16e844701ba056c1c4876b0f361ebc29382b288fb11ec09991e7165a11f22cec12f06fa08bc27d808b0e8e131440982b90b3a1c166df947f1e251676117808b0e8a1e243a1875b06fa13ec6a08463006a108c0538487017619ec06c8721007e0ecc8e590f685731cac3c08303042d067e2ce82b9033e17ae5528cea833f01e40cf42b989f64e7c239816101a2114c4a284be833f0df411784fb01160ae438282111c5e051c2338945248a05040cf93cf097d0ae639f8e810e8e204c3ca82b88b3b04bc27d859d0f2e17542f5459d845e022c1be859d0bd51e5e09982670bd64d644df42b99c122cdc59d82b88b931e5c22488b100b21adc1f8803f076623347dd85491c56414444d85c907260f342b387f104f122c61be8fa90d36114a3cbc4490d6e13ec3cb837d10aa3ea475c86951d7643da3cbcfd90f2e33c47038b0b1a7d1e5e7ec822f06fa3ea433d8cef247234b4231812701163c3c3a243a38d6e13ec1ef82110116051c39f83a310391c1612a85590baa014c79492c10e9a1a9c0b68c530e391bfe1808cf08bd73904704923919e516763a38813098a1cfc6df867b0e3a1a9c7898cdd1f8632a2229ce2d1bb6380467583df08a5166659c8b4d00be2adc91c8a908893112409e909e889304e403481090892193463f844982721664224859d0afe37f22cec069021215ac037801500d21f142ce8e1b1c3a129401a821d25fd167600a8e231c4200d4280869709a6176c9f193c100f111262cc844902710e76269839c88930054224853b1c2d112600a853b0ce2383a221c8e912c21124221896b1d9e25722ccc5990afe38fa2ccc7051c6514ee01f83b326c24eac02c85390852105436d83c70751136e01b90c4873b10b42cc838708ba4f948fe87bb0fd60e742ce84a889a30f64a6f430184aa0f942ae82210f2e229c3a6853a842345540454139827203ac6fc41398dfe) (ReplayFast.packedGroup 6 0x4e7c6bc9057015e3f6c19fc23308e6057c19f939e874717bc5414353a026469461042f38906439c85c42dd99ce01a467242b5997a01a465f41c786061ff20aec7df2a91049621189a0817f00dc6d792c881730f64412406b8282119c43484f507e2334c97c4003a7e601ac1258003017202fc448864c817f02e4001806b04964fcc2e780bf0566049429d806b0b9e4fcc00180b9017e092c1598125008217fc1a9891e824b005407fcc6f183630ac1ec89f2817f02e400193f300d601042e780ff00b20ecc29d891f0bfe071c7dd842b017e318421183d2817f02fc60e86f9191502fe05f812513e630c2092c4cd25721f343e393b7024a055c37c8c34824b27cc60a40ff80064fcc32680b9800601ac12585cf017217fc07f812527aa2194448803500f21f1400a8dd309a64f8a092c06b01fe02e42ff80030b9e14ec00a85c91ba103fe035824b0172000c00a80ff112238841808ce281ff01ac05c85ff0a76000c00a806b0172092c9f985cf024a0acc25c80ff07b20fd2092c003002a01ac05c85ff04964fcc02085cf0f8a04940ae84b907e9049600a812509a6385a092c01525763ebc6d540b9800601ac12585cf01720ad409285c91bd10ad61be804102821a6c4a292450c722a941e4846b084a14049e088cb0745049600180b900d201ac12580410b9e04941a981c7056a39541ea84d308390ad62e487910b7233da0e3c3b300b23eec449803f086a0ad2092c003002a01a4035824b27e604947ec88ad097216742f5412580d6000c03480150b9e09740928e11150e3862092c003002a1e4427340b9a7e601ac1258069024a247c05c8947000504961be82f28173000c00a8069146e01ac12585cf0172387c09285eb07b25042092cdab0a9e337a05cc01504ba387c09284d30171049600a8e16817300547d7882a80074fcc63f8ddf017201ac00185ff024a20bc704830119b90496035824b000617fc34c80b9024a4f5443286392006382459e8cdd1c0634f403c868504aa1afa092c06b000617fc05c853b1c09000e05c806b049601a40018639154a400c092400385ba01a405c806b04960df401f80410b9e000c27d8fd90d6e0d4c1108cdd1c0e38046968491024e093433d808b258e1c6c3a381e7107613143958f611d2d000e034806b01720b74110824b06fa00fc2e7812500b20ecc1f78fbb119a16c40018ced1c6a38a4248855b075e19ec23f84c9112a1c6c2928b2d072d000e05c806900d60b741108041038e19bc1f180051c5a000c69f41c7a7e600fc0e3805907663eec21a8893056b4e8415a42f382821a6c28093c105e50b7616e8e3307e201a405c803f1c0a0ecc1a1c8cd0a92401a16ec0690172128c48f812599ba190470340b9a7e631fc6ef82dd00d602e42ff812527aa38ca092ccef00d602e42ff8125073634f41a18e2a81730b74035824b00d202e45528628824b0b74035824b00820acc9bb8ddd017204940ae85fe85bb0b7469e8079014e182467743a39fb6459c0d08ffb10d64f4a179c8bd048e1c6c179833885bb01ac125804126ee0b740ae85ff017225220aed37702660df434c90470a7a0904408938f27ce0ce40af815d28c50b76035824b26ee2524092d18319dd02e6034806b04960df40208453017218fc31784fb0d6e04946788ceb1576526c654822f08c63f44211882d0e8a051c3c4881d0982121c238846f24a219ec596871a824b01a402983df024a08bc7168d3f08c60b72092c125074518fe03482b30c5102e60348085017238cc31f83a39fb233ac03c83a28c7f01a404280b919de04967ec8069074648e40924453810a0e6c03484530442421c337462f80d218a671a923919d9000e0ab80028c0b005470745e387660164a5187d326c110d61d980591f76224c04181c327550d4e1d980591f760fbc21a82810d760d4a07fc01519be137407f45998eaa531a268c1231f7912ce2c183ce88fb0f542684443849e34221a9c05907de230401e88f486571aa4195427b845e048c044424b8c0a01a430141238e8e246c39f40b98c5208ac6dc406b817201a4084806b1baa00540358dde81ff00541ff8c1b2436339a035c123017201a4035827b01fd07f6317801283eb005463b8a051c25048e67780b900d601a471e825500d209ec21940ff802a099c49d824d049e339a05cc0b91bf202e403581230dc203fc64c85e31a0e0f642748aac824703fc05c88ac81ff38ec05cc0b9258602e423e80ff1646048c9b093ab076601648118fd303fa07d47dd86571dae414473f4123824603fc4a341239bbe03fe05c80ff07663f4c9d581bf0446249207fc0ff0e7601aa07fc06b08fa02e4125867b028221a42ef86ed0cf6050443487e9007e1b2c7da85df096603fc0ed896b0d9a25bc34e865306a606642cc84431fe103fe365849d02461fb407f44b38cf61b2c26486e30dd61b4424e8a130fda28e223ec06b08fa12cc33f8de8896701ac36584b30bba25b431f847d128e12ce6ef847d817200fc03586cb0bbe1bfc373867b0cfe1b6423e8059076613a4259896288fb005423e44b38d96141436983ed09660ea2373c06b0d961d0431f86e68e8301ac37f873b89d200543c547058a7e1a9231fd3610c7e03e435246ff80d6092c33f8e2a8497092c03546e78bbe25b236ccebd1dc620fc75b90ce87fb177c511424b8bbe)) (q (ReplayFast.packedGroup 6 0x25a20fcc015005e4ac466f409d86a6030c0b8817d002a027467183f3002a00bc03483d91f4e039c941919309a613a40a38e190f6e389a0bec3f300d207e4104817d1a0e32ec11480e909d600bc75f88390e861d147b883d50fb23c043e78d01296e342c3db91a9028e12d408d818882fb017c0fc820902fa0fcc034802f07b24ac426c83f300d2113407880e709d2212c3d28d9e82fb05f402483d9005e4ac457a8af904b105f61ec802f236e08c439f817d290e20e474085dd09a63f046ce918b1b2908262828cf883f30fcc034809d03f208241d141af86f217bc0d743a39a0e1b342cf420987e601a410442a79f46119c1f784f519a605049d78869084a3d2c34792f91e623f6c0138fde8413341c073928309d22a9472f41f980be02740fc802f1f4e3ad468041f983f208247d3802f1a1652d47ca41f9802646dc7b887cf03f24f845528d0a83f307e48db409d813a0fcc0348e4c813b0a9c1d181b3005e33e45ab8b531c8a027492643a3805e33e4722801307b20fda153c02f19f20f64024822907ea52447284171818605c46109543188905c60b88c210da6039c1e9417182e20fcc148c069193105c60b88031052108267d1804508ce13d41f78cd30bde184c1c191a90d6e1a1ca1684311d723f6c41d820925dd0a4661080e703a6464c78d8249028e17741d18c9c840310b488941bb84761a8c0a081ba8187030c100827f802a338a100c3f3002a0804326941d1c4a3e6c1488db284033e9c23441f995661d0a061c0c306a6017c13f820109ce33e46848467005e0fb41eb8d070c32087432b80451f4614f486881f9054e42441e78661204e19be03c884e8caf4f541eb8225214a32ca30cd1651072077435c44e786a6030c100827f09ce507430c41f988ce13d466981f88c3300bc30c92b11b3518669ea8e5c8b23039c4704505805e4ac46c644e7866e074a148c22510d9080613f829104023422153c8c11556011c8d342919f4e09fa12cc22920de49ac2ad88a704b2095c17380e10efd09fe13f8c2083f313d40228237208e14f41538359230e409c14881f303f2068441981a484ff507464d40c386a6017c13f80c3002a139c282820119cd141600a8505125e386a282c4d30b3d139e061801507e6139c6728ce11f361a2c66244e78186139c00a83f31c32386c7cd905b1b59139e26980c308fa141423e8adf07f5030e06188c908d300544978c768187232427383f3009200546388c751f36313c01980c321822022061c23b094a030c23444e7802a383400a8cdf1c2639dc926427f86a6017c13f84e7005e164430c94bd1a091866017847d195d16467d384e68a0b173c017924d09a619ba273cc2108fa012427385d3192a134ca9d44e789ce01247c0923489cf24bc64a43f789a6477a14bc02f27d109fe14b83f704fd0eb632b83ac87ef0fcc2e78331193200bc2e7847d1a0e1b3441c821d07ed0cc611d861927ea4fec3518505078a158c27393b9162e0504285829384760deca5c829326720cc213fc5cf08fa09fc34243f78b220fda342cc8b005e391c67d869d249a19be41c821d0b2109fe11d85cf08fa09fc33783f684ff08ec1f984c9116622a41bc86990e421c7441d827e8cdf33e464485cf0b2117168cb86dc8b231f4438487cd1d0200bca6745058b2a4f342c894010932139e37391868187173c1f98c910186327219bc25b1c9d0a5e14b83370dda1a1423e84d98dda113601780e7233a429465e4297866e3934226802f07e61bac95493770d8e17ec368847d005e459410e82971a1a340c9a38d0e889b1aec342429383823b7ca728292866f113423e83f309b2128408d8f7d0cde132419b932d06f617d4a7d83c91da11286351823b0b8a142c25044d98d4608ec23e837902823dfca01924b08d200bc25084c927c60fec3e8870909b243447d1853d20f21bfa26cc30b00f1128625088ae86174ee41858427084a0adc1619107259911a60a086a30cde132426c8ef109391136644823b08fa0fcc1fc87cf0f9a3dc47408fc70236139c28388b308d217d499b89690a0a03c4472844d0d5204a46c845059c96364c9bc8cfe89cf08ec1f983790d2e139c45485048d2f410c99b8699066914161bc84e70a09077626486970bea503476181dd230e46ca37fc59327ba230484844d9952e136455146ed89a613ac6cb46eb88fa0fe43e78f710db90a5e1fd87cd1d0200bc0249249052e4b2a250c49d09420f0c77886e787163d0a282c47d07e6141467c804916e24a0a370c65115911b7603c8fc6894b17d425246d389a63242368c4d327d2340a366c4d31ca91aee2698c928d3b134c7234685961e308a337c3ff0fa21c2493a8c208c7f49d4611435386a618fc5ed4653912610e423a81128c830fcc2e785dd027118fe1a9894c8c5f00545f3433f8a7a0cfa2cec25b1f2d0d4e1a9859c8c533dc43b19427234118268238f53064117ae2b884888b933dc4a05459daa5616722dcc009013d16768d28b8c889308a4224454f979a0ab62ae82ac89cf08ec34c85f50dba0ce2266ce8104b64c9487444c181e2039446844b99e8611fe29c847e8923416c00944878ba62c4a23fd091069111be8a7880888a731dc8268e2486a73fdc1a9443580360e5220ecfb900250fd62ad82291f2a229c39f82491d0243241d143d3806246721d7c16108e6) (ReplayFast.packedGroup 6 0x3b1c80893d08357299c5cb8a6309a101360e9804c82ef3a042534175849a05dc74b404d809a2e62043c4790271013602680870ad617840ba81ab040e0f4c0f68fbf1ee21f3c3a1875b0e121d1c262822f005e087c1fc948707fe0ef41ea8ac71586132427491b11a02039c685841f1fb2412a10fc087009a00bc11785e1290e520a103c1ed010e01347df8f710f9e00bc11785e1290e0ffc26e8cf88357021c02685e103564b840f6c175009a021c37c8c2083a7013437c808682eb2b640ba41ab809a3b2404341758356013404385e125d2438c009822d00664b2c67c8cbb027a06a426e94391bee1f3c1b0816d0ef21e140ba41ab809a4ba404385e10f5905d679391d9036e19ec4a7413181f210a42b48417079d048e3aa8846811f048c7df4087802a021c5f3813102ea168400a808707e601a40478e1302ea4fcc237408f811e024c0ba408f82ea021c02685db002a023c39b8daa811f010c2b7811b011d05d61f980871f360fcc034804d002a021c0d58c7707e601a400a8db3212e05d416e41ab809a021c00a85db164e1cdc627408783a639d404341818b062482043c20707e601a4043806f035611f40c08275171a2af402641ab87e60134137806907da119c13381ab208e060413a81ed04aa216c49d83cf0c06461c2798cd283db0f5c0268abd16f506ae1f98069009a06ac0c081ec835701340d583f300d209bc133846707da176c5cc825510b624ec2598920840f09cc049808707e601a40c0804d040e2e745e7828b07b2087c1268dee840f01345cc8207002509ce04383f300d201340c0827507ae09cc55e8b8884e70fcc034818104ea09cc5c64275809a2e743b38b9084e70ebc02641ed973a2e445e7828b10c1074e0438c088357088410f8b80830301342ed8c0a810f021c098c04d03da341a07bc1751d7d021e026826f07e601a413380f70126438c1028905009a0fcc03480f7010e09bc049813121c6099c94481ab13e206020d5c04d04de024c102891681ef01341f9806903560fcc026806901ed060612782b481ef30845938d08810f0fcc034804d01ee060484e811b010e0d4c912856f19f1021e04381ab86a6074a0c0c04d04de081487182de82630cc404340f7826201341f980f7073601a4022853d069e0ba423e8a6c82630fcc034804d04de438c102813104ea08840d540f787e60134137806904ce0e6c1398181008a14f4823834f05d20fdc9ab80f71d9e110c1fa86030d960d4c49b893d1272236431682eb0a1e14aa1fac26f07e9110e82383f300d227a21fbc26f05bf0fcc034826706a6245a0c0c04d21c609bc102818084e70fcc026826f00d20e6c13981b3008a14f48239075069e0ba41fb86030d9613ec026826f04ce0d4c49b8917126a14b49ab8ecf0fde24f441382df08a224b495a88d887ef0fcc026826f00d20fd6133835312750ba60d9826f04ce0fcc0f38353126e24ec29686030fea1fbc36587f9104e151c1748939127a3b4c9b34353849a110a1a7c5db010e0d3c72783d9005e223a139c3f3009a09bc034826721c6081448b813107464adc48c8273035609d6871826f04ce245c1a98442826309bc133808704ea3fac09843d384de1abc12390e320790ebe8eb926c835700bca4381aa874709bc871820512390d4e0248d7118b62314646434f8bb6326a0d5cebf1ee21f3c0438f1707fe13740d54331a6be004a153c14104761a8ca018b351436297214cc0690476292214bc361053107ce13682cd01ea0d3a0eec1f326b906ae1ec83d719f901360268bdb009a07740d58cd507e60a5c0348df907e601241ec829700d20a9c3208984854f020402f8b251e9600c47fa92b11ae90a5e66a941d1bf5096612d8dfa83bb01340ee8cd504b20fcc0348df884b33e9c63241dd809a335402681ab03ba0a5c7d1805f283a37fc5978258852f31948498296841305049d741dd98ca12446fd41ab809a0d4c6f440b987ae0ab2026c04d017218ba0bec1a9044e3f9401c8728817301341a980b9008608e45fd40b7829202da05cc04d06a6017c05c817d171a2e641ec90a5177905f65cc8bfb171a05f41ec83f300d2300c6048229006a51620bec2a703560fbc1f9806918063024538817d0452140484a8bab010611b49e091ad1f421a4c2b28b6a83570fcc0348aa502fb30240098c0d006e08c4a4840b9809a2e6402f804d06a62fec0d5817d171a0f64a8e83f301720cc410440b9817207745e04331825201e4526866104bf461c9dc4209823612820becb8d02fa29ec60782090e1a2f3c7d182598a7a1192104c1dd272d05f65c683f3041205f412c85cf0661096612c8fa3046e14f486884a513221f54409825f29a225d42ab859d14fd097e534897484b300d41ec825909a64f8c4b3811b00f208741bc86a3066a0c2ca01425992862f220bed525180a05f491a855d04b611b43ea88131f2e18e4608420987da4f541ec95250a9e26443e78f71215a0ebc5d641ab809a06ac5c6417d981e2eb4602952502ae096ca4a404d809a0d4c0be41f9844e1aaa0bed1ef27e633e4aa18d8c82e319448c940c380f23e6204ec149240d01360b8801507e6030c034835302fa027440481f921ea339411484eb07e601a400a8ce5005e165c75f88390e8e1d0c7b883d504ba1cac38487cf1eba4f84005804d19d244bc35b84f304be))) (q (q (ReplayFast.packedGroup 6 0x77e1d983ef068502e604d83f3001a01a400a8db1012a20241ec80b8812b026c1ec804d07e6003403481af0376004c04d91b71ee21f3c1188037009a003400a82a91c1e025470b9491246a388c2e7857e83b70524a3440cf80b20ecc7dd80cf07de23342a483ad1f464d840798b6b004e4c2a05bc23303f600fc19480b704c6098436c81db28e62b44211844882f30f6440584c51e0a1f548ee808b02f20fea0ddc3290492156c1148035114d02f602c83b31d26247a05cc381002502de2f7917e81370fcc006952b01360a42050c0b706f2184c27d8ace81370134a9580a107e60aa4006809b03da02e40fd81bb153619341d9805907de3eec87b88cd019e152405e85cf0dee51741bd82630b82078c17f88cf0e3e070634484310a0d02f602681fb2a56193487b80d900b20ecc0068fbb085630841ec8c45014209bc1fd87cf0fa21f5c77f87590fb21ddc25b8423270a063422a912b017a053c1b440b9809a0fcc006806902b602e2080c4230f5102e6a95864c81370134a9582a9001a00fc04d81fb04660ca405c827d04c609840ed8a9b28e5026e02683f3001a01a40ad809b2a56308412e81bb2a5631cc0808c90813706eca958013184231cc1ec838700a606a4113803922f230cc3c0939f0606029404d41bbaa56028464441af9f56056e1f788cd0a923a72080c0530ab63e7205bc5ef07061adc27d82da8143013405b8fab014103fe0fd803f065206bc13182611f6a076ca3940b98bde292a05bc3f3001a01a4026891f0143013401f82390c9902560a0837907e2119c828820909ea21a42138425166a334c06592f925de03b473f81ff004e53142a59406801b09d4006838880df4d849d590f70a6e0142006c0150019008e11d86a306f2050419c80230586182c15b402384761a8c1bc924b02820ce418581bb084e0282006c02304ea01bc006804d007e161404a406f809a008c88a827507ae003403782a1059e0b4c547826d214a0ca4404406f8046003413a806f07e61a8c11d80b7101205041bc940305da3b7c0e082bf053102de1eb90a5009a4454639406f809a498c2128427222a15ac03786a304764fec2c985cf0ac615848c38ab1151e4a6c5824051876600fc02880b72692033c15f85510bc502de02c94a3075241041e3821e8047003456c802304ea02561f9804d00062024a858c72804709d470f8275016e20240068095009a07ec00683f302820de419488350bf61404a818aa526ee008a050c3790282500c4348a1b29e60ada04ac0a125e60252050c04d1e32306c050936e816f09d470f8275001a02e411a800d2a16174c95787cd0fae3a043bb8c1b016e30ac547804d183607ec1549157028e278a05cc04d2a1602e48968ec5043a50a42e992af0fae1ddc07f8cc5016e345a07fcfe519c502e660d93bb01430a2c3e7409595163312028c81522b219a2006c2750c0a0254028800d002a0fcc02680030ad609d48d2845280a3003404a856b04ea0fcc028801505b9014613a8e7310120f6400a8051014237640ad81f505fa0b02050c809002a014463b8e7301421c346d940a1901200540288c77025a0f6473986090b9e4b6a028c015009a44543b48dd91a6a056c298400d84ea025405c800d19c60fcc026800300a208ec1bc804d07ae4ffc1ce926f1a1634042e7932d20b21a6415992bd0ac60a4a028c0510f9e3dc47e887cd04ea025405c800d19c60e1c1f9804d00060f5c2b5806f0aba43a41129163158e3404009833f1959014604a80b9001a0fcc02680a10005003600a83f3009a02e4001809504760de482683d704ea00342e792bd04e631ca006c0b9012a003458983f3009a000c11d904d04ea00fc62781fb0a7a0ca407f935d20ee4e84136400d817205cc1eb84dd07f61f3474087d510261f3c3c283d70aba06a412d84cd22ae16a404f821b0cd600340289163060d02e604a8275017239cc40483d7020200540ef9527009a333c60d931f0ed21f3c87e8ca6820320241eb801503be0ab440483d7002a077c97587cd1d021f3c3ac804d07e61da408084ba83bf176c6ea40b984ea202404a827f009a44541eb864d025a02e4a9383d70b9e1824009409584ea0e2413a88ad04ea025440493f3002a09d40ef84871835077e26e8275012a202402683f3000600fc95987cf0faa1f3440981df043a07c4145804d03f63a042e9855907ae0fcc19493cb049217ec7c69249246e1b2c00680512a660d2c9f2815908c221020f8d2b30f9a3a043e78f710ba600541f98463286254cc003887310de417457285fb09f631c20efd2b30f9e2024026880522c20a2c29281fb036609bc1bc82330652077c9c78923122a09b449481d5067607c2145c78507ae00541458a8b189d025615a84e504ea005404a8dd919ce456c7124095802a0ad42728275012a375c672931f0f9e1f343ac8e8102031bcc7514095802a0ad413a82df19c6174c2728015012a1484080409589ca4acc3e78785002a174c1758fe5043a0ba404a42eb90563682174c1370203456c08042df8ba60f5c00a82b504ea0b7c667938b18350b7e13a8a8b0c990ad615a827507110ad615a85d304ea22b215ad52b04ea0f5c156c4e525761932145c25b055a508c63a427582120132139c2ad0025087e15f89de840f432c01541ed89ba13ac62041d3876601641f683a90862) (ReplayFast.packedGroup 6 0x3a848a3409f82fe07fc04f81b886b317dc1ac409f813e308227ec14724f5027e27e809f0b2e143e1f383b11ed2011420792970a6e105421c82d10aa2489a27ec4d1013d0e964938c72813f0e9412d923f07ca027c3a787091ed62e32266c4fd29f10e96610850f007a05cc2cb84cd27064b4476982670a560e9404180991db2095444b84f382a213ca295c3b503dd133628784cd18e614b463244cd899a143c2cb84f104ce41b42f98c6504aa1f7464e44cd8a1e165c266852b0a1e0edc892892718ba31d42ea89548a5b129c648452b8a1e165c2fe84fd04ad12ee2fe84fd07d2119c66983b71ed235542128fdb0d6a12ec25e450f83f600f40b98597044f0edc749807d003a007c04a89de837307fc0bf81b9044d14163d58c648a0303c427dc2470d5e235a279c149186113ae2fb936489d30ec489242279842089c0b98b8d01d2139e1d890b489cb03a48a68c5489a717e49d34227844e134a26ec9a321da261a269c4d3171a03a426cc03325a63242269caeb189d089e11384d1876207ba113c22700250a8e89082a2844f31cc5c6803329261ccc85441b983fe05fc0dc8227184113361f393c3076a102c27e85fc844f13340098aaf18c906e60dc8c20839b13c455f41b983fe05fc0e684d3037107360bf84d103fd06e62cb83b7007e04249d4833d189e31d42928c71007206a4113914702a21e1c0e6877b008e06e2268c4d10bee08ec35193cd102d1346029801319320cf40d4822709a23242269c5f7278631ca268c151039913360b9859700a231ca25dcf0d01a649ea18bc053062d12d60d481cc83af075c25f44b3a9262d42253d4751e5112962ea855904aa014c79492c10e9e1a9c3de9261097909a627f949f04d24cbc0d0400d801a4d62250c00d1cf1041e0068106892300347204487801a38f223ec00d14b111e60068ada88df00345a74469801a320a229c00d190111360068b868887003461f441d801a30b21ffc00d19090fee0068af087f3003471d43f7801a2fd21fac00d1b710fce0068e0687db003471a43d9801a36221ebc00d1bc50f560068dda87a7003459043bd801a31ea1d7c00d1c590e760068e288713003463e4381801a36121bac00d17e10da60068e3686a700345fb434f801a38ba1a5c00d1c850d0e0068ddc867f00346b7433b801a34f219cc00d1a7d0cde0068d408663003468c430b801a34ea183c00d1a710bfe0068d4285fb00345d242ed801a34b2175c00d1a3d0ba60068dde85bf00345f942dd801a38ca16dc00d1c7d0b4e0068b4a8587003470442c1801a380a15bc00d17c10ad60068da88567003470242ad801a31b2154c00d1c010a660068dce8527003459e4291801a382a145c00d17dd09fe0068bb884fb00345ea4275801a36d2131c00d1b7908e60068bc48437003462841df801a36ea0cfc00d19dd05fe0ef8d8d03be165c0bf8cf917f60f94073803100923f2c3998e81066e027a0bfc1df0436165c11c817f033e33e47078d470dea138c72242399912077e10d823904c6077c62241f187ce02044188043081e0ec494b8643102a109406a843903e24494982885084c7098c6bf8cbb177a09ce0298dc700fe4a146ca4263988a427c94a8d550926095a0fac04907ca07d2028d2d126c24eac9d8851900a243da11cc9f104710986632934f1719097627f82579aaa0cf41db934d12a62544223844511c24c644ab4239843608e46108b8d1a3631cc07380311f961ccc6e382568473086c9d9823884af524c648423998e6355419e83b7269a414c648421b8376086c10fc00d1b0d086e4f881ff801a31fa0facfb700fd07c61f68467079d07b62718a08833f02041f3803b00b20ed40bf819e83c7183c2c541df87ce010c9818fec81470f943a6880f01463e340a386a71de5075e13484bc83830edc39341bb801a38aa0b1c4f107d2119c93d84bd02c63c3410440cf8bea45fa05bc0d903b5025611981fb057e0af41ba8a48809b0b3486e401589ea4632006c04d002a0ecc01f83f3012a000c02c800d016e033c7dd417987de23342a4805907663eec01f80811d8e4f4413c86db04e23b5c98a8a80802b0fcc00a800d00d222b205cc5b91e81005600a800d009a0fcc04a80030b4d005605c84eb002a02543c58dd4819f4a4c85f40b987e6013404a80031012169c00640b7801a013404a88448137095c04f4095809a00341f98069035e0054006809507e601a470f4095809a0034154809b012a06ec05c80b708f608cc0fd8ac7197608a400a8edd19c617741d9805907de3eec87b8d0b119a4eaca978178816f07ec0eb80b6817306ec119804d03f60254154800d038202e487b80cf19f1070656380ff19f106ee02683f3001a01a401f81df017102862f783790c26215405086951d7502e613f8095809a02e47d5809482f315241f985ef06f60704a5d4095817201340fd8095013600541ec855b045206ec40493291dba173c1198e2303da52ea05cc09b083a025604d804d07e60aa40068095017207ec11981e3076601641f78fbb075a43dc46680cf275615246c685250a7e156c1148ebb02f2173c2ee8e5106f651740e0c5c10e3e070453b417982f215e20f1c0b9012a005440481e31c1d07b601a94aa83c701340fd809b002a0aa45a284eb01ca24040a3814913c634c205cc04d07e60034034803f0172)) (q (ReplayFast.packedGroup 6 0x14fc29b8eb7083e03e4408801f06fe036436086a51faa04c411981c5257a0ac420293a10506173472c94212015033e23d859709f20fa427193c51f9e14ac2e785f90546033c292818300f23e6460440cf9e8e107c0c18c0d08923022064c59f17cd008e011816304c2033c02284ff035a069c8d6837909fe050459a8ee1034221ac06441a789fe165c287838b269a52149b981a7160207cc12d89fd13ee11144fc41ad89fe165c0de81ad118607cea7281f284c3008c0678f4709fe3e8c212837927da221ca778b3482c71ab41d88fcf0bf2008c2cb80cf02c6119c0a08268819f096c06741a7935213fc2c88bfa8193032407a40cf87ca16145fd402383f60edca428e9300ae35542cb81ed27521494271934d0d9e2c6411983292796199c13685cf274201e47cc8e4d1c3e397c72a84ff144d00360dc802307ca003404ac00305bd008e0d3826f00be06e400a859700460254067818305bd033e82f90470a7a11f414591870aed0256823841f046e14f40228fab03f64e3c067829320ee0254a39829121064e841548035025e3f2417684df0eb64662011c1a7037200540118fab0565008e1f2823b00460fda0d3c053070e0e6c137805f037200541f2859704c214f411b9075077207ec99f938f118641dc0d3826d059e4e84841833b0376157401a872c84c306e41fc823b8ab200d411d41b9802a07fc18b81b91632098218bc09f08f6165c18b832b0a1e31ca18bc1b9013e0c5c64c838707360f942ac8c91065e1174265842d08460edc9d492d907823c8429f87eb0cf619fc33184a9193a1a9c281937c8657165c2958c72862f138c13041b9813e06e458c9075278a0ec42c941b9813e165c0dc8061062e0de40dc84f91f9e03742fc8c9904f73274619842309be19fc13d43178a1e164a151c16108e60a8a0dcc47b171a165c1bc8233020a0edc9d48d5503f63a4c04a8329257a521429f8eb7102203e47c885b706aa32743528335036a0a0a0ccc3e5037103061db85f7102e10441e2932d0a11005603b8014817f0ec49b292f5081501de05f8012802b311400a835d062e030403b8301002a0d7418b80c100ee37a40cc80bf03062f0a0cccde90b2e07b41db9409033237f426f8df10d52375422e83e5085a12a483987ea833317cca3b4077802601dc2828b8c80ef004c04f83e50b2e07b41db8c6504aa50242408503193a176403b832b18e101de2cb81ed076e4ea46aa934d18ca027ca0484810a0632742ec93730a66190c2d085811622101401f80f908521b0420b83cf003e22140cc80768b4332742cb8c91085a1aa4515866713fd120620885f32712099c49a427b88c6062c873848081830d742718317018209ec05f84e303060c045e1427b89c609ec28284fd89c62e3213dcc4d269e2e02060c015013e030482d8bfa8183368c5e3802f0181023e90485972736023c01b827b1bd208ac978427b97ae2ff452f8a5b04f5023e6e08da3161a2c240478bc6862f13f41ae8015062d167e02983e51812300c2ac8f9c862f09bc02f83171d1e004a2cec12f0c8d0c5e009905b062e2fea2c2c0e710f10c5e2cb940903da138c1db93a91aaa00fc2fb9485082214e440884c908523f5420c8e451ca2084c9d08e0f04920c5c6a3432f971a3264648832f18e513f61ae809f09fa16149e285f726ca164e5c68c9118e608069b4842301ce132c100458586ba13f400a826f00be17dc9e193c50b2e0edc9d48d55007e521475b881101f24d347ea86c106e232446398c9d085a1aa45168a0b0dde28aa27ec01506ba027ca0483e519322e342ac842309fa4d941d885cf0bf21ab417b8c9d1922150c35485a315c513f6211855907ca165c63983870f86324427c83e91f9e17e464e84df0cfe0f0422d846318660584151d1e70546130a25ac71700c90d7600a81ff00263a3c0dd435797a62fa452a8a5304f50a9e6f88dd50dea34920bbd2a10e8e1cfc4098e8107ca3c4c0bb8ccd0d4e13f40d5423b87ca2f2a053c4d502a9005623d817f002a029c009905b006e2ef45378a6b05be2f6c27f8255045609ec60493d528da300c03c86bf175503068718a4e801b039c0068878814f030400a801308f605fc053823b02fb13fc15340c1802a004c23d817f018205f411dd05b177905f668d84ff06f205040d08147166a036401b83e523260de427f81410342051c6048be70462014c25a40c188f605fc053d05b05bd008e073825b10f1005600a80130b2e008c10f8d7500a209546bf8a411d19008e2cb800309fe0edc69b841102822d0a00ac013014e09bc02f8023007e04ec236826f00be11ec0bf8015043e0edc9d4833d200e14746af889d00420d5a00ac46d07ca0de40af8639002a16141fc82db05ba529c354835c814f004c23d817f04de017c05380238d4608ec011821f102e17dc9e640a784de017c0538d13043e366419e8231212a3652053c14106f2247c03c80a709fe0edc9d48d55067a161459a81a1290a1044292934d1d7a0d7c2e780c10dbe3e6472f40a786760fe415980a7070e014c0be458b8bf23f3a2c2c03f076e401c30b8fd48b070fac034456f95b2027a06ac0d50871153e2ea83e502e9151e0a8830a8a63135c991452d82920bb211cc33121f608e2295c045081e0ec494b843120223da204fc09f19110bde1f383ab05ee005c94b41b984b6) (q (ReplayFast.packedGroup 6 0x102c25783cf04ce08840c0416387d22c8c04c90d327522f6a047c04d030a0034047809f08f603246aa8b19083e004c64884b702c505de09581638072028a064c1f5171902fe03b8c64811f165c0c2804d011e355458c8a09083e02fc0648f2900261d3401b822b1ee2530a064c0350252028c70b40bf830a023c6aa841f00ee00d40948df10147039496e408f8b2e003403b8185009a03c404780a3088a112491984330e9a11f47b89097002614f414e8fa308c9028e0fa807717b244f45e9408f87ce0ec42078f4326ca102c09f85f3042614241ae85390a6616048208f2b087a0afc1658ed902f60e14431404d830a028c02693a90a4a023c2a78c98811f0c04051404d81460134180809e809b023c00680f100ee028c0c281f50b2e13840268b8f0baa039422f92f511c901361f481f500ee165c02680bf0191023e03b800d014606140fa81ab013e058c009808f006e05da0d5c00d01e207d41f281ab171e2e2c2ac80e50256108c4269100835707d421981ab180905de0bb88a30a01028e03b80991646061400685970746028c1f48241076e0a041e7885700a2128c25d9124894701dc6f440a38746027c0c280770b2e0904504803501ca04a40518053218e37c2120c3a3013e01dc0fa8240874701dc04c81850b2e11ec1d183e9078e101e9d48d55281214fc29b8130878f07d403b8bda874706140fa80770746355420f8c651b4a37c21d1cb830ce22f62120c23b17b9061603b800d0b2e120412a84a50212061404f81bb006a04a413388f702760e8c3a68f7120d106161e38077001a165c2408255094a042423d84e1080e14f413389350a1a141c2518699048224fc2ca87030e1e1c544a0893d030a24c2252c597054303c407282a084d750941358483859a336a1e3c0770902165c12a83c6890301dc174447d83ea2fea224c1f514e111160fa8c02887f05449c84433825a13840a892331b4a10cc3a88f01087d10ce1f281510ce648ca213c26710b5101e15981ff00263ca40968e8309b50f1e2ff84330b2e4dea1d1cf290a5a33321acc1490a8d0cd61f48e9e865717540cc4329802e078a190c47b0add0a8613388d8818308ec6bb40b982522294048c15101221d1203bc0770652030419a80b914e20cac1ac8c08844f138407880e50331030619a80770172030411382a106520ec45fd8be7025a138411d912718121d3482385f706423bfc8ed4329866a02e416f42a180ee0cd405c80c120ea08ec604425b876210c419440d981d213847a440b980ee0cac05c93c903f6030411383b716323a4c03e804701b2387c893874d1ee2096c8e98e4c84b70cf41d18e5481730a84060822707ca096c01a91d30e7e1d0c740875b01710a860fd80c1001a165c0dd82d300de0a8412d82b307f23a348e282292a2a1d321e2c2a9299a0e7203bc07701810f063a28f0103b50ee65f488a3180a014c1d1c129218d0e5e1cb8bab21662f9a1cbc3b7067a47dc0b5890a86ff00d4859435d87620f9c7a18391072a461c245801908790d5e73493b106ad0d6e1e3892a83c70ec494b81e307290d5e307839686ab365c0738eb31b01089e1138335a0be0302113c0c1010a0054197800d044e2c645de422781820cbc006822704762efa113c0c1010a089c00a432f801a087a195c23b018307d406043299fb63da218bc9a70ae226aa13fc3b111c1066647488e1080e2392090c121029240c424140c18182066411a8b8d044f00342cb81fb007a089a0ccc0c1046a07fa060c31703320304a958b8c818311ec00693a91aaa190c3078541102e0fa40604199862e00340cc844d04fe086e07284e104fe1f2c15d82fc8333066488a81fe833354ac00a8453043600e412d94230f0e1d6c7a0800903310c5ea95809e85ef44540e042cfa05a402a158c4ff08110a8e2e78eed01d50a46211818b21ce1222006d3f302e60032136c06107450406270810084c300f436c425d87b6452a12cc5832559084e1d882f682f315b40bc40eb84de03aa107d1c100d101d603a806883e729cc03441dd9d4a01a20e2d20f00d106e61078068835b3a2c03441918bd201a2067c08300f2305c040811d1862054460a4023884e2daa008c1912635003600a81b9001a004401140a387ca445c6eb40238b2e008c28780a31632033c0d684a7269e2f9a0d6d34f1805028e2cb850f04ce028c0b180ce8147165c28783b704ba028c4998df910be37c20b1c5970a1e4d3c06484a71805033e5ed8dd51b8e37c2051d3a90a4a37a45448e4c8047138c011818306022f6a026c0531d461d342f28c088047138c27c804d0146033c9ea8022819f165c1338bfb053a0fa47d1846721a2334c84883cf17b6095442d40a38b2e13e41f485fd08120ec415184e3019e008c9a780490b2e0f946fe8d251bf2096456585d10145033e5fd846717b603242528c08819300d41ab404d809a2a94011404d89c62a945fd4023a69e37a2008c00d03720054137805f004611ec02283e50b2e033c2878163019214f411b90470bee0c8430387ff03ba107c33d928b0aae3aa420c8379106a41ec10984c903ce013413680f506b64e840cd811b0c8a12249fe87df078239f41c3801117ca1ac45d141a7a6e63adc7a340c98046033c2cb850f02c6060c0644163808a11ec2cb83b7275235540fd8b190d9e0074749948500fa) (ReplayFast.packedGroup 6 0x11b41e784250aca3cc410a80c6812703040494177802200ac0068d5502ee030405c8181030b02e4006833d1cad06060418e4902f7032419a417780560edc041800d0172215c19a8e56812711eca04401180560044049802b00be49fc06080e5017205dc2f88bda82ef229439f87b90e8e131402283eb010605dc1d88bfb1f4611b41e785570aca05ec2788ae90452008c15c417b94d22f94798925f0856506a0bbc8a50e8a3c043a1875b0e8e1cac0948035008a3da41c984090a7e14dc20f84c901760624052800f028e05ec530817682f7124c7604177a8f208a49334093801a030493f8bff0252229405c873f180e02441d8949317d502467b491250a4a173c7cc4011812202e4008805f005603c4042817702f62f0c072809282f7081407488d524124fe4278881f11ca13b46fe41778be249fc6018bfb0227020c09d84f11ece2ba47a5401181e2021400880e509f50046015817701ca17c41f580f109c204b40b18147261a1d143c48f010e861d6c0418035084648547a0848908b6029433d83cf022600444c78565200a262a0bbc231015d0246015800d01ca03c40a98177027608a409488a50122022c39f817512f905de0068dc317fe08c49354175876249ac5f59493180d058e773808a82b7003409490f317fd054e0068f5f181505360068183180d0326307910e813f00347af8c06813746dc5e791a31b8500ae01583f880df0e7c3df87db08ad0026094803501ca138421191d3242a1d7439f87430e8a0eec740875b1e021e240a68f410312063424480090136083201ec3f5025200d407284e123a648543a387430e8a0efc22d872b0eb63c0411281a91e8206248578218805700ac04f800d00de030401e83d705d6169c01a90b3053100f601e8fab0192039401a8129114a1d14780913502a622943a28f010e861d6c3a384c5006a0bb416090b903b608a42ad8467083e132415c40c9860e0dfc154406f8056027c02f800d02b601bc1eb83d307aa169c4528fa305321cfc89e87b924be28fc1a1406f8252229439f87451e0244d403780c900ba3e8c3dc82b307be014c16982dd13662062064c00d01920d3a037c1fb01060ecc02c83ad00de06ec7d1846d076601641f783a926c2105489b415b805603060d980af825a138407288a508461d743a28f010f1206340c4912b09120b6431d814f0f3100ae174809f007e00d401580af123e03040a9d0b30675030609488a50e8a3c0489a87430eb61d1c26280e5056a0bb415482c10462052488f81db08ce063c20f84c9077e0ae2057c09f00561384057805d016e406490a83310182116c1188162815f0ecc1ad88cd02b611ec01f8357015d02de270815305d902be00680b7066d00ae01a809f00be020c015891f00ba08a4044873f0e863a04064875b08da04ec1599141028e3b0405280af01ca04a405d841f24c64e8c24d90eb0c7a1a6c30b92ef0a1500ae04f802b00ba08a40bd817502ed05ee114803523421d1478087430eb61d1c395812d09c20ad40728423017648542ad81a904320624052845b06064ed202ec00d090d00ae01a91a10e861d6c0968083007e0ecc1ad8059119a05ec02e8549036244cc015417b902a081a0bbc03523421cfc7409141028e1f1c21f82290e861d6c3a3872b09c209d490a8f410ab606a48be821882eb11cc0b1c12d08f60fc498682110e7e051c3dc8eef24be44142864121829218a43b881da81931ee474083c505520fc4239864e816f052400684e1203218a41618771016e43da060c2ed227a0c2a05fc33721660b0a04fc3f9002a0b7a049c2310d3d01de7a080a5002100560728fa4802313840c4831927690036008801502fe0c040068077002235d200ac01501262b7400a847b0126023c008832e8127003400881f517790056008800d002a024c04f80c1163202fa060c09f012601dc0088015001a2c6419f409f802207d403b800d176a0c045bf409381260c0404f40bf8602110a04fc00d0022311c2ea81f516fe027c1f293a90a4a05d204fc3d90476110a049c00d002201dc0608c3c809b04a48274011809a00440498add009a07d404f8ad917f5027e00680f103ea01dc2cb84e1078e09540728001088a06642ec8c0d04ce13dc4ce4001884604ac07287310002028a049c011009a024c026809f15b211f204fc011013e07d460484e101ca0034078832b0021027e02683c701272b64047d033047e0702008c04d00ee00342cb8011090209541508ad90376039427082bb0ed20cea008c011009a12040b1808f01262b640dd409387ca13842118093013e014ca9c85210675027e1f283f30ab2048429082ec81270acc3c783f8811f2a6498281d280230134042809f002202fc04980e5009a2b640dd84e10256108c047805310860b7205fc3210a75027e03b800d0b2e120412a82a30bfe03ac36584ed0a16072a047c2a9056a05dc1604011809a07d400680f101ca0dd47f684d702a2239400888d2809b0614026808f013e11ec05f80c9163214ec0098aaf18e5032604780c8817f02fc047c301011d058e12a800d00ee1292047c163009a061403b808f07d202641e393a9076e2c6414083cf0b0244940bd8035025244a439f91d3139602320bdcdd11d1e36820b1c04d030a01dc04783e903ea165c1d8840f1e8610c40b1825507620fa4207842726ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8c9d1929707224be4022827681332e1404c80e9229a31c2089c5f107360e9404cd53d0225004604c80111bd10266008809905d104960bc892a813305dc047809881270edc1f58e8901263c7204cc01102ee37e4072809925d23fb408d8181245a442c6f8409981ca03c404c800d024a2f7c87d812b084634a419a8137019225fa092c81f024a37f208fc6b709ee047a0c0c0431062316494b412581e213845ed80e9024a06620bbc011020300246324011aa5600240088101024105768619140824300240ff41018202041611a82f6820300349728c9a8023004472680110012040422983f701d213843ba951906710406a958011001201be2708b8f01d21dd461a8083001a327c078863f033204ac21180010e6a1ce46498eff1e021f6c138833509123a447aa8101028e1ba421581c90c963282008c0112a560024644952b001204840378104823f3fbc95f83c90f821664261410581e2047c082842301ca291427085f107d60aec0cc8b7d010611cc19a8565024a2e4c35b84f706f61c7425e89ad082a1a22092c42302560394270867f22561f843f186ef08b101be0908009023e03c40928233008a03a402484e10be201bc0ae83b1252e3c4407c817682bb03a4270815d084613dc78889ad07162632037c2330be20fac1ef818102ee1adc27b837b1fde1c7c1e48659097a10ac03741818ace3f5a0bbc19911ae15cc2ba88e70e0a23b2092c009023e138409080e901e217c40bb83b122463c441f58199110609c409285650a9212c42e141258762049492c9005062d05de01880e909c20fac3ba8fcb0e723c040bb8c2b02ba3a4423986b709ee45ea0bbc03101d23f2c39987b91d0213840cc85f107d64ccc74691f90792159c2b282490a863bbc242951724b240140bac8ed0ae2239a0aecc790256108c96b87e522550486004811f02ea2e2c090815c82eb002408f85930be20fac08283b108121424109837b02ea01141198f690726078c321841f1f7610a400f8417087a16f42dd829503ce3b54467867b09c23cec09593f10e6905d607484d909c904860a884e107d61f1c12e8b85076244e208fd52b00f9030619a80c90c1a49f203ec00d193500ae0068c950b7e2e42008c00900220024015828b04361132015c1bb09c203a407888e511c204ac21192d70a1a238c39a85ef07163bfc47485eb11cd0046006835308d20d3c27080e9001a54643ba833680130024008807d1bd600346ff8b2b01322c8c01580c11aaa107c7a58df3018f00d409480a281830024008807d1bd600ac5ee80e9005e4b4c8548df30e6607bca4983b11bad01f60088009165200346ff8b2b01322c8c015807d27523554321841f1b4a37cc13880bd1bae406469390cd018209da05ed38304b6078203ec01100123d7c5ee4009802200ac004807d017a4b940068e25067a44f472d407d802201f40d88c0880fb002403e802b0022031c2f8805f023e2fa489e906d1809047e1f5802f21521ccc08f9493022634ca08fc02f21521ccc3dc80e925a638645b28d512666497c04185650856008ca0d919e818f00346078e2501d200bc96990a9250a396a03ec00900560f9c00883b101e2228c2698511001a303c731802f09da4b4c4d284f11cb50026008802b00124b940068e5c8013004403e81b300123d7c726400997fa29d4004407d802204a46048085005e42a47af807c80ef1d6c7808076818306cc004407da74a090a00ac015227a391c7af8c04802b38445f484ad1c310046015807d07d6004402f8015275235541db92e5013203040638537023e008c7a1837f1639047e0a48a071bd1031e015801100fa00540608149023e4b9404c83b71aaa0fac063946f1bfa13b442b91bb079e05ac245848f1375031e6aa841f25ca078409084e1018d04866d1865b1ba1031e08f901908c616246d040c1a5ca02646aa841f076e017c56b8129114a02e43a28d230f123c447a58dfd2256348200ac02b00fa004400a8149018206c401a80b9140e42cc5ec8bd709a22f4a060c02b002201f400a80c707d617c40d880c108120ec401a8396818f17c40d881210762031a090c149006a281c8598be2818f0fac20480c1899203941e088a4802b005409481ab1741005606085f1002a229405c873f175244941d89493174503060788085028a206c0d58ba709c219c421180e5114a26045d4874509ee1e248958bb0815f102c049c5ed0a1102467af8ba880fb00440158091076e024c0c281b3010a003409481450182052403e80af1bd901f60fd88f11a5601f2060c00d015e352a049c02b0122355420f800d2812039401a88a501721d0c3ad90b9067a354a048c02b001a024c07280b9024203040b1811f0292031c80d8c07012200d41d890b317d5058e85381808243003469490fb17bd030605c80c107d200340bb811f0292031c80d8bcf114a08c439f816302ea13b42698c12818f0eec0c740c1801a354c87d8c068127021400680f101ca0514049809b9a9643ec5ff4093801a04a427080c10242260404d86710e8a024c211878909ee031a0e0cd4b17fe06c608f81ab805e536a0c0c00d26b62eba0bbc00d1ab1031e8958d60812700346038e491aa603a42708120802300ac008817707d6017c04193a91aaa4b9404980c70a6e37a45928022818f4ea46aa864325ca0fac02f80832812) (ReplayFast.packedGroup 6 0x207c13880a309c204ac21188e511a2238c0a2925908e623b433f8c9d006a3ef403bc22f0e861d1403b88d6824b0ec49b280410b560e9c19483aa814702dc40f80e509ce12dc05140b7a75235541db86431022183c78884290c4e106420a9383016e138407282bb02563bdc1b78c79187205740e39150816f028c08d8129103620a416a8c6e81470394111824d014649e43c993be8147385491c8c8e813b00440728009013a028c05b84e105761f2c97482fd0472044e024803103d63a1c03140b7851643ec3e583068147002400881bb09c20dbc0ff409d802a00440728009013a020409281bb09c20aec3e580b715264ba4198409d81ca169c04e812b0226234405181448227027427080e50576108c09583f10226051420e8d2b11f623fc90a93cf0a1a116c8814113813a028e239812b09c20fc40728ef706de0ab41ff915102ba1adc1818147246102761de923905510056008809d0146044c00a81db180a43ec3e58d5083b7028c00081db17fa06ae6e38e10802b02bc00a806f1915044e008809d0126028a026cc8b009a3842051c3af00020fb204ec01101ca002404e80f10356028c08981e70426138415d87cb1a5e08445d442139c1a2fe4108c3df25ae081e444873283cf0fac021808101ca0ec441892970c86183c2148541082e10541e783a70b5610242648e45057614846a7411380120394008809d01e2028c0d580010226076e02180e5076220c494b86430c1e10a42a084151f76011c86381d382364b9a0d5c0e5014606ac05781d3074a300c6b48e1683a738346438bf900a62172057c3eb26ca0ec405741ab81ca028c26b800111ca14242f69365022744f470740a38a0e239426b84e1073902760088009013a020404981250146000489e82a8814703941ce82c109c2028c15d830a814714845498274813b00440728009013a4ea46aa86430852105c20c84152706028c089881b028a05ac4bb814902a213cc91c8d2e82270edc072826f01060764089824d1335044e77d93450231028e0048011013a35549d48643085210549c180a31036044c0c7c1e71c2d044e07284d702a20f8c000815d000a31ba051c675284a35549d48643085210549c184170832189c307881104de21ec08c830306324d14111824d042e45444e7872b02a21d1c7de8c70813b169c0e981db000202e41de4011802203c40c783eb040e027404080a308ce13c4669821081470394878816b014643ec90388d2814703946028bad09ae4cd204ec18f002203c407280091096028c008820701e20394089846d02d602744694113802203c407280091096063c1f583cf049a081c008818f039603c407288d90b5e044c09481ab0771044e0898b8e8423010c080c101041b010427482c6840f0394008818f040e03c41068009010246ec078824d11b216bc836420da1e205ac072820c840f063c00880f101ca00244258207014741b405191ba840f0044004818f01e20394103816b041b47dc469420781ca212c1f5846d079e093446c85af027623a47bb88d10bbe04a464e41cba6ca16ac109418f95b2004416f927f03fd028e2d78a848023081c1f58c57040e0fac072800904de004423384f119a64ea46aa83b7084a44940208f4b031e07d435e8fdb24b5004610381cb01ca002400880a3041a44f4648837f1aa108360728c751c3234cc094853081470edc6aa93a907d6020c23683cf10ae028c89e804d192500466aa93a92706247c0088ed7016205ac04e887c840f072c2378b4d040e020409283f3020244f41f642078012114c2d38129209e0fca0fac4f108ce10ec93d40a3884a107c29b80a30c2a188401141e7a47232420edd2390711074e15680b90581072e0e583eb18ae072c1f580e503a6119c2788cd3031e4ea46aa83b70c86109489280411e96433444193cf1a5612fa0c7c4f125a20ed40c7859b237640242d888831a5649ea0e9c1cb07d6039400481d3275235541db841f084a076c0f3913d192204a411791f70421079e00481cb07d603940e993a9076e3554a3786430cba4d3401f81e710ae401c312826f0446091c46588ab1d5e279a0f3c425083e14dc05186150c42219c01141db810611b41e7856710ae028c89e9239152a2a5c7ed40a383b600d409480a3167e2d047ed41db951a2a3c7ed41d387d64b449c183b50caa152409f8d5500463b5c44141cb8012072c04081d3024a088c12682b30d66399454987530f2a4efc982826283a7074c16e913d0565074e04081248397169c159923903fd0726239935483630d9c33f87e0831f4b442d5859a80230fac09d83b5270628ec449911d0ca500260048ad9002104868028ec68203119c8dd856501333d2c93e8143260a43ac24f40098202048404c8011001205e40068469067a2e440788031001a11a419e8b9101d213c41f490a90e66524c63b83b1134a134c2768ca2830b44f463b4179801a32540a880e502f245345c84179992a11a46aa83b714124d3463b842d09ba19d44e84099813204868f78010813302649728120822700c422992d325ae324c399912529260ec463a4099801207fc00480e501e200442f8809902260ec4892816b09e6261a089c0090022044c5c290fb1855044e089913d171643ec6184113a9261ccc96b8b8c813317c4089809902ef54f41f5808308da0f3c2b283b11e86)) (q (ReplayFast.packedGroup 6 0x28e04f801101e2020c00780a3009902b604180a382f6355204fc00f0022002404f81370a42427c07280f104de099c00680a3025609344bd40a384de099c7248bff049a370c1f1804910fe02d204fc00d0022003c05b800901ca028c04f8327063e0c4c19180ad11ca23b446d88dd11ae142438386310d960d1447740ad8146027c1898011001e020c02680f1032619d405580cd02324ea46aa803f0786190c90981308003003470d80011c25027e0048011009a003c05680a301ca003446f836706c603bc07c80f301f6234c0a88c95013e392207dc0fb021e46d446e88ef0cd6172c8e340f3876e2382077c0e5001a355447184231c92056c64640ad81460034008800f001202dc041804d04de03c41358675275235541db86430c1e10a423a841902320c748218131015a14244a940ad815a10144a940ad8bce02b205bc4d709c23922051c00d0022003c2c780e5217a454c007804d01464ea46aa86431022183c214841910f5028e8a98083163619d49d48d55076e00fc32188110852106441481d9061205bc90c8f911abe070c8fd400f809a003c0a18011016e0fa423384f1039a3d9c34d81d7082a07c405140b7816e003c0a1909f01e2003400880e5017705ac07588d2816f01340078143213e03c4006801101ca4c14004826f099a03bc1b384ed016e13c44cf81d1017502de02684cd001e050c004826f016e07441a8940f1d820c4400d9254816f00240068011001e4c140268143213e039426680ef06ce03c405b40ef9b9a044c60940b784de099c12689988147119c27883e903ae07d483e8f0c801f02dc0518361009a004400680e5001e327c6ae803521663cdc71284d11cb5003e0068011016e031407280a306c2013400480ef01e63ef43a387430e8a1cac3ad8f01030e49e40a4800e816f028c0268011001209bc006846d027613340e88e9529ea02ec07280b68177133409d846d2a7a020c1f484f1066a07347b38cd303ae1a8418a84151e1a3d3c08b83b10a3610d205bc1d1027611b423d944306a20454760830906220c54187838505ea28d43578993130626544cb862b029e4e62051c04d0022002400680b7193e00d407280a31aba05248598e250762014407888d303de05aa051cc9f0252133405183671cc502de05b8009009a004408e8100801f00d4117800d1ac21a6c86f841f0176003c898411d81ca003483685cf023a08bc45280350e261d0c3ad8121029220b485c83bf083e3eb2090c33d175d04760068c3721f60cf45c84101801a0044072800902d603ac080410b801a03140728c370a623252080c26f11a609ac126890681e7003406280e5186e05240c387710ede1d8c7408f031f1503be06280eb030e1dc43b78f711f7a30dc7918c9481d705240a88d52818b04a408e8c36816f01340088009001a039405b8367099a328c094813b04de2344a0a826b01e623dc17d88f2816f004400480e504de237c1358a64814704ec47c404d816e01341b0801100120314051800d066e052498281df0922039408e81870ee21e141b940a3801a00442488009018a4c140ef822d01460d2c2ad824d201a1e0c9df40c5801a0044234800d002201341b0800901ca229409487451e0249e40c3834b0292028c19b404d80220024137800d016e0134300834b06ce3bb413384ee816f0034008834f016e02e60fb8336816f00340088009069e02dc126826f04ce04dc09588f6816f0034008849109c200241b78468809b1a6c02680b70286457205bc011001a028c19b8491001211a411791f30e8e1cfc395810b22610136051847b0d960034008800906d203ac26b804c81471a6c09d915d001a00441b480b90f9611a204ec5ab0879024e1ef8846811f2e2491c8be280df06fc455406584de092c2ef81ff12d62574117844f24d60b7a026c6cb06b205ac486870f0e161c54381890f12222424489862b06c62862023c04301020fac2338c5709e2334c080403d87d6315c049401581064992008c00901ca004400a809d007a013403784e10256108c04780f111c6207c023812b00ca106c3b98c090e123c2a032cc111c4e0124018806507be081a023c08107e20ec441886430852105c20a89c7074e3eec0c085bb008e131c0a380ef031101be01e804d0102027400a83f1002200240478bfd006243ec6a48335049a049470880c5039d013601e809d002a0fc400880e50012013409580b701e2212c468881f028a0cd409280a3083601bc7af8c10816f04ac9d48d55076e190c7888429082a4e0c051841b1c4e413c65040a38ee21dbc7b88e8123a6399463a404d87e2322c09480a301e2212c4688145066a049402640a396b24ea46aa860f01f209e49c1804c807b027400880e500120ebc27082bb067200f43e58452807b108c09584e101ca48543ae91d3007a11843a281b31e021e2420d818d0d06122204ec01500220394004809d01460204138808f01e202dc270812b08460aec40f88e3036204844c081371ab50486307925925d204841c58175033102de05b83f101ca207c0e384c909da300470a803121f6073c0e48d4c838f06642ef8e50816f010c04083f101ca0ec441892971e22190c2148417082a271c1d38fbb03023adc2dd80471352131c2648147016e06260e98188816f1dbc7408fe28147027400a801101ca002405b80f11096) (q (ReplayFast.packedGroup 6 0x26c0088001014601bc01681ef076209cc6bf406f8022026c0518077002201bc051c001177901de02485c480df026c017800100de0fac048855f00ee3e9c1aa407787d602442af817680df026c016c00100d2128443640118002026c008809f07d64ea41db8d5525ca1494321946f084a4dcc016846709e205a489281c50b9e0104977806f00ee1af405e805080ef1bf43c6406f8186367a016c3b71aaa0fac0b5806f0abe07142458493005901be0b583b71aaa4b940008d1300de4d3403b8d950ca24e5203bcd6d1afa088484a406f876e51bc9728d5527520004689803f123e01649c1842b1dae02c403b807b044201ba008c09b08f60004041846d0022027c1f583b71aaa4b9405184f1224a334c0208f4a814702442b280830182008c5768aff0c662bca04fc001043d026e0008c448123020c23683ce80ef00046fe80a71ae501466cc8d7f247235d2012c01f004a4e02026c1910abe0774196858c802b0afc3d985b480030054026800100ee003404d400180a22b74000407780a2050c03b405180ee013400a8001028a1a8c02880f101ca024404f83e908ce07bc86f8169071a212c1e7820d230d027e00a804d00a2003407280f101750246006833721f60d4a028c01500ee051402680911aaa014420f833d001a042c0638d5306fe386a048c015009a00342348109006a02fa03bcfed001a013404f8015018a024403b80a303ee058a051c00d0381027e00a804d001a031404880af076e028c06280e5013e25f2057c00d01720d3a048c4c1012200040268015001a4ea41db80af018a028a057c1cd0b0e4492051c04d002a00340b580eb137102460268015001a11a406280e5006a02fc08490bc80ef003461b81f719190136000855f00d206441f5804d01020f3c02180911fda01dc04682451dd649f494b80ad23790246021820f0abe01a41f58081079e06449178467011a49f494b8413160d023620b80a280ef157c03483eb01020f3c24681b8809b000400a8077028a206c046804d01e2024413280b5015e06e205ac0690322157c0518415069a271a026c0690abe01341db888b138d023600a816b00ee206c0a28001016a03c404680e512ed02d603483eb0322157c29d804d007e4ea41db8b191aaa187c8308097038a105c76685c7079e0c3400f82ef066502be427806907d6157c1e784af1205024640f8068811b05240a884f30122351203bc00100d20644836800100ee0232056d061012e19b2046c01502d6000403483eb0322157c351858d26ca418404b91f710a6096203bc06907d606447bb402d879e00ae44580cf113d0056000801500864e4a00ac02b002a11cc03b80ad0002039405780b5005a04a40a9808c816f0034605408d87d200345ff8e13005e0f7c0e7904f10f21cd439987391bda09247b88eef1e0217dc04684c9031a087414b402d80ee02b400a8473005602bc05a80e500020ec494683e9001a103c218802d14f2060c5ad402d881e10ac1d8800d0252078c25c802d2416107c72784e123421d0c3a287d91e021e2422a818d09121b940c18c12816b00041f4800d01ca03c46468b9109c2163c2118031016a31dc0e781990e6a1ccc39c8eff1dde3c0424484f71eaa1ba465140b587d2003429583b118b6044c9b18c68815f00340568077005611a41a98183069d00ae00a8001005613c4a36402b801a02b403b80e501e211a4094813b11a1005603b80ad002a00ac07280af001a04a405a8053218e053472440af815a01dc00a80af0002103c09f83b107ce3d0c20781e3002e0eac05b83c908ea442485d920b05a2183c2a840b787ce0ec420781e3002e0eac4498f43010610f42b185610a3e0b4415f82cb0d9210e40b78611082a21ec08c866324160c4c18e85810e321424204402b801a00ac6464015818201dc0568179000203c40728015001a02d405b8a7b1ff22d9a060c2c9058a05bc44c40b7815e02dca36840111c102de236808304be0f3a05ac00d17d6386c79f92d2802b000403b80ad015e0ec400a83e71e86103c09f825e815f0034234835326a60da2056c00100ee020c056805d27520edc1f483350b021032056c077001a02b40578d55083e031c72b40af801a0da489e8109058502b603b800d08d23254504818481474a2c18284288023157c034808307d60f3c2368b55002101de03b80010abe01a404183eb079e11b423a8191245e42ac20681b90a1202bc34c883708fe0e3c20940778002157c034808307d60f3c2368475000201a4026d3a91aaa14e421440118abe01a41f58191245e0d249d4400f883e3552004c3b520410006007800900ee0134008800d00020fa4051809b813607dc6ac40a38102101a000c00d0022039403b816b01d604340068011016e0394026909f252a046c0ae800080ef00440068555028a013407290bd00ee027c1db897c813f0fa42aa8145217a34ac9d48d55076e190c07c82810852105426384bf09ee120c3614077802200342aa814502d603ac4784009801e01340088083013e002429080c08013028c04f800f009a0044004800d01ca163c03b8361015a42f419188d7016a138421188e5031a13dc3b88f7123a6327c0d88ca2816b394c1178c8c80ef0034008800f0b1e0394051809f08e6013400480ad217a237c1b38e4f09c2239427b8c131946398c01880772345) (ReplayFast.packedGroup 6 0x17c47e7402180420fe202cc12f08463aac7e84033845e177c33f819c805b0a347df4029824e19fc26f90a0804307fc010802903760b6c8e9867f09be19da010c021009200440008fd90b8900a60108001002201240ff83f108ce13d466980890b89008600080330042000c016844d24720ada010c03300b207fc16f801100020284010822903760b6c19d867f09be118c50a40218002004423983f102c235e4041803f04de017c1bc939f0266057c0108029015603440cd8fd51f3e27b42638071298a07942d8829a80b300cc00883f10002119c27a8cd3011207fc02c8229056e1d94a054059800200441f8846709ea334c137805f20a200fc7ea83790412050459a8f4b084a032c076806d1cfe01cc013806b298a152c0f24033800202540d782de8023004472a83e300660164008806500de01d470f8b6d16d237e439e936880eb00049988183035501be0088c9880cb00cc02c80111932223400083b107d63d0c27f80891cf6355a02cc0111caa0044019805907d63264032806f00ea2f7441187bb0f823dc43c2875510b101d621683b71fd23552037c00117d23c7c3388e1080cb00040298c0880b34b94604403380220fe2016c00304f9004601680330022063c6f8401180220f8c0028033002200b402c86710002017c5928de9054e01461f584ff00a1016600080030532371c13e4033805a004401980011be208bc4368053180500ce0198671002100ce01983e3005a0044002800100b20fbc1d88f431bd213fc044930e80b300040298bda806700b4174802d0066092c09c84d50002014c1f183ef002208bc2ef8871010e258c16f861b04da092408381a7283e3abc0324033800200cc1d88dc480670f8c01680110ce20004029800507aa00cc13e405380064ecc02940119922004402c859300b200440ff802d27523554292841f269a31940378223099d01be1db80011042414c63c4059802211ec0ff802d00a62e3436a8c6480a74f0c020806e802332440ff802d00020f8c0298b8d00b200446308c6f26d2048c3e0401183fe0fac00084ff07c6000403a80890062039c6e3801081131fdc02840759b8e2a3a02cc00100a62e3402c8c8880cf4dcc75b920a80b3000427f83eb07623d0c158804100a251bc02c8205006202cc1f1924f13b2055c26a8c3880b301041d8946f07d63d0c0228f690a6e4a5c2128023003e22e43a483ab0752135422885b3184e37f41bb899a80a70fac1db8f25191100b6016805300b24b9433881831805016616e802d0ce2014e0ff8511005a4b942c9402d8002016401692e526623e9c5fd402d837601647d3802c806701242e29377000100b603a82df000200b4137805f00a60b7403380ff00661354131808905fd019e23c908d052500ce000826f00be03fc048842d02aa0cc4118803300cd024615a82ed011308c484a405385ba00b41698089000204d4159838700a6208c3dd81f900250226000826f00be03fa03ac0010bde15fa033d09510460bb202cc00103fe4cc46444051810646b401bc0910aca008a019c5c90f7500463248c2a800300340008d9b0022000404f83eb00a200dc2af819100b2413403a8013177a35d401981eb009202240338d7e80b300dc0c8855f00a2027c1f58001177a311402c8d7504424d9475f82ab1afd016601b90350022004c0008051177a31146c693ef20ce1d0c3ad9511031601646ca40898abe0fac04083cf008606440469296806f00046cc80010112026c6bf878f000200dca958d748137000404f8051011200dc5de8049002208d46ba8d7f1b1a403c4e48e650ab636543a6804702da3ffc6ce40478bda026201bc08900a2004400080371b1e311c5df8d691b0100de000809d14fa02240288011001a00dc024809b005e3afc39f87431d021ee43848047070e0f7c746914126d214a47ba82a507424744935834703aa0b9c21787a70f4220043b5854502b2145c28a872302061e8a023c0011afd00de5dd8b7f17662edc01b838707be014c8db87470e7e1cac7408047228502760448051000206cc6bf8bbd188a366457c8af5247245da04cc3eb023d022604f808910620ec49e8864326d60204028801100022ef46cc8d8d1aea01248078d951e2209c46ce91c301321a941fe408980a2027c0088001013a29f40448bbd188a004c07b8d7481130ec41f585f108122ef46228d8d096e13240178089084654443a28d950f123c448e18488813b027c1d88051002200040228f69252e2ef46228d991b1a149420f802f045202242ad8747098a15f48e18f111b2a12dc1674099808220c41d893d10c86010c04083eb0852078c20b809d074d0146107809f076e0044028872700a208fc8194051813e4b940088001188a2bdc028806f807e078c9c14059a156344a023c45b298e06a48a1872323b2118c052937e805b0fbc02c83b31f56408c1d493ab04ee309a008c001002200346cd401180220204016829f0002011c04091bb0aca119c14f8aef07f60262016c001005a018407880a30022029c878804900de02bc6b98e6d1af902be024807f0e961b82037c3eb07623d0c57b806e814f47bc00840a3805a0004073803107020f8c0088043223205c2016c011000200b2037c3eb008602041d88831252e51bc75b842500463abc4d4851d01a900b610f803d1779004600680011b36)))) (q (q (ReplayFast.packedGroup 6 0x461040978002333a04ac001196d024e0008ce881230004684408f80022e62046c0011a1502260008cb2810f00045cf407f8002332a03ec001158901ee0008aa880e700045614071807e472c31b8ebb00f501be98e90d680731384072803900db108c179406b8002067a034c001197501960008d0080bf0004671405d80023352026c00119f100a601483ce809306942bd81a2805346bc01484bc8067187c2388029268212f2014c471205500863118569138d00560008d068023175414383411f190036231838707ba2d72001c00307d63c7a004c137213d00160049294800300340088029000a0004010804900fe3de400a8733006637b47408092802b00340088029000a0004024801500fe1ccc74080331b8e524c746824d1be900ce39a8f7100020084014802f002200348358dd8800b00840148049002200340028f791c9d00160358014800300540028001009a00cc0be404d802a00142fb800126ca4f14014805f004100ce00a80050bee00049b293c5004200a429e82370ffe472402f4029806600a402e40358be6140c2044029802a00042718011001a395c0068011004200540028b19000207b427180291c9e16746ec8db30406386a019c033002a00142fb800126ca4f140108011001a00d46038beb085a497c3dd8eff02fa1d845ff4035800200541db80050bee4d449e2801126ca00840068e4f006a167472b40359b66386c1129510806700540028011001a2c646054021801a000400893f3193500160108011001a00140268c9f181e00cc71280351ad2394a01ac005001a00440268c0f006638940328049096600d2019c035000200cc032c011001a01340028c0f1cb601946e38e2480cb0034008804d1cb6327c03286711ca50196035803480bf0044006805f1ad219c470d404d80ca3e9c02640658022001405b405f9c92371c709405d802202da01ac00d002211a400283531f4e1242002c029002a355420f800109c600440068005193e394c72d8035008f04bc1674005802a4ea401480470a4a00041db801103da0134002850328ee102c2e783d100ba175c008800d247237b2002cd5500020edc20f84e3002207b400685fd081a0f4402f80051be9017e008800d00ba0e1c727812f0ab6440202ec011001a00146ec404d802201f2023c029002a0004008800d04de017c1db948509c635549d486430a4a00fc408860f01f210a4a048fd50d4a1b0420b81fb1d2609841b8801f026220d402384050506398a023c83502be173c2aa8f99193500a600a800109fe00440f68256802b0174008c0010022274c008802900d20fac000804d1d52011c2af806907d607141d881910b1a14e400a8662809b01a40c8855f0a06491a014c011037200440d6801100d20004032850309f20fac0c8855f076202b402680010022157c0c8806907d6019427f84f90a0601c400c83b1076e01bc03680ad073200a4307855280e306b40348503032213e42af83eb076202b4026855f032201a41f584ff09f2140c1e783b1015a0774192808d00de01a428184f907d606441d8855f015a077418d83b709fe0e64014801b03e61d7c2a9861d1df60442037c0690a060fac0c884f90762157c056852280cb00440dc8011035a01c4037801100d2000428184f909fe157c0c8858d237a0fac1d883b70716418404b8f6f0d8a187c21b8073032e0192039c441010617344388ef510e901c6424801080df00442af806903220fac00084f90a0616349b29061012e3d92023c04704c901b63808f32805319b41b6802880cb220406b4029859a0af401440478d2201a41f581910abe1bec33181f30ebe285a01dc9f128123b147f693a9076e3c740df81b4801300ec84f8009032a478a014c0f5033500460088021a7e60002008c029008e00840088071000100a60148c98808f0084008800109c600a4023805117d22e3c2718065047a2f72023c01100420004019c3b10d5900a6000801100420144032806d00de01cc023802f010e00a40448fbf0e861c2439f87b9045e00bc9358033005e388c6ad83df23a23e0c0938463088e480a044d2391c1d00a60148dfc810f012400080650bda0264043822f1f7e49ac3a28e0f1a621e240b28716810f00bc68e8dd102ca2b943a1874500ef1c243c484b4808f0084008806d0002138c037806500a201cc5ed8047011e01d611780790cfe137c04587470e8a13143c48fdd1ffd011e00084e300ca011c03a8bda808f0004271804717cd01ce037806d00020044010805100ca138c91f8c6518e6322461983df0e5d01be000801100420144039807700dd00a669280291bd101be0398011000200841d88f1100da014403284e3010e0004271806500a20ec41f884f90812173c0378fbd0e8e13143ca822f0ab63a5c3ab88b70a4a3da4904406f845e3c4403c808b00de1d1a043cdfd17422f5c26f849480e70044000802100da138c5c6800107623c44028827b191101b6000801100420144036807300ee000440f806509c62f6c03a846700023ef43a384c50bbe26c433d94ae80eb48e45f6407380020044010806d09c648fc039807f0e66524c63940738022008427e800080e3012402885c480df1cac2628dfd1d2e0934a1185251ed22f42036c02100d7346c000405189f20fc40b082af08e6479c6bc939d00a2006c0f180d080cb) (ReplayFast.packedGroup 6 0xec401c801107d6004c00b83ab005e152400c9404802f005c02d8395207240142a483a6805f3d0c1d483ab027e1524011401380d600440f0803907620fac1c8839304ee005c1d483ab184e1524875801300d24a64047401380d613fca2f401180d600e40098a09011e004407880e704fe01aa009c013011e004401c847b005a02f2009c05f007201ac6aa934d08f602f404883dd002200e4032842d0026135c0344013802201a401c801300ca12ac09d80a2802704a447e401181220044017805f00d600e42878012802300bc03584ff0366017c1f383b1081200441c88393002e0eac28c8b1128bd0046008802f00be06cc01c803500ba014c047847b02e605fc0738053011e07ac0d9806b09fe0ec41f38409040a103c2fe8ed7099a050403c8978806b01ac1d883e70022014c0478039006a01740328205081e0234871820b1dae039c3548988805f00e4035802f076e012c032402f80d613fc69b802f01020052017c06b00224d442b5807e80230244024802f007201ac1db84ff1a6e521468d8d55269a05041348010809301ac68d805e805f01ac68d84ff007200bc0278049012605041bc81a124ae1bc2024c3830bf20122027c06b09fe05041bc8b3501961a32017c06b09fe00e401785f9009e4dcc8f68ebd0cca46b43f9404f811e01ac01780390bf2013c27f805112a6255c36b86e312b634444ac4051811e01ac01c802f0bf2013c27f840300a20de437840519a2211dc29a402f80d6023c27f803923920f0c0288383005e0126822871f059a0af41af9452805f01ac27f80590d2600bc75d804880b301ac27f93c109324c643f993d280a300e402791e105ca344417c404f8072371c72c404b9b8e023a01cc04f00d6012c1db801b01e200e404780e900d613c423383e919a641b440f88e51096010405c8f4b11d6112c471404f80d60cf4005404b83de01aa01cc01b00d100ce270806c805f18d4331402d80be01947fc806880230194513808c801701ac004804d011e2b640f78099003601a41d890db00bd00260198065003601a4035808f00120264019800b005a0194008808d09ee10441d890e100bd00b60168009013208a4048802d0ba219fc2ac808f001203f404c4011811a17e402e400b80660244016855900120264047802f1f7e08bc2ea88c70e8e1d0c340867d0cfe13143ca877d0e121d6c2bc804f002222d414481eb0a4e0a14129807d007206dc005806301d23efc3a387950baa0a240f587430e1200bc03182e3045e0a1412985590efa22d402788c70cfe0dac3da80e10f4100e6017804b025a00e4406842101523d42025c2d906d61ed43d8804b015e006c03d404b8f42012c06d4011805a02442ea8009013208bc2ac808f1f7e1d1c26285790e5600442898a46802300b404885d5001202641178559011e3efc3a384c50af200bc46386810a5e0042027c25103d20a12008c033012200b42ac85d5001202640478fbf045e1d1c262857910261e5401788c7107a1fec127801080730d9439280df25f900462ea855900220a1c14283dd0b4900b60168033801200a2016c01500120264047802d00be019400d90e100d100b603583e7005a019403580090132023c00d806900ba3c2406c8367011900b6275806a805319c404c400981220024010ce750029006e00d93f30131006e00d806b09c6023c8318020803701ac271801b011e00e4014802109f20fa402f854d076208148718013251a102484b822b00ce02342e7874709be1e544ee82890dca016200dc06b0036014403c806b0036014400a84f909c600a4010802d0156029401780330bda485c0b283b115ca025c3a18745009e01da019c0891bf900b600a802100d6006c02884e3005a01d440f8086805b0054117802101161d0c3ad806b003601440c580a280370054019802d00d6020c19a83e909f2479c010847b273e032400d929701a100b60178021005200b414780a4805b028c0168020807300a402e403380d6138c05980b10ab201ac2718029015617541178021025e00e444a402980d600a403593c5002a01ac27c858b1e9a0264010837901ba028c0938089011900a6271808e80430134552804d004227c404c40218042020c0a0866e804301ac356802100d60fa427a8467005212f42d68fce8053008403583b107d2119c1e7856509ea0504104809b05923c32010d3d500d613d435683b107d2119c01480330042025204dc46707d2334c7b38415207d025677e81f5059a1b0a044c67f09be0a42037c14b00dd020627f8e66801f003c902407f828213fc2fe8d6b0c7245741be846b0f3e050438881a51d7a4c6492240398a4a4ea4047400d81020262004c06b000b00342ea800902e602ec0028226801b54ac02e4009a7e601a2002c06b213e0014819823f001204f40a188a10072013404a809b1a2600340444039817601ac1db803908f64f4476386430a4a107c2b58597010203e4214802100fd00e6035847b020a027c0048039014901fe84f811b2066087474c8803100e3ab43c4902f1f1e01fa05ec09901772b6402640b9a6e64cf486f4001800207f205bc001267502d60008cb0816700045cd40b180022e72057c001158102b60008cd6815700045ca40a78002339a052c0011949028e0008cac81430004563409f8002330a04ec0011981026e0008cb48133)) (q (ReplayFast.packedGroup 4 0x1ac00680110132010c0048831252e190c52840098012003a008c009011e01940188423008d003e032808f0402017a006c06b07d60194338800d079e0024047800f00d6072c02f400f84020192004c065001239d4014400980d64b9400480992a2208a411080ac80130fac01d803c800b0194002800900420262004c00909961174007806a800b117403580091aaa282420f8005014e0e1c1ed80072442402a003c11b025e427c04c400580d6001404c812f00d6001404c855907c200246aa841f201644043f380071e0a3e1a001c01100d6005c04783b728de004c01c8d55269a008c00f93a900e24b94001800d0106009c00c8079004a125c24989a9005e1e7432f4023802601ac00883eb007200ac0168f1f004500b602f8065085a0f6c050807300d60fac03484d70956028c01b91ab1aaa0264016808e80570044050807300d60fac7578d550047023c00bc0130072017c6e38064802701ac1d88011035a005c009806b07623da429b8045252e00441f58f4300e6008a00bc06b0026011494b842507623da429b8039002251bc03383eb1e86007c1d483ab027e309c81c827901a6005c27f8493005500be0418039013a396405a80b700dd005e212801100d651bc01c84110b624be41e683cb093a19e418982e10f1a050404e401380d6) (q (ReplayFast.packedGroup 3 0x28a000c00700d60014000800b0bda006c04e808f0b9e03c407384df0331001e002806b0002002c2f8805d0256000404780e300020014005819100d617b42e78015011a19fc20d913f1e4d0006003806b0bee06441db90751cea02648e987470e560002003c005003601ac1db8003275201a4a048007037a0072003c0e500d60edc002828107d2006c6aa803f000e000c9d4840b00120f3c2ab864308521064a048811002a14942e7934300aa015c006800f25d20262007c0410b9e006c0428895028a087498582d702ce50fa006c0050036427c04c8895043a0bc44ef897c8013009c6178024800b000c02680050006) (ReplayFast.packedGroup 2 0x3009a001400d8069000e023c035800507d200049a54007800a001c00a803101c6000401980a301060184005806b04e21384211801b01e204ac47288e309ee4dcc92c808d0cfe26d44db86ef0fc1001e0718031000a018400590ab0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32965 : (runProg 6 (evenMask 217) (s32965,get4 s32965 0) p32965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h85 h94 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1036,Z5568,Z1036,Z1036⟩,⟨Z2042,Z6873,Z2042,Z2042⟩,⟨Z2909,Z7770,Z2909,Z2909⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4078,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,(R Z6030 u71 71),Z1219,Z1219⟩,⟨(R Z2350 u38 38),Z7013,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3175⟩,⟨⟨Z628,(R (R Z4762 u8 8) u72 72),Z628,Z628⟩,⟨Z1446,Z6354,Z1446,Z1446⟩,⟨Z2477,(R (R (R Z7163 u52 52) u71 71) u116 116),Z2477,Z2477⟩,Z3294⟩,⟨⟨Z790,Z4914,Z790,Z790⟩,⟨Z1651,Z6717,Z1651,Z1651⟩,⟨Z2780,Z7458,Z2780,Z2780⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),(R Z5773 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u10 Z2124 10),(R (R (R Z6897 u52 52) u71 71) u116 116),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2941 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4218,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6098,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2381 u102 102),Z7035,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u94 Z3203 94)⟩,⟨⟨Z675,(R (R Z4799 u8 8) u72 72),Z675,Z675⟩,⟨(R u94 Z1539 94),Z6464,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2529 121),Z7337,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3316⟩,⟨⟨(R Z827 u72 72),(R Z5012 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1788 u36 36),Z6767,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2817,Z7503,Z2817,Z2817⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1139 94),Z5954,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u44 Z2226 44),Z6940,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2979 121),Z7815,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4662,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1381 91),(R Z6151 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z7081 u71 71),Z2431,Z2431⟩,Z3258⟩,⟨⟨(R u94 Z713 94),(R (R Z4825 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1560 27),Z6584,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2589 u116 116),Z7375,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3373⟩,⟨⟨Z924,Z5161,Z924,Z924⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6792,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2850,Z7554,Z2850,Z2850⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4002 u8 8) u72 72),Z141,Z141⟩,⟨Z1181,Z6008,Z1181,Z1181⟩,⟨(R u37 Z2284 37),Z6976,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3101 u108 108),(R (R Z7851 u52 52) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1399 27),Z6276,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),(R Z7140 u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3275⟩,⟨⟨Z754,(R (R Z4879 u8 8) u72 72),Z754,Z754⟩,⟨Z1606,(R (R Z6676 u52 52) u116 116),Z1606,Z1606⟩,⟨(R u101 Z2732 101),Z7397,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3441⟩,⟨⟨(R u91 Z977 91),Z5428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z6848,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2875,Z7664,Z2875,Z2875⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),(R Z5714 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2058 u102 102),(R (R Z6878 u52 52) u116 116),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u57 Z2929 57),Z7774,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4146,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1227 u8 8),Z6046,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2355 u38 38),(R (R Z7023 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u94 Z3188 94)⟩,⟨⟨(R Z639 u5 5),(R (R Z4773 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u94 Z1476 94),Z6377,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2484 u108 108),(R (R (R Z7168 u52 52) u71 71) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3302⟩,⟨⟨(R Z799 u8 8),Z4951,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6725,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2792,Z7465,Z2792,Z2792⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1105 21),Z5832,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6920,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2945 121),Z7803,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4250,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6111 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,(R Z7060 u71 71),Z2403,Z2403⟩,Z3219⟩,⟨⟨(R u10 Z682 10),(R (R Z4808 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u94 Z1543 94),Z6483,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2559,Z7341,Z2559,Z2559⟩,Z3325⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5018 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1813 u97 97),Z6774,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2830,Z7531,Z2830,Z2830⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3895 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z5966,Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z6944,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7835,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4714,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z6158 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R Z7089 u71 71),Z2435,Z2435⟩,Z3263⟩,⟨⟨Z726,(R (R Z4855 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1571 27),(R (R Z6614 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,Z7385,Z2632,Z2632⟩,Z3380⟩,⟨⟨Z932,Z5177,Z932,Z932⟩,⟨(R u101 Z1901 101),Z6801,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2856,(R (R Z7562 u52 52) u116 116),Z2856,Z2856⟩,Z3666⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4014 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6012,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z2307 101),Z6980,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u44 Z583 44),(R (R Z4747 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),Z6290,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2452 44),(R Z7144 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3279⟩,⟨⟨(R Z771 u71 71),(R (R Z4888 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1628 u30 30),(R (R Z6689 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2748 u85 85),(R (R Z7407 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3449⟩,⟨⟨Z995,(R Z5466 u36 36),Z995,Z995⟩,⟨(R u101 Z1986 101),Z6853,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2888,(R (R Z7674 u52 52) u116 116),Z2888,Z2888⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1057 21),Z5736,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6882,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2933 121),Z7784,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4178,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1245,Z6070,Z1245,Z1245⟩,⟨Z2367,(R (R Z7027 u52 52) u116 116),Z2367,Z2367⟩,Z3195⟩,⟨⟨Z665,(R (R Z4782 u8 8) u72 72),Z665,Z665⟩,⟨(R u94 Z1528 94),(R (R Z6386 u52 52) u116 116),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u57 Z2493 57),Z7301,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3308⟩,⟨⟨Z807,Z4962,Z807,Z807⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6729,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2803 u102 102),Z7477,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3546⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3873,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1114,Z5848,Z1114,Z1114⟩,⟨Z2207,Z6927,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7807,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4538,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1307,(R Z6134 u71 71),Z1307,Z1307⟩,⟨Z2411,(R Z7067 u71 71),Z2411,Z2411⟩,Z3236⟩,⟨⟨Z699,(R (R Z4815 u8 8) u72 72),Z699,Z699⟩,⟨(R u94 Z1548 94),Z6489,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R Z2567 u34 34) u52 52),(R (R Z7366 u52 52) u116 116),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3341⟩,⟨⟨(R Z878 u85 85),Z5036,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1845 98),Z6778,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2837,Z7536,Z2837,Z2837⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,Z5982,Z1155,Z1155⟩,⟨(R u44 Z2242 44),Z6951,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7839 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4733 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z6168 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R Z7110 u71 71),Z2439,Z2439⟩,Z3267⟩,⟨⟨Z733,(R (R (R Z4860 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨(R u91 Z1585 91),Z6654,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2642 u116 116),Z7389,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3386⟩,⟨⟨Z936,(R Z5269 u36 36),Z936,Z936⟩,⟨Z1958,Z6805,Z1958,Z1958⟩,⟨Z2861,Z7654,Z2861,Z2861⟩,Z3691⟩⟩,⟨⟨⟨Z182,(R (R Z4034 u8 8) u72 72),Z182,Z182⟩,⟨Z1202,(R (R Z6016 u52 52) u116 116),Z1202,Z1202⟩,⟨(R u101 Z2316 101),Z7004,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4751 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z6320,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2463,(R Z7149 u71 71),Z2463,Z2463⟩,Z3283⟩,⟨⟨(R Z776 u71 71),(R (R Z4901 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1640,(R (R Z6694 u52 52) u116 116),Z1640,Z1640⟩,⟨Z2764,Z7428,Z2764,Z2764⟩,Z3470⟩,⟨⟨(R Z1011 u52 52),Z5493,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1998 101),Z6858,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2895,(R (R Z7678 u52 52) u116 116),Z2895,Z2895⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5761 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R Z6889 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),Z7788,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z320,Z4202,Z320,Z320⟩,⟨(R Z1251 u72 72),(R (R Z6086 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2376 u102 102),(R (R Z7031 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u94 Z3199 94)⟩,⟨⟨Z670,(R (R Z4788 u8 8) u72 72),Z670,Z670⟩,⟨(R u94 Z1534 94),Z6394,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2516 121),Z7312,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3312⟩,⟨⟨Z822,Z4968,Z822,Z822⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R (R Z6744 u52 52) u71 71) u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2807,(R (R Z7483 u52 52) u116 116),Z2807,Z2807⟩,Z3564⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3880,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u94 Z1135 94),Z5870,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z2219 u108 108),Z6931,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z7811,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4562 u36 36),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1377 27),(R Z6139 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R Z7074 u71 71),Z2418,Z2418⟩,Z3246⟩,⟨⟨Z706,(R (R Z4821 u8 8) u72 72),Z706,Z706⟩,⟨(R u94 Z1552 94),Z6570,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u98 Z2584 98),Z7371,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3355⟩,⟨⟨Z906,(R Z5063 u36 36),Z906,Z906⟩,⟨(R (R Z1869 u108 108) u116 116),Z6785,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2842,Z7543,Z2842,Z2842⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3991 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1162 21),Z6000,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6956,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3052,(R (R Z7845 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z565,(R (R Z4737 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1395 27),Z6258,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,(R Z7116 u71 71),Z2443,Z2443⟩,Z3271⟩,⟨⟨Z747,(R (R (R Z4866 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨(R u91 Z1592 91),Z6662,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),(R (R Z7393 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3413⟩,⟨⟨(R u91 Z964 91),(R Z5375 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1962 37),Z6824,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2868,Z7658,Z2868,Z2868⟩,Z3703⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4046 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1208,Z6022,Z1208,Z1208⟩,⟨Z2325,Z7008,Z2325,Z2325⟩,Z3155⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4757 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),(R (R Z6335 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2470,(R (R (R Z7159 u52 52) u71 71) u116 116),Z2470,Z2470⟩,Z3290⟩,⟨⟨Z781,Z4905,Z781,Z781⟩,⟨(R u94 Z1646 94),Z6706,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2776 u38 38),Z7433,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3489⟩,⟨⟨Z1026,(R Z5544 u36 36),Z1026,Z1026⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6869,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2905,(R (R Z7682 u52 52) u116 116),Z2905,Z2905⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z5628,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2043,(R (R Z6874 u52 52) u116 116),Z2043,Z2043⟩,⟨(R Z2910 u116 116),Z7771,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4082 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1222 u8 8),Z6038,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2351 u38 38),Z7014,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3180 u30 30)⟩,⟨⟨Z631,(R (R Z4765 u8 8) u72 72),Z631,Z631⟩,⟨Z1447,Z6366,Z1447,Z1447⟩,⟨Z2481,(R Z7164 u71 71),Z2481,Z2481⟩,Z3298⟩,⟨⟨Z793,Z4922,Z793,Z793⟩,⟨Z1652,Z6719,Z1652,Z1652⟩,⟨Z2783,Z7462,Z2783,Z2783⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),(R Z5784 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6898 u71 71),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2942 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4226,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6100,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2382,Z7036,Z2382,Z2382⟩,(R u94 Z3204 94)⟩,⟨⟨(R u10 Z676 10),(R (R Z4802 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1540 94),(R (R Z6478 u52 52) u116 116),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2537 u97 97),Z7338,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3317⟩,⟨⟨(R Z828 u72 72),(R Z5013 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1791,Z6770,Z1791,Z1791⟩,⟨Z2827,Z7506,Z2827,Z2827⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3886,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1140,Z5955,Z1140,Z1140⟩,⟨(R u44 Z2227 44),Z6941,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2980 121),Z7817,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4666,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,(R Z7083 u71 71),Z2432,Z2432⟩,Z3259⟩,⟨⟨(R u94 Z717 94),(R (R Z4834 u8 8) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1565 27),(R (R Z6586 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z7376,Z2594,Z2594⟩,Z3375⟩,⟨⟨Z925,Z5168,Z925,Z925⟩,⟨(R u101 Z1895 101),Z6794,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2853,Z7555,Z2853,Z2853⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4006 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,Z6009,Z1183,Z1183⟩,⟨(R u37 Z2285 37),Z6977,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7852,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4742 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1400 27),(R (R Z6278 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2449,(R (R (R Z7141 u52 52) u71 71) u116 116),Z2449,Z2449⟩,Z3276⟩,⟨⟨Z757,(R (R Z4885 u8 8) u72 72),Z757,Z757⟩,⟨Z1614,Z6678,Z1614,Z1614⟩,⟨(R u101 Z2734 101),Z7399,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3443⟩,⟨⟨(R u91 Z980 91),Z5430,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),Z6850,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2879,Z7665,Z2879,Z2879⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u116 116),Z5731,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6879 u52 52) u116 116),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u121 Z2930 121),Z7775,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4150 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1232,Z6054,Z1232,Z1232⟩,⟨Z2356,Z7024,Z2356,Z2356⟩,Z3192⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1483 94),Z6378,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2486 u108 108),(R (R (R Z7169 u52 52) u71 71) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3304⟩,⟨⟨(R Z801 u8 8),Z4957,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1752 98),Z6726,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2794,Z7474,Z2794,Z2794⟩,Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3861,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1107,Z5834,Z1107,Z1107⟩,⟨Z2170,Z6923,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R Z7804 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4330 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6112 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,(R Z7063 u71 71),Z2404,Z2404⟩,Z3232⟩,⟨⟨(R u10 Z684 10),(R (R Z4809 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u94 Z1545 94),Z6484,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2562 u34 34) u52 52),Z7342,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3326⟩,⟨⟨(R u1 Z840 1),(R Z5019 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1814 u97 97),(R (R Z6775 u52 52) u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2833,Z7533,Z2833,Z2833⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3974 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1150 21),Z5970,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2235 44),Z6945,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7836,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4722,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z6162 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2436 44),(R Z7090 u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3264⟩,⟨⟨Z728,(R (R Z4856 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1572 27),(R (R Z6616 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2633,Z7386,Z2633,Z2633⟩,Z3382⟩,⟨⟨Z933,Z5188,Z933,Z933⟩,⟨(R u101 Z1902 101),(R (R Z6802 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2857,(R (R Z7563 u52 52) u116 116),Z2857,Z2857⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4018 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1199 u71 71),(R (R Z6013 u52 52) u116 116),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2310 101),Z6981,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z596,(R (R Z4748 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1404 27),Z6294,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2453 44),(R Z7146 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3280⟩,⟨⟨(R Z772 u71 71),(R (R Z4898 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1629 u30 30),(R (R Z6690 u52 52) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2753,Z7408,Z2753,Z2753⟩,Z3463⟩,⟨⟨Z1001,(R Z5469 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1987 101),Z6854,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2889,Z7675,Z2889,Z2889⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1060 21),Z5747,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2086,Z6883,Z2086,Z2086⟩,⟨(R u121 Z2934 121),Z7785,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4182,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1248 u72 72),Z6078,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2368,Z7028,Z2368,Z2368⟩,Z3196⟩,⟨⟨Z666,(R (R Z4783 u8 8) u72 72),Z666,Z666⟩,⟨(R u94 Z1529 94),(R (R Z6387 u52 52) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u57 Z2497 57),(R (R Z7303 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3309⟩,⟨⟨Z815,Z4963,Z815,Z815⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6730,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2804 u102 102),Z7478,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1132 94),Z5849,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2209,(R (R Z6928 u52 52) u116 116),Z2209,Z2209⟩,⟨(R u57 Z2954 57),(R (R Z7808 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z460 10),Z4542,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1329 u30 30),(R Z6136 u71 71),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2414,(R Z7068 u71 71),Z2414,Z2414⟩,Z3239⟩,⟨⟨(R u94 Z700 94),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1549 94),Z6491,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u98 Z2573 98),Z7367,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3351⟩,⟨⟨Z883,Z5038,Z883,Z883⟩,⟨(R u98 Z1848 98),Z6779,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2839,Z7537,Z2839,Z2839⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3982 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,Z5993,Z1157,Z1157⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6953,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7840,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4734 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z6238,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2440 44),(R Z7113 u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3268⟩,⟨⟨Z735,(R (R (R Z4861 u8 8) u36 36) u72 72),Z735,Z735⟩,⟨(R u91 Z1586 91),(R (R Z6657 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2644 u116 116),Z7390,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3388⟩,⟨⟨(R u27 Z941 27),Z5313,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1959 37),Z6820,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2862,Z7655,Z2862,Z2862⟩,Z3692⟩⟩,⟨⟨⟨Z187,(R (R Z4035 u8 8) u72 72),Z187,Z187⟩,⟨Z1203,Z6018,Z1203,Z1203⟩,⟨(R u101 Z2317 101),(R (R Z7005 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4752 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z6332,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,(R Z7150 u71 71),Z2464,Z2464⟩,Z3284⟩,⟨⟨Z777,(R (R Z4902 u8 8) u72 72),Z777,Z777⟩,⟨Z1642,(R (R Z6696 u52 52) u116 116),Z1642,Z1642⟩,⟨Z2766,Z7429,Z2766,Z2766⟩,Z3471⟩,⟨⟨Z1016,Z5535,Z1016,Z1016⟩,⟨Z2011,(R (R Z6859 u52 52) u116 116),Z2011,Z2011⟩,⟨Z2899,Z7679,Z2899,Z2899⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5765 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6892 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7789,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4206,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R (R Z6088 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2377 u102 102),(R (R Z7032 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u94 Z3200 94)⟩,⟨⟨Z671,(R (R Z4792 u8 8) u72 72),Z671,Z671⟩,⟨(R u94 Z1535 94),Z6458,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2519 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3313⟩,⟨⟨(R Z824 u72 72),(R Z4969 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1765,(R Z6745 u71 71),Z1765,Z1765⟩,⟨Z2808,(R (R Z7484 u52 52) u116 116),Z2808,Z2808⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1136 94),Z5871,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2220 u108 108),Z6932,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4574 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1378 91),(R Z6140 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R (R (R Z7078 u52 52) u71 71) u116 116),Z2427,Z2427⟩,Z3247⟩,⟨⟨(R u94 Z707 94),(R (R Z4822 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1553,Z6571,Z1553,Z1553⟩,⟨Z2585,Z7372,Z2585,Z2585⟩,Z3357⟩,⟨⟨Z908,Z5066,Z908,Z908⟩,⟨(R u37 Z1879 37),Z6787,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2843,Z7544,Z2843,Z2843⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3994 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z6005,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2276,Z6957,Z2276,Z2276⟩,⟨(R Z3074 u52 52),Z7846,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4738 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1396 27),Z6264,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2444,(R Z7117 u71 71),Z2444,Z2444⟩,Z3272⟩,⟨⟨Z749,(R (R (R Z4867 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨(R u91 Z1596 91),Z6666,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7394 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3415⟩,⟨⟨(R u91 Z967 91),Z5399,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),(R (R Z6825 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2869,Z7661,Z2869,Z2869⟩,Z3727⟩⟩,⟨⟨⟨Z191,Z4050,Z191,Z191⟩,⟨Z1210,Z6024,Z1210,Z1210⟩,⟨Z2329,Z7010,Z2329,Z2329⟩,Z3158⟩,⟨⟨Z618,(R (R Z4759 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1428 91),(R (R Z6336 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R Z7160 u71 71),Z2471,Z2471⟩,Z3291⟩,⟨⟨Z783,Z4907,Z783,Z783⟩,⟨(R u94 Z1647 94),(R Z6713 u71 71),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2777 u38 38),Z7453,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3491⟩,⟨⟨Z1027,(R Z5547 u36 36),Z1027,Z1027⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6870 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2906 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u116 116),(R Z5709 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2045,Z6875,Z2045,Z2045⟩,⟨(R Z2911 u116 116),(R (R Z7772 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R Z1224 u8 8),Z6040,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2353 u38 38),Z7015,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3181 u30 30)⟩,⟨⟨Z634,(R (R Z4769 u8 8) u72 72),Z634,Z634⟩,⟨(R u21 Z1467 21),Z6368,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2482 u108 108),(R Z7165 u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3299⟩,⟨⟨Z796,Z4923,Z796,Z796⟩,⟨Z1657,Z6722,Z1657,Z1657⟩,⟨Z2788,Z7463,Z2788,Z2788⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1101 21),Z5792,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u98 Z2148 98),(R Z6900 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2943 121),Z7794,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6106 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2389,(R Z7056 u71 71),Z2389,Z2389⟩,Z3205⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u94 Z1541 94),(R (R Z6480 u52 52) u116 116),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2541,(R (R Z7339 u52 52) u116 116),Z2541,Z2541⟩,Z3319⟩,⟨⟨(R Z829 u72 72),(R Z5014 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1811,Z6771,Z1811,Z1811⟩,⟨Z2828,(R (R Z7508 u52 52) u116 116),Z2828,Z2828⟩,Z3577⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3890,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u94 Z1141 94),Z5956,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u44 Z2229 44),(R (R Z6942 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2981 121),(R (R Z7833 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4670,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R (R (R Z6155 u52 52) u71 71) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,(R Z7086 u71 71),Z2433,Z2433⟩,Z3260⟩,⟨⟨(R Z719 u74 74),(R (R Z4845 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1566 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2616 u52 52),Z7383,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3376⟩,⟨⟨Z930,Z5174,Z930,Z930⟩,⟨(R u101 Z1896 101),Z6798,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2854,(R (R Z7557 u52 52) u116 116),Z2854,Z2854⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4007 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1195 u71 71) u85 85),Z6010,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z2291 37),(R (R Z6978 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4744 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1401 27),Z6282,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2450,(R Z7142 u71 71),Z2450,Z2450⟩,Z3277⟩,⟨⟨Z760,(R (R Z4886 u8 8) u72 72),Z760,Z760⟩,⟨Z1623,Z6680,Z1623,Z1623⟩,⟨(R u101 Z2738 101),Z7402,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3445⟩,⟨⟨Z985,Z5457,Z985,Z985⟩,⟨(R u37 Z1974 37),Z6851,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2881 u52 52),Z7666,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1043 21),Z5734,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R Z2060 u72 72) u102 102),(R (R Z6880 u52 52) u116 116),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R u121 Z2931 121),Z7782,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4154,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1234,Z6066,Z1234,Z1234⟩,⟨Z2359,Z7025,Z2359,Z2359⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z643 u5 5),(R (R Z4777 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1499 u85 85),Z6379,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2487 u108 108),(R Z7170 u71 71),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3306⟩,⟨⟨(R Z803 u8 8),Z4959,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 Z1753 98),(R (R Z6727 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2800 u102 102),(R (R Z7475 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3540⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1108,Z5836,Z1108,Z1108⟩,⟨(R u44 Z2175 44),Z6924,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),Z7805,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6114 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,(R (R (R Z7064 u52 52) u71 71) u116 116),Z2406,Z2406⟩,Z3233⟩,⟨⟨Z686,(R (R Z4813 u8 8) u72 72),Z686,Z686⟩,⟨(R u94 Z1546 94),Z6486,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R Z2564 u34 34) u52 52),Z7362,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3327⟩,⟨⟨(R u65 Z859 65),Z5022,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1815 u97 97),Z6776,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2834,Z7534,Z2834,Z2834⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3975 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1151 21),Z5972,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2236 44),Z6947,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7837 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4726,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z6164 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,(R (R (R Z7091 u52 52) u71 71) u116 116),Z2437,Z2437⟩,Z3265⟩,⟨⟨Z729,(R (R Z4857 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1580 91),Z6618,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,Z7387,Z2639,Z2639⟩,Z3384⟩,⟨⟨Z934,Z5191,Z934,Z934⟩,⟨(R u101 Z1903 101),Z6803,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2858,Z7566,Z2858,Z2858⟩,Z3689⟩⟩,⟨⟨⟨Z176,(R (R Z4022 u8 8) u72 72),Z176,Z176⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z6014 u52 52) u116 116),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2311 101),Z7001,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z608,(R (R Z4749 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1421 91),Z6304,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2454 44),(R Z7147 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3281⟩,⟨⟨(R Z774 u71 71),(R (R Z4899 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1631,(R (R Z6691 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2755,Z7425,Z2755,Z2755⟩,Z3465⟩,⟨⟨Z1003,(R Z5470 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1995 101),Z6855,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2893,Z7676,Z2893,Z2893⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5748,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z6885 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7786,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4194,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1249,Z6082,Z1249,Z1249⟩,⟨Z2371,Z7029,Z2371,Z2371⟩,(R u94 Z3197 94)⟩,⟨⟨Z668,(R (R Z4784 u8 8) u72 72),Z668,Z668⟩,⟨(R u94 Z1530 94),(R (R Z6388 u52 52) u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u57 Z2499 57),Z7308,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3310⟩,⟨⟨Z816,Z4964,Z816,Z816⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6736 u71 71),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2805 u102 102),(R (R Z7479 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3550⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3875,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1133,Z5850,Z1133,Z1133⟩,⟨Z2214,Z6929,Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z7809,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4546,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u94 Z1344 94),(R Z6137 u71 71),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2415,(R Z7070 u71 71),Z2415,Z2415⟩,Z3240⟩,⟨⟨Z701,(R (R Z4819 u8 8) u72 72),Z701,Z701⟩,⟨(R u94 Z1550 94),Z6492,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2574,Z7368,Z2574,Z2574⟩,Z3352⟩,⟨⟨Z898,Z5052,Z898,Z898⟩,⟨Z1851,Z6781,Z1851,Z1851⟩,⟨Z2840,Z7541,Z2840,Z2840⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3986 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z5995,Z1158,Z1158⟩,⟨(R u44 Z2246 44),Z6954,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7843 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4735 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z6246,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3269⟩,⟨⟨Z738,(R (R (R Z4864 u8 8) u36 36) u72 72),Z738,Z738⟩,⟨(R u91 Z1590 91),(R (R Z6658 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2645 u116 116),Z7391,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3390⟩,⟨⟨(R u27 Z945 27),Z5333,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),Z6821,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2863,(R (R Z7656 u52 52) u116 116),Z2863,Z2863⟩,Z3694⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4038 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1205,Z6019,Z1205,Z1205⟩,⟨(R u101 Z2320 101),Z7006,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4753 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z6333 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2465,(R Z7151 u71 71),Z2465,Z2465⟩,Z3285⟩,⟨⟨Z778,(R (R Z4903 u8 8) u72 72),Z778,Z778⟩,⟨(R u94 Z1643 94),(R (R Z6698 u52 52) u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2768,(R (R Z7430 u52 52) u116 116),Z2768,Z2768⟩,Z3472⟩,⟨⟨Z1018,Z5538,Z1018,Z1018⟩,⟨(R (R Z2032 u36 36) u38 38),Z6860,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2900,Z7680,Z2900,Z2900⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z5771 u36 36),Z1095,Z1095⟩,⟨(R Z2112 u97 97),(R Z6895 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2939 121),Z7790,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4210,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),Z6090,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2379 u102 102),(R (R Z7033 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3201⟩,⟨⟨(R u10 Z672 10),(R (R Z4795 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u94 Z1536 94),Z6460,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2523 121),Z7334,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3314⟩,⟨⟨(R Z825 u72 72),Z4972,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1786 u36 36),(R Z6746 u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2811,(R (R Z7485 u52 52) u116 116),Z2811,Z2811⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R (R Z5939 u52 52) u116 116),Z1137,Z1137⟩,⟨(R Z2221 u108 108),Z6934,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z482 10),(R Z4578 u36 36),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1379 91),(R Z6146 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z7079 u71 71),Z2429,Z2429⟩,Z3251⟩,⟨⟨(R u94 Z711 94),(R (R Z4823 u8 8) u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1558 27),Z6572,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2586 98),(R (R Z7373 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3359⟩,⟨⟨Z913,Z5095,Z913,Z913⟩,⟨(R u37 Z1880 37),(R (R Z6789 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2845,Z7545,Z2845,Z2845⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3998 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z6006,Z1167,Z1167⟩,⟨(R u37 Z2278 37),Z6973,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7849 u52 52) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4739 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u27 Z1397 27),Z6270,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2446 44),(R Z7137 u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3273⟩,⟨⟨Z751,(R (R Z4872 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1597 91),Z6670,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7395,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3417⟩,⟨⟨(R u91 Z970 91),Z5400,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),Z6826,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2873,Z7662,Z2873,Z2873⟩,Z3729⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4054,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1212,Z6026,Z1212,Z1212⟩,⟨Z2341,Z7011,Z2341,Z2341⟩,Z3166⟩,⟨⟨Z621,(R (R Z4760 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1429 91),Z6338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2475,(R Z7161 u71 71),Z2475,Z2475⟩,Z3292⟩,⟨⟨Z784,(R Z4911 u36 36),Z784,Z784⟩,⟨(R u94 Z1648 94),Z6715,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2778 u38 38),Z7456,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3495⟩,⟨⟨Z1029,(R Z5548 u36 36),Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u36 36),Z6871,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R Z2907 u116 116),(R (R Z7684 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u116 116),(R Z5710 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2054,Z6876,Z2054,Z2054⟩,⟨(R u57 Z2916 57),Z7773,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4114,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1225 u8 8),Z6042,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2354 u38 38),Z7022,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3187⟩,⟨⟨Z637,(R (R Z4770 u8 8) u72 72),Z637,Z637⟩,⟨(R Z1470 u30 30),Z6370,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2483 u108 108),(R (R (R Z7167 u52 52) u71 71) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3300⟩,⟨⟨(R Z798 u8 8),(R Z4927 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6723,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,(R (R Z7464 u52 52) u116 116),Z2790,Z2790⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1102 21),Z5822,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u98 Z2160 98),Z6917,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2944 121),Z7795,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4246,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6110 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2398,(R Z7059 u71 71),Z2398,Z2398⟩,Z3211⟩,⟨⟨Z680,(R (R Z4806 u8 8) u72 72),Z680,Z680⟩,⟨(R u94 Z1542 94),Z6482,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2548,Z7340,Z2548,Z2548⟩,Z3321⟩,⟨⟨Z830,(R Z5015 u36 36),Z830,Z830⟩,⟨(R Z1812 u97 97),Z6773,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2829,Z7509,Z2829,Z2829⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3891,Z88,Z88⟩,⟨(R Z1144 u85 85),(R Z5958 u71 71),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2230 44),Z6943,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2982 121),Z7834,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4710,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,(R Z7087 u71 71),Z2434,Z2434⟩,Z3262⟩,⟨⟨Z724,(R (R Z4852 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1570 27),Z6590,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2618 u52 52),(R (R Z7384 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3378⟩,⟨⟨Z931,Z5175,Z931,Z931⟩,⟨(R u101 Z1897 101),Z6800,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2855,(R (R Z7561 u52 52) u116 116),Z2855,Z2855⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6011,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z2304 101),Z6979,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4745 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1402 27),Z6286,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2451,(R Z7143 u71 71),Z2451,Z2451⟩,Z3278⟩,⟨⟨Z766,(R (R Z4887 u8 8) u72 72),Z766,Z766⟩,⟨Z1626,Z6684,Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z7403,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3446⟩,⟨⟨Z989,(R Z5465 u36 36),Z989,Z989⟩,⟨(R u101 Z1985 101),(R (R Z6852 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2887,Z7673,Z2887,Z2887⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),Z5735,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2061 u72 72) u102 102),Z6881,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u121 Z2932 121),(R (R Z7783 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4158,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1240,Z6068,Z1240,Z1240⟩,⟨Z2362,Z7026,Z2362,Z2362⟩,(R u94 Z3194 94)⟩,⟨⟨Z647,(R (R Z4781 u8 8) u72 72),Z647,Z647⟩,⟨(R u94 Z1527 94),(R (R Z6385 u52 52) u116 116),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u57 Z2490 57),(R Z7171 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3307⟩,⟨⟨Z804,Z4960,Z804,Z804⟩,⟨(R u98 Z1754 98),Z6728,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2802 u102 102),Z7476,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5847,Z1111,Z1111⟩,⟨(R u44 Z2179 44),Z6926,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2950 57),Z7806,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4526,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6122 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2409,(R Z7065 u71 71),Z2409,Z2409⟩,Z3234⟩,⟨⟨(R u10 Z689 10),(R (R Z4814 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u94 Z1547 94),Z6488,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7365,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3339⟩,⟨⟨(R u65 Z866 65),Z5032,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1817 u97 97),Z6777,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2836,(R (R Z7535 u52 52) u116 116),Z2836,Z2836⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3978 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1152 21),Z5974,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2239 44),Z6950,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7838 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4730,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z6166 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,(R Z7109 u71 71),Z2438,Z2438⟩,Z3266⟩,⟨⟨Z732,(R (R Z4858 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1584 91),Z6620,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2641 u116 116),(R (R Z7388 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3385⟩,⟨⟨Z935,Z5208,Z935,Z935⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6804,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2859,Z7652,Z2859,Z2859⟩,Z3690⟩⟩,⟨⟨⟨Z177,(R (R Z4023 u8 8) u72 72),Z177,Z177⟩,⟨Z1201,(R (R Z6015 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u101 Z2313 101),Z7003,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z612 u74 74),(R (R Z4750 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1422 91),Z6318,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,(R (R (R Z7148 u52 52) u71 71) u116 116),Z2455,Z2455⟩,Z3282⟩,⟨⟨(R Z775 u71 71),(R (R Z4900 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1635 94),(R (R Z6692 u52 52) u116 116),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2758,Z7426,Z2758,Z2758⟩,Z3469⟩,⟨⟨Z1006,Z5491,Z1006,Z1006⟩,⟨(R u101 Z1996 101),Z6857,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2894,Z7677,Z2894,Z2894⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5750,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R Z6886 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z317,Z4198,Z317,Z317⟩,⟨(R Z1250 u72 72),Z6084,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2374,Z7030,Z2374,Z2374⟩,Z3198⟩,⟨⟨Z669,(R (R Z4785 u8 8) u72 72),Z669,Z669⟩,⟨(R u94 Z1533 94),Z6390,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u57 Z2503 57),Z7311,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3311⟩,⟨⟨Z819,Z4965,Z819,Z819⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6743 u71 71),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2806,Z7480,Z2806,Z2806⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5869,Z1134,Z1134⟩,⟨(R Z2217 u108 108),Z6930,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z7810,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4550,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1357 u74 74),(R Z6138 u71 71),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2416,(R Z7073 u71 71),Z2416,Z2416⟩,Z3245⟩,⟨⟨(R u94 Z705 94),(R (R Z4820 u8 8) u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1551 94),Z6569,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u98 Z2577 98),Z7369,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3353⟩,⟨⟨Z904,Z5054,Z904,Z904⟩,⟨(R u98 Z1857 98),Z6784,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2841,(R (R Z7542 u52 52) u116 116),Z2841,Z2841⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3990 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1160 21),Z5998,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6955 u52 52) u116 116),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7844 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,(R (R Z4736 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1393 91),Z6248,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),(R Z7115 u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3270⟩,⟨⟨Z739,(R (R (R Z4865 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R u91 Z1591 91),(R (R Z6659 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,(R (R Z7392 u52 52) u116 116),Z2700,Z2700⟩,Z3412⟩,⟨⟨(R u27 Z954 27),Z5366,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1961 37),Z6823,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2867,Z7657,Z2867,Z2867⟩,Z3696⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4042 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,Z6020,Z1206,Z1206⟩,⟨(R u101 Z2322 101),Z7007,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4754 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z6334 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2469,(R Z7158 u71 71),Z2469,Z2469⟩,Z3288⟩,⟨⟨Z780,Z4904,Z780,Z780⟩,⟨(R u94 Z1644 94),Z6704,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2774 u38 38),Z7431,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3475⟩,⟨⟨Z1021,(R Z5543 u36 36),Z1021,Z1021⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6861,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2901,Z7681,Z2901,Z2901⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1096 21),(R Z5772 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2117,(R Z6896 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4214 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1254,Z6094,Z1254,Z1254⟩,⟨(R Z2380 u102 102),Z7034,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u94 Z3202 94)⟩,⟨⟨Z673,(R (R Z4797 u8 8) u72 72),Z673,Z673⟩,⟨(R u94 Z1538 94),Z6462,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2525 121),Z7335,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3315⟩,⟨⟨Z826,Z5005,Z826,Z826⟩,⟨(R Z1787 u36 36),(R Z6747 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2813,Z7487,Z2813,Z2813⟩,Z3572⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3884,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u94 Z1138 94),Z5953,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u44 Z2224 44),Z6938,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2978 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4659,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1380 91),(R Z6150 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2430,(R Z7080 u71 71),Z2430,Z2430⟩,Z3257⟩,⟨⟨Z712,(R (R Z4824 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1559 27),Z6582,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2587 98),Z7374,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3372⟩,⟨⟨Z922,Z5111,Z922,Z922⟩,⟨(R u37 Z1885 37),Z6790,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,(R (R Z7553 u52 52) u116 116),Z2847,Z2847⟩,Z3647⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z3999 u8 8) u72 72),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1173,Z6007,Z1173,Z1173⟩,⟨(R u37 Z2281 37),Z6974,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3100 u116 116),(R (R Z7850 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z570,(R (R Z4740 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1398 27),Z6274,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R Z7139 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3274⟩,⟨⟨Z753,(R (R Z4876 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z6674 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2729 101),Z7396,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3420⟩,⟨⟨(R u91 Z971 91),Z5420,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1971 37),Z6827,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2874,(R (R Z7663 u52 52) u116 116),Z2874,Z2874⟩,Z3742⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4067,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1214,Z6028,Z1214,Z1214⟩,⟨Z2345,(R (R Z7012 u52 52) u116 116),Z2345,Z2345⟩,Z3172⟩,⟨⟨Z622,(R (R Z4761 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1430 91),Z6340,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2476,(R Z7162 u71 71),Z2476,Z2476⟩,Z3293⟩,⟨⟨Z787,Z4912,Z787,Z787⟩,⟨Z1649,Z6716,Z1649,Z1649⟩,⟨(R Z2779 u38 38),(R (R Z7457 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3508⟩,⟨⟨Z1032,Z5562,Z1032,Z1032⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6872,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2908 u116 116),Z7685,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32965 ok32965)
