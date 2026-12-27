import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530189774888) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 954873083842953262) (lf 99517413531813) (lf 99517413531813)) (node (lf 7121298999747529801888) (lf 8707556835206096961550) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1974449)) (node (node (lf 900812293645844612) (lf 116559775957036) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416805) (lf 891811141637423112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 6936768495413189017636) (lf 1744981) (lf 1744981)) (lf 16980598973)) (node (node (lf 828750302635278472) (lf 900805697581842456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 15570108467) (lf 1532083) (lf 1532083)) (lf 9298167940976408625308) (lf 3326229)) (node (node (lf 88521357615247) (lf 9150539910550412492830) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 129751499767816) (lf 68723570860061) (lf 68723570860061)) (lf 1108013067185733798) (lf 3244383))) (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 8412670162993851039802) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 8117459183229922230286) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1728691)) (node (node (lf 918828892453707908) (lf 105565599039546) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906349229) (lf 1112510063635562508) (lf 15906349229) (lf 15906349229)) (node (lf 1108003719927611542) (lf 103365904662576) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114587327)) (node (node (lf 981871590655615122) (lf 9297915701458217795608) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 1062970465587003443) (lf 1515687) (lf 1515687)) (lf 1144037465621479582) (lf 3260709)) (node (node (lf 8191210140627843072142) (lf 9297996775047603634216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 8559928838321111941132) (lf 139100906021021) (lf 139100906021021)) (lf 132506789388489) (lf 3244399))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 1117015866312949856) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 103364428267546) (lf 1925315) (lf 1925315)) (lf 16443547829)) (node (node (lf 14161207443) (lf 15436677222) (lf 14161207443) (lf 14161207443)) (node (lf 61027123585039) (lf 16577200160) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376087579) (lf 129754989428796) (lf 6376087579) (lf 6376087579)) (lf 1144052860462039232)) (node (node (lf 4093911069) (lf 8265096191712208519192) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 8190984947447971807240) (lf 4362543145) (lf 4362543145)) (lf 15101304993) (lf 3359035)) (node (node (lf 123705863954589) (lf 8412679160297501147176) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 6936714439023520940044) (lf 8523358271) (lf 8523358271)) (lf 1925347) (lf 3375485))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 8412724221582542372950) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174915785) (lf 96767761055776) (lf 16174915785) (lf 16174915785)) (lf 8523833403)) (node (node (lf 10671546515) (lf 16107962464) (lf 10671546515) (lf 10671546515)) (node (lf 1369129474381430828) (lf 12617932860) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 68725718556701) (lf 15570157672) (lf 68725718556701) (lf 68725718556701)) (lf 3195149)) (node (node (lf 121506840682637) (lf 8486258964412544385052) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091634) (lf 90169080578056) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 130307766132901) (lf 3342663)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 120955675049996) (lf 35738356162593) (lf 35738356162593)) (lf 8855504637150434525356) (lf 14228676692)))) (node (node (node (node (lf 155655) (lf 117661167542358) (lf 155655) (lf 155655)) (node (lf 125905424130181) (lf 7822257255745224917044) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 6493992582353198022670) (lf 1630403) (lf 1630403)) (lf 2007267)) (node (node (lf 122891) (lf 126455380754476) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 1044933528968298504) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 8707655926492527198244) (lf 134155184283858) (lf 134155184283858)) (lf 16980549853)) (node (node (lf 85231410240267290920763402) (lf 9150287705672744402968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074917) (lf 15839158380) (lf 4094074917) (lf 4094074917)) (lf 53332690001951) (lf 3277083)) (node (node (lf 105014166282383) (lf 8264916056523206393896) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 990866692194926600) (lf 35738221912093) (lf 35738221912093)) (lf 57731273498665) (lf 3375457))) (node (node (node (lf 1597587) (lf 13423018008) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1026930679088971840) (lf 15503581351) (lf 15503581351)) (node (lf 15638012041) (lf 87971265249306) (lf 15638012041) (lf 15638012041)) (lf 8121131109)) (node (node (lf 9961593105864873598986) (lf 138550948364346) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304007577765) (lf 98415686828044) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167513) (lf 122057602613296) (lf 5839167513) (lf 5839167513)) (lf 17114800369)) (node (node (lf 1286173) (lf 8264916047727113371672) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 1044957171353976926) (lf 1466535) (lf 1466535)) (lf 6510338141) (lf 3457321)) (node (node (lf 53330676293663) (lf 8412580081105698816040) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557073053) (lf 84671790792716) (lf 106115557073053) (lf 106115557073053)) (lf 136905372803273) (lf 3342703))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222821) (lf 1117019164847833190) (lf 101716705222821) (lf 101716705222821)) (node (lf 1941709) (lf 120956614574106) (lf 1941709) (lf 1941709)) (lf 974951)) (node (node (lf 5704687641) (lf 123159530176596) (lf 5704687641) (lf 5704687641)) (node (lf 97318524477583) (lf 12013830180) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846135515) (lf 122059079008326) (lf 16846135515) (lf 16846135515)) (lf 3227907)) (node (node (lf 51131384602653) (lf 8265105198911463276568) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639529) (lf 78074452492296) (lf 8120639529) (lf 8120639529)) (lf 15504023779) (lf 3277117)) (node (node (lf 106113677893785) (lf 9298167911833444024360) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 8191093036038052151308) (lf 8523341871) (lf 8523341871)) (lf 1639370194860933164) (lf 3539325))) (node (node (node (lf 1188972292462395396) (lf 102265856147496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772016813) (lf 1080990369707769956) (lf 15772016813) (lf 15772016813)) (node (lf 15034056904) (lf 8117414157129253093408) (lf 15034056904) (lf 15034056904)) (lf 16980598971)) (node (node (lf 14429642887) (lf 16107995236) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849709) (lf 1044938479656304700) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492372788973043740) (lf 1062971565232980062) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 8412526031313100505116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845873339) (lf 96766150443016) (lf 16845873339) (lf 16845873339)) (lf 1062977070778040484) (lf 3260747)) (node (node (lf 55528357437477) (lf 954873083708735532) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238779568160) (lf 9396142092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13503584176538450182222) (lf 15302418532)))) (node (node (node (node (lf 286739) (lf 1008923977362178134) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 900825490670485556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 103363622961166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023651)) (node (node (lf 1206988890263601156) (lf 13423198254) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879686309) (lf 98415418392584) (lf 11879686309) (lf 11879686309)) (node (lf 16376365269) (lf 108862657576996) (lf 16376365269) (lf 16376365269)) (lf 16980353213)) (node (node (lf 85232590957989897410068490) (lf 9297870665461944008728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846777897163571364) (lf 990900781685899334) (lf 846777897163571364) (lf 846777897163571364)) (lf 105785658228184424664186958) (lf 3211553)) (node (node (lf 105014032031887) (lf 7084360464600666636328) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 1062924286232985608) (lf 68723570810909) (lf 68723570810909)) (lf 1621361843598295080) (lf 3342697))) (node (node (node (lf 872488965) (lf 125354526933016) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 963886881912307796) (lf 57727649128487) (lf 57727649128487)) (node (lf 647179) (lf 90170288537626) (lf 647179) (lf 647179)) (lf 16980582645)) (node (node (lf 11678113926) (lf 123158187999296) (lf 11678113926) (lf 11678113926)) (node (lf 103915460010125) (lf 16577052686) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967253) (lf 8560181059691454447664) (lf 8120967253) (lf 8120967253)) (lf 16980582593)) (node (node (lf 51129505521691) (lf 8412526029114077249560) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 129754385465452) (lf 2023615) (lf 2023615)) (lf 1585320401457348640) (lf 3309873)) (node (node (lf 53330676293657) (lf 1035937876733116456) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 6051252709085342334988) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9150666052579048063144) (lf 3539315))) (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 9150548947436481200212) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 10335666202) (lf 15906480269) (lf 15906480269)) (lf 2023639)) (node (node (lf 10182981059645284696068) (lf 136353669906516) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 855780697969049742) (lf 999897534573559844) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967070875) (lf 122060555403356) (lf 14967070875) (lf 14967070875)) (lf 3383707)) (node (node (lf 51131384569869) (lf 9150593950447406153752) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 8559982879317617229832) (lf 16711622837) (lf 16711622837)) (lf 8634112179769926238370) (lf 3408193)) (node (node (lf 864779649745649816) (lf 1080990365681238056) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 8117360102938608271372) (lf 12953575583) (lf 12953575583)) (lf 132507057873125) (lf 3539327))) (node (node (node (lf 110511187370119) (lf 117659019165736) (lf 110511187370119) (lf 110511187370119)) (node (lf 102266259734690) (lf 738665109102297096) (lf 102266259734690) (lf 102266259734690)) (node (lf 6107619411) (lf 122056528871456) (lf 6107619411) (lf 6107619411)) (lf 16846250171)) (node (node (lf 204809) (lf 16644964472) (lf 204809) (lf 204809)) (node (lf 864788446912544936) (lf 13288529990) (lf 864788446912544936) (lf 864788446912544936)) (lf 139103053766813) (lf 3260687)) (node (node (lf 990895282853224588) (lf 8486529180390187106332) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026805) (lf 103363220307976) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3178845)) (node (node (lf 88255274414894044227608610) (lf 9150539918246993887276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559225) (lf 990868891218182156) (lf 12953559225) (lf 12953559225)) (lf 16175177961) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 131956428505155) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1080969476167958586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 122055320911886) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2056403)) (node (node (lf 94568470126724) (lf 102266661453876) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992677) (lf 9395658764) (lf 12684992677) (lf 12684992677)) (node (lf 122609976631447) (lf 129753378816036) (lf 122609976631447) (lf 122609976631447)) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 7822176175558769311768) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098981675319574692) (lf 108863664537670) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 122610245099679) (lf 3326241)) (node (node (lf 7010483411371519295630) (lf 9297969753449839362088) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 78074720927756) (lf 106115557187741) (lf 106115557187741)) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1117009269243183188) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679555) (lf 96767358402586) (lf 1679555) (lf 1679555)) (lf 16980549861)) (node (node (lf 188435) (lf 138551351017536) (lf 188435) (lf 188435)) (node (lf 8707709976289488437388) (lf 98416626352154) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549291054145634328) (lf 108864268189756) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16712081633)) (node (node (lf 33537051025421) (lf 963880281621315608) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 6051162634893771505672) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843423) (lf 3522869)) (node (node (lf 10625756967207516225564) (lf 8265096200508301541416) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 8117288045344570212364) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7449976939) (lf 3424633))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 9298167936022699835476) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449862223) (lf 999883787054333978) (lf 7449862223) (lf 7449862223)) (lf 16712016057)) (node (node (lf 10268893331) (lf 136353804124246) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 12013928496) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 127558247841886) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 103914386186381) (lf 6641584557038233780252) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622825) (lf 8117288043145546956808) (lf 16711622825) (lf 16711622825)) (lf 59930430971941) (lf 3211591)) (node (node (lf 1008911880453062808) (lf 9372080988917983051816) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 103363488743436) (lf 12819226783) (lf 12819226783)) (lf 139104396091597) (lf 13087604776))) (node (node (node (lf 110512261111941) (lf 136350717116456) (lf 110512261111941) (lf 110512261111941)) (node (lf 128655344124066) (lf 9127223304) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698602707) (lf 8117459193125526880288) (lf 14698602707) (lf 14698602707)) (lf 68727329366109)) (node (node (lf 828750302635278472) (lf 6198808653873847435288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 14764925020) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8265136760400524181660) (lf 3195157)) (node (node (lf 18144022421519) (lf 9150620974244193681436) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 108860778528776) (lf 33539064504365) (lf 33539064504365)) (lf 128108608413863) (lf 3293533)) (node (node (lf 99517145063587) (lf 9150593961442522431532) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 1062926485256241164) (lf 106115288670369) (lf 106115288670369)) (lf 16175177905) (lf 1008913529116033048))))) (node (node (node (node (node (lf 155653) (lf 1008913530995081268) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 8412670156396781273134) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 87970459942926) (lf 581699) (lf 581699)) (lf 111830139851395718072385586)) (node (node (lf 900812294652502150) (lf 117659287601196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538393350157) (lf 999873890375589896) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241820755) (lf 96768029491236) (lf 6241820755) (lf 6241820755)) (lf 139105067180253)) (node (node (lf 101165808427144) (lf 7822122132363240767512) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466531) (lf 15570722920) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 3162395)) (node (node (lf 122606352326811) (lf 8412724190796216795166) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977645) (lf 9127706632) (lf 35738221977645) (lf 35738221977645)) (lf 1108012517094375590) (lf 3277151))) (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 9150539925943575281722) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 8560280120191559106574) (lf 15638012103) (lf 15638012103)) (lf 9224480056518695862450)) (node (node (lf 1171471) (lf 116560715481146) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 999897532962947084) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553853078) (lf 8707709976285125509168) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1148555360443547838)) (node (node (lf 981886983952629915) (lf 9371702677753190219800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 1062970466325332060) (lf 1515671) (lf 1515671)) (lf 1144037465621446814) (lf 3309861)) (node (node (lf 8191210140077751713934) (lf 900825489865179176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 5903651734897633214476) (lf 106115557138605) (lf 106115557138605)) (lf 132506789388457) (lf 3260783))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 1035953272043389028) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 8117414153830718210074) (lf 1925339) (lf 1925339)) (lf 16443416757)) (node (node (lf 14161240211) (lf 16644636792) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 806241101328810020) (lf 11879702695) (lf 11879702695)) (node (lf 8255135771) (lf 12617367612) (lf 8255135771) (lf 8255135771)) (lf 1144052859925168320)) (node (node (lf 6241394717) (lf 8412670144302153367576) (lf 6241394717) (lf 6241394717)) (node (lf 4362543129) (lf 8559919828922833928200) (lf 4362543129) (lf 4362543129)) (lf 15101304993) (lf 3391803)) (node (node (lf 106113677910169) (lf 9150548923247225389096) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 90169349013516) (lf 4228341791) (lf 4228341791)) (lf 2056427) (lf 3391869))) (node (node (node (lf 1122313) (lf 139648580960286) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 1080987070233313366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16175079629) (lf 8117360113933724549152) (lf 16175079629) (lf 16175079629)) (lf 17114833147)) (node (node (lf 14429642899) (lf 136354475212896) (lf 14429642899) (lf 14429642899)) (node (lf 1369129474381430824) (lf 891816092325429308) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12839492374438441861204) (lf 15838593132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3244301)) (node (node (lf 121508719763613) (lf 9150341751067296202780) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 8117306057544056471560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134706081079461) (lf 3162443)) (node (node (lf 1368227) (lf 8412553061706957799468) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 122055186694156) (lf 35738221944865) (lf 35738221944865)) (lf 9298240007368015970476) (lf 14362894422)))) (node (node (node (node (lf 286727) (lf 963886881576763476) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 8412553066105004310580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (lf 2007251)) (node (node (lf 221195) (lf 16107536428) (lf 221195) (lf 221195)) (node (lf 59927477723173) (lf 1044909888327450632) (lf 59927477723173) (lf 59927477723173)) (node (lf 14765695186) (lf 103365099356196) (lf 14765695186) (lf 14765695186)) (lf 16980549821)) (node (node (lf 85232590831888008332066826) (lf 6198817661073102192664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 16577822828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69825498701855) (lf 3293467)) (node (node (lf 122606352326799) (lf 8412490009113151242280) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 8560289124092278980616) (lf 68723839311917) (lf 68723839311917)) (lf 66527500754985) (lf 3457383))) (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1117002671636545600) (lf 15503515783) (lf 15503515783)) (node (lf 127556839325832) (lf 8117288053041151606810) (lf 127556839325832) (lf 127556839325832)) (lf 8121131093)) (node (node (lf 81605370723245044522893318) (lf 13423345728) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915728511117) (lf 9529876494) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120967255) (lf 127555160834096) (lf 8120967255) (lf 8120967255)) (lf 17114734785)) (node (node (lf 2214830107) (lf 1080958478769815576) (lf 2214830107) (lf 2214830107)) (node (lf 1466519) (lf 122057804071006) (lf 1466519) (lf 1466519)) (lf 53332690051105) (lf 3178801)) (node (node (lf 35736342732825) (lf 9150449844055423057960) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 8117261023746805940236) (lf 103915996946589) (lf 103915996946589)) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 136355549610104) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679501) (lf 122056126218266) (lf 1679501) (lf 1679501)) (lf 2040055)) (node (node (lf 10182836931263069306884) (lf 125358553464916) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 105015240155279) (lf 11006828580) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832853147) (lf 127556637229126) (lf 14832853147) (lf 14832853147)) (lf 3318163)) (node (node (lf 4093878285) (lf 8412679151501408124952) (lf 4093878285) (lf 4093878285)) (node (lf 12953526453) (lf 8190993954647226564616) (lf 12953526453) (lf 12953526453)) (lf 15772459235) (lf 3309885)) (node (node (lf 123705863938201) (lf 1080989266169593896) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 8707601870102859120652) (lf 8523341855) (lf 8523341855)) (lf 1639378441399517228) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 105564391079976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115117) (lf 1117024664285020260) (lf 15772115117) (lf 15772115117)) (node (lf 16107798728) (lf 846764698258341920) (lf 16107798728) (lf 16107798728)) (lf 17114816747)) (node (node (lf 1253401) (lf 136354743648356) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 103366106398780) (lf 106114751783081) (lf 106114751783081)) (lf 12839492374438441811996) (lf 3162383)) (node (node (lf 990895282853224602) (lf 8412553052910864777244) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325083) (lf 8117360100739585015816) (lf 12819325083) (lf 12819325083)) (lf 1099005867797004452) (lf 3293515)) (node (node (lf 55528894308389) (lf 1026930677746794540) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 8191246158425383026700) (lf 106115691421857) (lf 106115691421857)) (lf 13503516619794991923246) (lf 15436636262)))) (node (node (node (node (lf 548883) (lf 131955757334539) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 1080969475765305396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 8117414147233648443406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635)) (node (node (lf 1206988891270258698) (lf 116559910174766) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12685025453) (lf 806222408020246540) (lf 12685025453) (lf 12685025453)) (node (lf 1761367) (lf 120957285662756) (lf 1761367) (lf 1761367)) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 6346436649659320827928) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 1112510067527876678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 105784551419033653416149022) (lf 3244321)) (node (node (lf 122606218076303) (lf 8412526037910170271784) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 5682236762817187397644) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 128108608659625) (lf 3178861))) (node (node (node (lf 73733) (lf 126454038577176) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 1008922878186094676) (lf 26940786647049) (lf 26940786647049)) (node (lf 876611) (lf 8117306067439661121562) (lf 876611) (lf 876611)) (lf 16712114405)) (node (node (lf 11678236815) (lf 125357211287616) (lf 11678236815) (lf 11678236815)) (node (lf 130304812884133) (lf 16577151002) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510256153) (lf 8560280138883256778800) (lf 6510256153) (lf 6510256153)) (lf 16980517089)) (node (node (lf 1946378253) (lf 9150395792063801491480) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 135805524623468) (lf 1368215) (lf 1368215)) (lf 15101321437) (lf 3326257)) (node (node (lf 10625612834976808796184) (lf 131954818482216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 6493974566855176880140) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9150666052579047833768) (lf 3252619))) (node (node (node (lf 9597689991) (lf 16107405340) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 8412724220483030745172) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989319) (lf 8707755000186771390490) (lf 6375989319) (lf 6375989319)) (lf 13872496543863466164280)) (node (node (lf 10182981059645553131524) (lf 138552693194836) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1450033) (lf 1062947929356861476) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 127558113624156) (lf 14698569883) (lf 14698569883)) (lf 3178761)) (node (node (lf 88521223397517) (lf 1080989265095852056) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 6051252706886319079432) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3440961)) (node (node (lf 1008894837821505688) (lf 9298194933431208296488) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 8191147079233580695564) (lf 12819325103) (lf 12819325103)) (lf 139104396091627) (lf 13087473688))) (node (node (node (lf 110512261111943) (lf 123156577386536) (lf 110512261111943) (lf 110512261111943)) (node (lf 128654538801314) (lf 806234502379896840) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430150867) (lf 127554087092256) (lf 14430150867) (lf 14430150867)) (lf 16846119099)) (node (node (lf 2214797321) (lf 16913399932) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328744) (lf 16577511494) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 139103322218653) (lf 3293455)) (node (node (lf 1302559) (lf 1080989265364287516) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 8117414143935113560072) (lf 35738222026797) (lf 35738222026797)) (lf 61029942616135) (lf 3195229)) (node (node (lf 88255274378863047984037892) (lf 8412679162496524402732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 8560289126291302236172) (lf 106115557105825) (lf 106115557105825)) (lf 132507057856689) (lf 16913031292)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 9298023806540972556346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 127552879132686) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056371)) (node (node (lf 112160656171140) (lf 105565196386356) (lf 112160656171140) (lf 112160656171140)) (node (lf 11611185293) (lf 12013633548) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 11006754852) (lf 122609976533143) (lf 122609976533143)) (lf 9335178535360133824700)) (node (node (lf 102815008776339) (lf 7895963151853741735960) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123072213014) (lf 999920075568562268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 3178789)) (node (node (lf 8191075032088930599054) (lf 7084387486198430908456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665309) (lf 7305550241306580729868) (lf 103916399665309) (lf 103916399665309)) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 303109) (lf 92369446043676) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 1008923977697722454) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 7305703371390492999706) (lf 1794253) (lf 1794253)) (lf 16980549845)) (node (node (lf 221203) (lf 14228717652) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 10737836064) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 120958896275516) (lf 1794139) (lf 1794139)) (lf 16712081601)) (node (node (lf 51129237069837) (lf 1008916277895102488) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543157) (lf 6493884492663606050824) (lf 4362543157) (lf 4362543157)) (lf 15101321377) (lf 3359031)) (node (node (lf 10625756967207516209176) (lf 8412670153098246389800) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 8560009903114404757516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15906726115) (lf 3449251))) (node (node (node (lf 10134610055) (lf 117658348077086) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 1080989269122383956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989263) (lf 8707908122574102265882) (lf 6375989263) (lf 6375989263)) (lf 1121531563521933496)) (node (node (lf 10671562903) (lf 139652339056726) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 11812134960) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057755) (lf 129757271130206) (lf 68725987057755) (lf 68725987057755)) (lf 3293449)) (node (node (lf 121506572230797) (lf 6862945485923151052828) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 8560009900915381501960) (lf 16711622809) (lf 16711622809)) (lf 130307766132963) (lf 3227975)) (node (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 8117414146134136815628) (lf 17114325167) (lf 17114325167)) (lf 139104127590605) (lf 13087653934))) (node (node (node (lf 110512261243017) (lf 98967589650476) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 12013600776) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8560280130087163756576) (lf 14430134419) (lf 14430134419)) (lf 68726792364093)) (node (node (lf 87971199107208) (lf 6420169582758764707864) (lf 87971199107208) (lf 87971199107208)) (node (lf 434227) (lf 16577691740) (lf 434227) (lf 434227)) (lf 9298167940976811344028) (lf 3227925)) (node (node (lf 52229017165839) (lf 7822176178857304195102) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 120955406614536) (lf 33539064504349) (lf 33539064504349)) (lf 1108013067185963206) (lf 3342685)) (node (node (lf 125905424130211) (lf 8486529189186280128556) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953526449) (lf 84671925010446) (lf 12953526449) (lf 12953526449)) (lf 1974505) (lf 1116999920173121560))))) (node (node (node (node (node (lf 286725) (lf 1008913531800387648) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 1080987067548958766) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 8117288046444081840142) (lf 680003) (lf 680003)) (lf 2023669)) (node (node (lf 900812294652502148) (lf 123156845821996) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477755949) (lf 999873892053663752) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852499029) (lf 8117360116132747804708) (lf 7852499029) (lf 7852499029)) (lf 139105067180221)) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 15570231400) (lf 1466515) (lf 1466515)) (lf 69825498701915) (lf 3195163)) (node (node (lf 88521357582479) (lf 6641602578033813061672) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 8560181037701221892104) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3318163))) (node (node (node (lf 1597575) (lf 98966247473176) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1135039059975962682) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 8707854072781503954958) (lf 13490512009) (lf 13490512009)) (lf 2007157)) (node (node (lf 9961593097067773902854) (lf 123157785346106) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915728511141) (lf 1044933529236733964) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510272597) (lf 108863462883376) (lf 6510272597) (lf 6510272597)) (lf 17114833137)) (node (node (lf 981886983818403986) (lf 7084324427007554584600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 1112518865097424988) (lf 2023609) (lf 2023609)) (lf 1144036915530088606) (lf 3326245)) (node (node (lf 1318945) (lf 7822284270745919422504) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 6493947545257412608012) (lf 106115557138589) (lf 106115557138589)) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 131956697792612) (lf 128104984289447) (lf 128104984289447)) (node (lf 128657491853506) (lf 846761399723458586) (lf 128657491853506) (lf 128657491853506)) (lf 991351)) (node (node (lf 945853788618670227) (lf 17047289982) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 846775147242684452) (lf 12819243183) (lf 12819243183)) (node (lf 14967087323) (lf 990895279497248828) (lf 14967087323) (lf 14967087323)) (lf 1144050660901912768)) (node (node (lf 33537319477261) (lf 1080980469002698776) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 8707493781512778776584) (lf 8120705081) (lf 8120705081)) (lf 1843361) (lf 3440955)) (node (node (lf 123705863954585) (lf 8412724196293774934056) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 7305649320498383061004) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 94569274638376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745468579) (lf 9150593984532266614870) (lf 11745468579) (lf 11745468579)) (node (lf 16175079625) (lf 8560081971703559094304) (lf 16175079625) (lf 16175079625)) (lf 16980599019)) (node (node (lf 10671546503) (lf 138553498501216) (lf 10671546503) (lf 10671546503)) (node (lf 1369129474381414440) (lf 990895284127760444) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12839366271999406669852) (lf 999920070938050652) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260685)) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819341499) (lf 8191093033839028895752) (lf 12819341499) (lf 12819341499)) (lf 1099008067021611234) (lf 3195211)) (node (node (lf 1859747) (lf 9297996777246626889772) (lf 1859747) (lf 1859747)) (node (lf 35737953509409) (lf 127552744914956) (lf 35737953509409) (lf 35737953509409)) (lf 9298226494919463764140) (lf 15033172035)))) (node (node (node (node (lf 548871) (lf 1008922877850550356) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 1080966177230372916) (lf 125905692565637) (lf 125905692565637)) (node (lf 1859779) (lf 8117306060842591354894) (lf 1859779) (lf 1859779)) (lf 2007219)) (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1112516660436992008) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376307922) (lf 8117414159328276348964) (lf 16376307922) (lf 16376307922)) (lf 16980484317)) (node (node (lf 85232590957989897477251082) (lf 6346391613663047041048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916265447589) (lf 1466478) (lf 103916265447589) (lf 103916265447589)) (lf 69825364451359) (lf 3326235)) (node (node (lf 122608365609119) (lf 8412499016312405999656) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311901) (lf 999873891449683976) (lf 68723839311901) (lf 68723839311901)) (lf 66527500738601) (lf 3211625))) (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 1080987068756918336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 6493992588950267789338) (lf 745551) (lf 745551)) (lf 8121131061)) (node (node (lf 96217938911367) (lf 116561118134336) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812916909) (lf 12013649934) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272537) (lf 129754184122416) (lf 6510272537) (lf 6510272537)) (lf 16980582641)) (node (node (lf 18143888236557) (lf 9150359763266782461976) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 1062977067421630568) (lf 1564839) (lf 1564839)) (lf 6510338081) (lf 3211569)) (node (node (lf 53328528777241) (lf 9298023796645367906344) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 8707556834106585333772) (lf 139100905971885) (lf 139100905971885)) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289445) (lf 8265105231896812109908) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611405) (lf 127553684439066) (lf 15906611405) (lf 15906611405)) (lf 2089207)) (node (node (lf 10182981046451145162756) (lf 126458065109076) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11745419407) (lf 16577232932) (lf 11745419407) (lf 11745419407)) (node (lf 14967070931) (lf 129755660517446) (lf 14967070931) (lf 14967070931)) (lf 3416479)) (node (node (lf 6241361933) (lf 9150548914451132366872) (lf 6241361933) (lf 6241361933)) (node (lf 12416622761) (lf 6051225685288554807304) (lf 12416622761) (lf 12416622761)) (lf 15772475619) (lf 3350935)) (node (node (lf 123708011454621) (lf 9150611973642008690728) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 6936768482219049484300) (lf 12953575611) (lf 12953575611)) (lf 13429788191944845590572) (lf 3383707))) (node (node (node (lf 1188972293469052932) (lf 13423149096) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15772016803) (lf 1117024664419237990) (lf 15772016803) (lf 15772016803)) (node (lf 16107962572) (lf 108862389141536) (lf 16107962572) (lf 16107962572)) (lf 17114816731)) (node (node (lf 2214797321) (lf 16108011622) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 13288128563) (lf 132503030849705) (lf 132503030849705)) (lf 123709890978005) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 8265096193911231774748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 8560081958509419560968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008066820260004) (lf 3342667)) (node (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 8560280119092047478796) (lf 12953575601) (lf 12953575601)) (lf 13503584176538449985582) (lf 1966147)))) (node (node (node (node (lf 548899) (lf 1117010368419266646) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 9298023803242437673012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 108861181181966) (lf 127008023060679) (lf 127008023060679)) (lf 2023603)) (node (node (lf 9887652997285959254020) (lf 123156980039726) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 806229005090111500) (lf 11879686285) (lf 11879686285)) (node (lf 6376054855) (lf 122056797306916) (lf 6376054855) (lf 6376054855)) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 6641584554839210524696) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 1044943977214443590) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 123710025195679) (lf 3277089)) (node (node (lf 122606218043535) (lf 1080962877890134056) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 6051171644292049518604) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136905372803303) (lf 3195245))) (node (node (node (lf 2483101701) (lf 16107372568) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1026937276695609428) (lf 57727649128485) (lf 57727649128485)) (node (lf 876635) (lf 8191093043734633545754) (lf 876635) (lf 876635)) (lf 16712114389)) (node (node (lf 95668115988614) (lf 16107700288) (lf 95668115988614) (lf 95668115988614)) (node (lf 130303739076749) (lf 1112510064575086618) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 8560289146082511536176) (lf 8120868889) (lf 8120868889)) (lf 16980517057)) (node (node (lf 4093878299) (lf 7822257240352062128152) (lf 4093878299) (lf 4093878299)) (node (lf 2023591) (lf 5239505895649074839560) (lf 2023591) (lf 2023591)) (lf 15101321437) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 1117002670025932840) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 6936696424625011425292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9150666052578913616040) (lf 3375481))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 1080987070099095636) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731143) (lf 990876587799576602) (lf 7449731143) (lf 7449731143)) (lf 16712114409)) (node (node (lf 10182981059645553180676) (lf 123159664394326) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416622125) (lf 98417297440804) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846119067) (lf 129757136912476) (lf 16846119067) (lf 16846119067)) (lf 3211529)) (node (node (lf 103914654638235) (lf 9372080980121890029592) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 6493974564656153624584) (lf 12953526425) (lf 12953526425)) (lf 59930430972003) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 1117024660258488360) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 8560081960708442816524) (lf 12819325087) (lf 12819325087)) (lf 139104127639781) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 125355600674856) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 738665113665699848) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698586323) (lf 129753110380576) (lf 14698586323) (lf 14698586323)) (lf 2072701)) (node (node (lf 88520954929289) (lf 138555109113976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 14764703795) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 139103053717661) (lf 3326223)) (node (node (lf 18144022454287) (lf 9150611967044938924060) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 8560136001704948105224) (lf 35738222026781) (lf 35738222026781)) (lf 108203214755541699262988326) (lf 3244381)) (node (node (lf 88255274414894044026257412) (lf 8412724198492798189612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 999876090472939532) (lf 12953559217) (lf 12953559217)) (lf 1974509) (lf 954870333587488792)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 1117002671233892410) (lf 6912548903) (lf 6912548903)) (node (lf 1035937878814244998) (lf 129751902421006) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1859795)) (node (node (lf 112161729912964) (lf 116560312827956) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906218149) (lf 9396215820) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951430) (lf 8191345250811324891172) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089087)) (node (node (lf 120407194820755) (lf 8264898033328603856920) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515699) (lf 1044956071842349148) (lf 1515699) (lf 1515699)) (lf 1144037465621479638) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 7822257249148155150376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 8117206980551277395980) (lf 139100906021045) (lf 139100906021045)) (lf 136904835915945) (lf 3162479))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826474012186542088) (lf 1026938376207237206) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925325) (lf 8191147086930162090010) (lf 1925325) (lf 1925325)) (lf 16980549813)) (node (node (lf 1812127763) (lf 14362935382) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 12013797408) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376104027) (lf 122058407919676) (lf 6376104027) (lf 6376104027)) (lf 16175079617)) (node (node (lf 51131384569883) (lf 1117002668952191000) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639465) (lf 76974940848136) (lf 3825639465) (lf 3825639465)) (lf 15101321377) (lf 3408183)) (node (node (lf 88521357631641) (lf 9150539916047970631720) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 8707583855704349605900) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 3187075))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 9298185950421209350228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731087) (lf 1062934181837635610) (lf 7449731087) (lf 7449731087)) (lf 8389615707)) (node (node (lf 10268893319) (lf 125359358771296) (lf 10268893319) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 16577331248) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057749) (lf 14899069022) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 121508719730843) (lf 7084306414808068325404) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 6493992579054663139336) (lf 1531963) (lf 1531963)) (lf 130307497681061) (lf 3260743)) (node (node (lf 11208532131) (lf 7084360466799689891884) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 846753703142064140) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 1638467))) (node (node (node (lf 756688309476966532) (lf 105564659515436) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350181) (lf 9127780360) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 990879886334459936) (lf 14698569875) (lf 14698569875)) (lf 14020088513050675216444)) (node (node (lf 101165808427158) (lf 6641530511643681980440) (lf 101165808427158) (lf 101165808427158)) (node (lf 483379) (lf 14899634270) (lf 483379) (lf 483379)) (lf 9298167940976811278492) (lf 3277077)) (node (node (lf 52228882915343) (lf 8264898036627138740254) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 122054918258696) (lf 68723570860085) (lf 68723570860085)) (lf 1108013067185963174) (lf 3162463)) (node (node (lf 99517413499043) (lf 9150611975841031946284) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953526433) (lf 8117261024846317568014) (lf 12953526433) (lf 12953526433)) (lf 16175145137) (lf 954848888547205148))))) (node (node (node (node (node (lf 548869) (lf 116561655914580) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 7084387492795500675124) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 8560009904213916385294) (lf 811075) (lf 811075)) (lf 2056437)) (node (node (lf 106507) (lf 125355869110316) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 1044909887320383496) (lf 59926672416781) (lf 59926672416781)) (node (lf 761941) (lf 8191147092427720228900) (lf 761941) (lf 761941)) (lf 139105067049149)) (node (node (lf 32437673631771) (lf 8264843990133075312664) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 16577790056) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 3244315)) (node (node (lf 122606352326807) (lf 7822194198753371848744) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311925) (lf 8560280116893024223240) (lf 68723839311925) (lf 68723839311925)) (lf 66527500755045) (lf 3342687))) (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 954873085050912832) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 990869990729809934) (lf 128106595147913) (lf 128106595147913)) (lf 8389599349)) (node (node (lf 9961593105863866925062) (lf 136351925076026) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 1062947927746248716) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 120958090969136) (lf 8120885333) (lf 8120885333)) (lf 17114833089)) (node (node (lf 981886983952621714) (lf 7822194189957278826520) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 120958292443228) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3375401)) (node (node (lf 35736342749213) (lf 8265006128515753967656) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 6936669403027247153164) (lf 139101174472885) (lf 139101174472885)) (lf 136904835899561) (lf 3309935))) (node (node (node (lf 1543577607) (lf 13423050780) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 1117018065336205412) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810637) (lf 108861986488346) (lf 1810637) (lf 1810637)) (lf 1040503)) (node (node (lf 3557007385) (lf 117661971955796) (lf 3557007385) (lf 3557007385)) (node (lf 11879702671) (lf 11006271524) (lf 11879702671) (lf 11879702671)) (node (lf 14832853203) (lf 120959567364166) (lf 14832853203) (lf 14832853203)) (lf 1135043461647171776)) (node (node (lf 51129505521677) (lf 9150539907251877609496) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 630578722004631560) (lf 3825541145) (lf 3825541145)) (lf 6913040483) (lf 3522875)) (node (node (lf 123708011454623) (lf 9150593959243499175976) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 8117306059743079727116) (lf 4228243487) (lf 4228243487)) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 1188963496369373188) (lf 98967321215016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550791341) (lf 1080990369439334496) (lf 12550791341) (lf 12550791341)) (node (lf 131956429390024) (lf 103364830920736) (lf 131956429390024) (lf 131956429390024)) (lf 16980599003)) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 1112510066856788028) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861148) (lf 1062970465721352284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3293453)) (node (node (lf 846764701413228684) (lf 7896017197248293535772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107355) (lf 8707601867903835865096) (lf 12685107355) (lf 12685107355)) (lf 9003074085041039229092) (lf 3244363)) (node (node (lf 1351717) (lf 9298023798844391161900) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 129751768203276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9298240007367613317292) (lf 15033983072)))) (node (node (node (node (lf 155659) (lf 1008923970718318603) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 9297996781644673400884) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 96766553096206) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056439)) (node (node (lf 1206980094170578948) (lf 139649520484396) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59927477723149) (lf 1062947927477813256) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184283858) (lf 8707709969688055742500) (lf 134155184283858) (lf 134155184283858)) (lf 16980484285)) (node (node (lf 85232590957988797898440714) (lf 8264852997332330070040) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702859460773) (lf 2023534) (lf 134702859460773) (lf 134702859460773)) (lf 69825364418591) (lf 3178785)) (node (node (lf 87421577519247) (lf 6862999535715749363752) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 8707908112678497615880) (lf 68723570810925) (lf 68723570810925)) (lf 1621353597059760168) (lf 3309929))) (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1135039060378615872) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 6936714446720102334490) (lf 876623) (lf 876623)) (lf 8389566549)) (node (node (lf 10604372102) (lf 117660629778496) (lf 10604372102) (lf 10604372102)) (node (lf 130304007577741) (lf 9530433550) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885273) (lf 11812061232) (lf 8120885273) (lf 8120885273)) (lf 16980582625)) (node (node (lf 33537319477275) (lf 7822230218754297856024) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 127555362209896) (lf 1564823) (lf 1564823)) (lf 6510321697) (lf 3244337)) (node (node (lf 53330676293661) (lf 1026930677478359080) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 693631315811188748) (lf 139100905906333) (lf 139100905906333)) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 2617368583) (lf 125354795368476) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 8412679184486756958292) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 129752707727386) (lf 14832738445) (lf 14832738445)) (lf 2023655)) (node (node (lf 10182981059645553180690) (lf 16107864148) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819226767) (lf 891811143516471332) (lf 12819226767) (lf 12819226767)) (node (lf 16846151899) (lf 13288456262) (lf 16846151899) (lf 16846151899)) (lf 3547567)) (node (node (lf 6241624093) (lf 8412724187497681911832) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 84671522357256) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3375425)) (node (node (lf 123708011454617) (lf 9298185926231953539112) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 96766418878476) (lf 12953575599) (lf 12953575599)) (lf 1639378441399468076) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 116559507521576) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772115119) (lf 9372081032898448162936) (lf 15772115119) (lf 15772115119)) (node (lf 16107962568) (lf 120957017227296) (lf 16107962568) (lf 16107962568)) (lf 17114816699)) (node (node (lf 270361) (lf 136354877866086) (lf 270361) (lf 270361)) (node (lf 132503030833321) (lf 13289021510) (lf 132503030833321) (lf 132503030833321)) (lf 121510733455517) (lf 3244303)) (node (node (lf 990895282651873420) (lf 8412670146501176623132) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 8707655911099364409352) (lf 1548349) (lf 1548349)) (lf 1099008067021611172) (lf 3277145)) (node (node (lf 88253503491431971867082756) (lf 8412670155297269645356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575585) (lf 8707854071681992327180) (lf 12953575585) (lf 12953575585)) (lf 13503584176538181550126) (lf 1966275)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943873429831776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1135039059573309492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 120955809267726) (lf 127008023044231) (lf 127008023044231)) (lf 2056419)) (node (node (lf 95118293049477) (lf 126455514972206) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906250925) (lf 806234502648332300) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631495) (lf 127554355527716) (lf 122609976631495) (lf 122609976631495)) (lf 139104664395965)) (node (node (lf 120407194837147) (lf 6862945483724127797272) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098979476296319140) (lf 1062958375723958342) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025162911) (lf 3293473)) (node (node (lf 122608365592719) (lf 9150395800859894513704) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 6493893502061884063756) (lf 106115557187765) (lf 106115557187765)) (lf 132506789404873) (lf 3260781))) (node (node (node (lf 106501) (lf 136349643374616) (lf 106501) (lf 106501)) (node (lf 57727112224777) (lf 131955624050772) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 6936768489915630878746) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114357)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 1044933530176258074) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967193) (lf 8707908134668730171440) (lf 8120967193) (lf 8120967193)) (lf 16980385985)) (node (node (lf 6241361947) (lf 900825488791437336) (lf 6241361947) (lf 6241361947)) (node (lf 2023575) (lf 5903588682303826657288) (lf 2023575) (lf 2023575)) (lf 123710025212065) (lf 3473717)) (node (node (lf 87046201075363972919820312) (lf 7896161319033439420456) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401632412) (lf 87970325725196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1925227) (lf 3408249))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 9150593983432754987092) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181903) (lf 8707863086577828479002) (lf 5302181903) (lf 5302181903)) (lf 16712114361)) (node (node (lf 2080579607) (lf 126458199326806) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 11811577904) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 14764851292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913)) (node (node (lf 121506840682651) (lf 6346436651858344083484) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 87970057289736) (lf 12416524441) (lf 12416524441)) (lf 64328745951333) (lf 3162439)) (node (node (lf 1008911880453079192) (lf 9298275998224501112872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 8707655913298387664908) (lf 17114325179) (lf 17114325179)) (lf 139104396091621) (lf 13087506460))) (node (node (node (lf 110511187370117) (lf 16107503656) (lf 110511187370117) (lf 110511187370117)) (node (lf 128655344107682) (lf 846775145363636232) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295916691) (lf 10738319392) (lf 14295916691) (lf 14295916691)) (lf 68727732019293)) (node (node (lf 101715631349897) (lf 5829873772398985314328) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880040) (lf 14765416540) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 9298167940976811344076) (lf 3178773)) (node (node (lf 52229017165851) (lf 9298185919634883772444) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 846751504118808584) (lf 68723839311931) (lf 68723839311931)) (lf 128108608643271) (lf 3277149)) (node (node (lf 88255274414894044227608580) (lf 8486511174787770613804) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953559201) (lf 1044912086746726412) (lf 12953559201) (lf 12953559201)) (lf 16175177905) (lf 963877532842246168)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1144024268998164538) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9530359822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859763)) (node (node (lf 112161730035853) (lf 138550545711156) (lf 112161730035853) (lf 112161730035853)) (node (lf 12684992653) (lf 16577036300) (lf 12684992653) (lf 12684992653)) (node (lf 1108007568553951382) (lf 8707854084876131860516) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093884496544902398014)) (node (node (lf 120409073901723) (lf 8412471985918548705304) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 1112516666074136668) (lf 1564857) (lf 1564857)) (lf 1008928926708973726) (lf 3227941)) (node (node (lf 8191210140627843104910) (lf 9150422822457658785832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399599773) (lf 8190993956846249820172) (lf 103916399599773) (lf 103916399599773)) (lf 128108608430249) (lf 3211631))) (node (node (node (lf 11074084997) (lf 95667980976156) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 1117010368754810966) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 8560081968405024210970) (lf 1794243) (lf 1794243)) (lf 16443547861)) (node (node (lf 10403111059) (lf 15034024032) (lf 10403111059) (lf 10403111059)) (node (lf 61026049777679) (lf 10738393120) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869851) (lf 127555966140476) (lf 6241869851) (lf 6241869851)) (lf 1144052860462170304)) (node (node (lf 2214830093) (lf 7896161310237346398232) (lf 2214830093) (lf 2214830093)) (node (lf 8120639541) (lf 7305541231908302716936) (lf 8120639541) (lf 8120639541)) (lf 1843421) (lf 3473719)) (node (node (lf 106113677910173) (lf 8265105207707556298792) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 6493992581253686394892) (lf 4362592315) (lf 4362592315)) (lf 1941739) (lf 3219847))) (node (node (node (lf 13355835527) (lf 16107421726) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 9372081013107238862932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15101173961) (lf 90170691190816) (lf 15101173961) (lf 15101173961)) (lf 8389615675)) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (node (lf 1369121227842879528) (lf 1062947930162167856) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725987057693) (lf 129757942218856) (lf 68725987057693) (lf 68725987057693)) (lf 3178765)) (node (node (lf 103914654638221) (lf 8412471988117571960860) (lf 103914654638221) (lf 103914654638221)) (node (lf 11584834534455804051482) (lf 6936714436824497684488) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 134706081112293) (lf 3293511)) (node (node (lf 1351843) (lf 9297969755648862617644) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 108861046964236) (lf 1581121) (lf 1581121)) (lf 9298240007368016167084) (lf 1638595))) (node (node (node (lf 900803497552822404) (lf 13423181868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 16577003528) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 8707908125872637149216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020088509751603462204)) (node (node (lf 101165338640520) (lf 7084252369413516525592) (lf 101165338640520) (lf 101165338640520)) (node (lf 1482931) (lf 16577708126) (lf 1482931) (lf 1482931)) (lf 9298154428528259072156) (lf 3293461)) (node (node (lf 88521357615255) (lf 9297915704756752678942) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 127552476479496) (lf 68723570860077) (lf 68723570860077)) (lf 9076843046387410583718) (lf 3211615)) (node (node (lf 125906229436579) (lf 9371972904725949218860) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953460897) (lf 8559982882616152113166) (lf 12953460897) (lf 12953460897)) (lf 16175145137) (lf 774711499381112872))))))
set_option maxRecDepth 524288 in
private def p26479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a042c2570107020c00c80849c8b111c29f846c9c8719ec2734e418096363271fc0f30a5e06ea10dc04b1c0d084e10d801d042538f60c783389c77131c3114e3984b20ce2382c7bf0e09350e02e82cd01691dce6a187729c6f16d42d985490b05195632a86c69c4f13440c98e269c6b08e46ef4e338daa2b9e3df86e095cb2b9457383389c6303ec41a4e2f88161112716c0331a2d38ae0198e069bfb00c46fe420986020822714c4c509f1389e0908e25804202ba711c67b0b9538860188239012234a41724d918062364270fc2690889387669482e09c370b3c19c4e198daa019a70bc65100b6128a708c3d11c2206821b6c30107aa0db270ac3e31169384e180836c9c230c8c20044a18ca21282706c6751c19383e38a81b29c1b059c27e4e0b87c60b82704c6e10f7e1b54703c0f300cd381613584449c07077c13b47338e9a1cca700c4730c4537fe32c83389bfb08e468b47ad8f5a180a6fdcddb0c4537e624588ce9bef036c6b848ab916a11944554df581e6377a6f9c52d1a1137c60668def8daa1be63df86f88daf1ecc36b8dde9bdb03ac0eb4deb865e1002036c239006601b41728de98dae1ecc3974de78dca1c540dd4de581de033237dc7b30df5378e11c8de181e2377e019806c9b53149428f80af08e636a26eec1df042d376e20685c1088937662e18dd78b82188a6eac5fb08cd374e076842d03661c0e38187bd0e1d35862628d608e331d3438c4d4d8ca235326e8c04300cd373e1f181b89b9b060c6cf4dcb81da00cc6e4c0bb0195371e223854108d1371626881229b8700fc07b824f0109370630486170d3536b60208dac9b7f10343114dbd83be09c26ddc52d01e606ea6dcc1df042136d60a98db5013536de4d08371133136d621d81209b670f7c1704db1803604923c7c29b0f1d369602081df1b49355629c846c8e931e943a446e98e9a1ba2218c023016110b6218842d1aa936be02980b09b5b0a6c05047158f4a1c526d5c7bf0ee536a602d84a09b4f00640574da5853608426d1c4c50a41368602980ae9b3f13440904d9d889e058404d4d9b80620242217c42f1b051496328864d0a49366621d8d978ca2193428e4d9583be00b26c9c3290c3e15f26c8c08f0dbe1b843de87bf0e061b54085800900d1363e0b181d89b1b00c40344d8b86ce048a384c7a50e111a2e0c585208d031a0434586229b1308d46974d87831602ba6c2c29903be08526c1cd790121360615282f09aff19ec14781510b9633e404947798b961e643bc43ef87de0ff419c4d7d887235ee1828303005935e667c85ca9a5b00c411c8d2c8e631e143984d7799e610726bac44d1a4135ce0438037027e023a6b8c08100fe0d5c07e4d6f830a062419c4d6d806e025467c85c88f331e143cc4d6b86ae04026b4c0e3093d359e17f834f0629359603386eb8dd61ef43694d6386460c7c0d14d618a6e13f23b6c76d086d357e3718d5d80d2356e3d986d69ab31bb43cac7bf0f290d8e17e810706c51f3617e836283330c8c18f81988f971f343e54d57898205f40854d558176042a6a9c7570f2535460858d4f99fa1b7a6a6c4730941343619981988f571d6c3d986ee8e831f343a047278ab6188a11dc23b063634343934739829e2eaa367c6cf0e710e9e17f83a7069618f418a46cd8d9a1d0c1b047298f561ca26a5c7530f731eec3dc431985fe0c626a4c2ff06960c5239ac7350f6d067e1ee81988337066c197819e974704dc5d14d47836a35163708d438f7e1c423c5c7ab0f151cee2a4857e8e6b1f1439a46d18da21cec18d4d418452160269fc641062d0c4e17f8312862f0bfc18b4d3d8cbe0d8617e83609a7716fc69cc1df04e524b649684b1124d34de06f80fe9a6b077411646fd8f4a1bf24cdc47309192646265812086230bfc188495d92ba26441bd899a93870d1419f89909357194406f8473093d269e32586331291269631d869a8adf26ac4d284b1134d15a632589c28a9f193c112854f0af9040e2b486090add03ee081832301f5271e4f984ab13e9254631f85648f1f010467b43ed87f60fb419c46cb8d961e3a4a6c2b508a2010404e441d88121072248c35306ae075a245c48b0c161242131c2a701390886110858084bf097c190826292930d6432d49479292251c4a684a512a1270e1ad865a937b34d44e189c7094a26f269acd35137e129c4dc4d35895612c44db49499a66252425389409a6712ac258893e9a6308a42a4857c9a5f00e413f8d2d812234ae16f8d298dc21efc3964d27815e02c4040807f01ce0f641ab8cf29a4b1b943bbc7a50eed348e01a823700d134862df84449a3f17e423647238f0a1c8a68ec0511a370af40534091810e024268cc5f10bc1345e0258068814f02240534d15852a33da689c2c70161344612b80809a1f020403f835704b91d5e3de87569a1b1f3439d4d0b84960202684c0ed0369341e02880a69a0b09440404d038dbe34063de86ea99ff03d419c4cfd8f7a1c0a67dc7050f7e1bb267cc7990f0a1b9a67bc44b01391c7e37187b30e3d33d621e846899e7193c110833884130f5c337836c83f707ec104802c99e30d540e480fc94db08a42c149d594da16244ea4cef844215f2676c4b1096e12ac676459f8442167c20a857e99db250c5278ceb81be127a499c255048a0ce2030c06108410d0e19d83431265) (q (ReplayFast.packedGroup 6 0x91c71c4f5d898a35d27adc4590e790b2605782c901613d66380877a9dfb077c77e4e1b859a386a7abc4a903693d560ca819706710b261ec82c89ea711ec2504ec58a563b127a7cf4f04353a5e10d804b08a63a5a7a8c4c509ed3d3e36a8ae71ce5126624c847e9e6300c4798821a9e9b12f47a641ff83fe00b27a6c4590a25180e3a386029e970c7c0ce4f4982ee3d1e260810a9dd704fc7758e069e8b016c02e83389cf3115473c4e3d832238f2381c4bf02ea042c38181b49c1301147044f43897e05d4753810a9e8338cc10d4de5890e379279fc17b0a5a3cf679a81b51e771c543784f3588b63cd279cc0fb103910b60ba842d01493cde05d80cc9e6b05ec0524f33814a340c0474e6583be3992798c6d515ce35ca797c27304ee087c796c3d305a13cae22882b500820282794c451055e027a793c08f1e4b1bf43724f238df61c1a790c27f01213c7e0f285509e3b05f43aa4f1b8c6e0c5278cc495081d0b0e16182729e2f116c0be80a89e2b062c6d04f13892a3a7c785840f88aa15cc2074f0d934e077c13b83d305a20c8410f8f0c9e2302ec09986529e1f07942b54f0d842208542b1831481a3009c05b8211060e0342785c75b0ee93c2639882de9e0f187424f4f0588b635a2781c2970bc13c0674a86eb00c93b9e22d8ee69dff1eac6834efd853a085277dc4c90996384a724ce491b353be62df829704e53bde3718ef59ab63782779c0450dc13bc626986229c5f11342ee86930d0638ec71786229dd33ba46fe4eef82663a62776c04b0dc300c40a680f10dc2023a775ce33011d3ba67198d9a9dcf05f40524ee5853a1782771c451007a3b86151809c9dbf1dfc2894edd9a56025276dc7591db32b9c04a4ed7889a1a342ee4ed5869a190c18a4ed38dbe0252768c6c70d8a198e33186a28cdf0f5c33786a28e4f157c393478b8a9215f218dc78b0635357e6af80949d9f02bc02d83389d9b11cc24f4ec39d86178a74ac45d1d2935766ae86ee9d971c2421b4ec38be63b0a764c4c11d8f1db4386810a9d8b12f42724cff81ee33fa74fc4bd1d3d3b0e2b585e49d831ba40474ebf8576269a75ec3d31c253aee2898eb98f061d7275bc48101993ad63ab86d29d6711dc0624eb180b201fa757c0bb026e042a756c67306d93aae19c80e581c203940164ea99a020292753c7090de20292752c61d0ad93a860228ea09d4715642c74ea181e2019274fc52909c93a7667d80aa83b70314016401784e609d40ed835d002e1c1c0874ded87be37b274dc6ed0e0a3a6605d810a9d2f125436987570821026602080988f9f394403e4099853602623a6c69f0e9a1f3a74ac0451a353a4e1ff81d69d230b1419c475187d21d0e3a187509d1f0b1c0594e8d80be0aec05a4e8b8f361ba4740410d897e04323e8c7470fa13a262e5843509cd3a1e00e82729d0b03d41294e838f4e17aa73eccfd097e39f40854e81829a024a73fccfd097e043c73ec0130e7939ee05d810e9cf315cc2094e77882617ac73ac7a70ebd39ce018808e9ce313043aa4e6f858e0bda736c0450149374e1438d9a9b270a1c6994d6d808a019a6b4c045014d355e02f80b49aa32b9c699c0370121349e02887c5892a10423e1c2bd1a0d1efe0be86530f7b002405247bb8b720af42f642538486094c19c47b380a210423d8c05f015d1ebe02286df1a02029a3d6c059081239821a3c031068d1e960298d268f3b04ac6e94767810e35b23aac0371aa1194e0458d568aeb12dc699435f8c9215d217ec2fd06bd191632286528d3f191c34f411181160442084c08b0211043e045810e821b022c086440f8806103a209c4030825042e045810a81530224054430b85f60c2a055c0890155029604480a48823100c208408f810e023a049c0870125025604380948e8f1d543a3474d8f761d9a392c74d0e491c363a6870c8e031d3438046f58e9a1bd23b1c7bf0ec51c763df871c8f0b1f143d6477d8f8a1f0a3a1c7c50e851d2e3c2874a8edf1e943b740178f66005a3adc7b30eb51cf63de873c8ed71ef43ce47698f7a1df2301c7b10c051d9e3d78602886f1da421b47658ece10da3b1c765086d1cfe3b584368e7b1d8c21b431b8e7e0c6a364c73d0635005e36480169a0f115c0448d069a8311ec6b44d3b8c9e350239dc64f0e75270e1a489c29293192c4a44d318c9e34c2110c64f0441108620484208833102420c4061881201821a1c34506851a8e32686a288ff102c23f465b8c96196a062c30501890c5617f83148aff193c2bf4a6d8c9e29b22c1c64f0b0515ee327857a99df193c677457d8c9e15f22c0c64f0b01107e204841e8837102420d4551881a15422cfc6510b3d33ae3288cea893b194424e449f8ca2127a251c6510945185630a8d92934f0a7469d45a78b4e269a735c2c7030202ca734c05f1a251e0e3d287829aa3021c09980bb1aa20252733c2911a71399614882149cc708443208d489c330244370c6e10f7e386271dc4c91c75398601f8d949cbf125421b84110eca1efc3ac42c985920ce23d3c7850f4d397614882129cb70a4416381df04e234e42e1836d016539661628e509caf113c7294e558cd209da728c0551ca1394e14a809e9ca3015c19c43479b1a019c1a3823a9c8f00cc7234e4f889e0584726c03d01351b763a686dc9c97055c4c84e498dc21efc36a8e4781e2) (ReplayFast.packedGroup 6 0x41ee01e8d14a0f315c42b98ccd20ef109402c841ca0eb119447150738a9215ea838ceb500d541be138906d804e0492835cdaf183941a601e8cf69a2f012c68b8eb51cf1419e15e90659a56024a831c4bf0ea93f1e7e386ec9b1f0fcc6c75061889e056c726417f817e05fc090505f869a0c4282ec13b0215416e6928092a0b3092c17c5057856616fc82250558ac615743114fb188763ec22a3c67b0b7235e21afc21d0a8e0d7a13ac36704e91ece22b87b2a0a717c4224846a9f0b0a747014e87858e3a1c04e801901613a1e163843d1d0e3e12828c451056e027a7bfcd2700a23dfc3b042638896098a827c1490a5612f4721504d807a412e14f8cf6a093051404a504780a637dc6d047b38eae340402887b3014a3fce2498ff2a08b077c1b382768827012c20950438a6611a2820c287012110be143842e9e9f00c40a38f4ea07f02bc0eb805b00ba0fba81ec4732077039c24f503988963f4a81bc07f0836037c6b84ec189ce3b043bd50358c3a1824247503389a2125c23fc0c308fd40c622485390bea119a817c18b0f613fb67f68092a05b112c726502b8326049a4fcc4c50a391b4609c87be8093012436849ed93f212d44f65029808a391a47ec30911f9409e02f841aa04b037c25041e983d207ac1ca502390aa2124253884aa043011470c501f804e085a80ec0ef1055406e2d6825ea033115c3d9501782fa39b280ac04120270a6c04e4bd782962906144809493cf113c0b0809e93cb302c60e85591835278624f894693bf077421f803f00ae00b2087c0bb006e2904087487b86020bfc43d49dd935e2f5a32ac6890ca90ede0b183b693b7276c4f389df06e227924edc9db13c20df44ee49db86ee0e1c4ed4e1980623862808c1351871403e06e80d9005935960228d65014d40360b1869109f521ee0b183f70d220ed2064c8811046032443d500b9102208c25a888c9cc310fc7304ca38ab22f923dfccfd1a02116c3df4c8f846a0c240fb4c898ab638ea640cf1714961bb40018ed8979b01140288b3e9797038c0164bbf893e108251ec4950ab228f2520c7090dca025251fcbbf1799031e063887a94770a3c1468c80935f26bc6518289191126be141827f191d25de13e8bca92d7221444184ab111924f6344863f09f524ee31a865a927324e44b5893b095624f24b5c4af095a290249cca3b127212dc51f420d841a040a101c20304b902ae0288457015515fe2bf89ae92d325dc4b4837d12d52f061438281050a2f027bcc62d1ef140263a087c0a00f110c21d80a1003a09da801d00305c1401609c8092977f0a2c5df50039aa21cb2800c13512bd3ffe263848c9ffb166c32d4a658ab22b2252bc0bb1495294605d8135149529366808d0694973c5c329ccfb0ca5251e4a38575148b291425684a914ad291652884b314c915d625a8575095e29324d9c9b3148a16345254ffb890e3fba7fcc1551f953fde0c98da09feb0a1c2e54ff382e6147a3dec7bd02153fc609d84bf02153fbe0a68fc51fdb34942724feb80b2106a27dc4fb087614027f4c44b01353dae0958f6a9fcf04b414380929fcb0f641ed85209fc7112c2354fe1892a14a45264fdf807a179a7eec1650556027a7edc01b013535e66bc80949fb313440c1851e9d5f12fc7574fd78b7e09da7eac4871d3d3f4e21284689fa306040574fcf830236827e6c6e70de6024400080a49f9710f421d83671f93049401382769f8f2b9c7e2c037029a023a208c04b082110b6076812b0176033437b8d0119fa10b27b8c3670249179e2288f708b5f16bc4a445df8bbe10f42f34fc3845215f2333c4151a9a0ccc2bf4223805a35ec11183388ccb199433384449f8306240594fbf8d8a1b0c31889489f2300e42ac8f909493111c2a0846c948f0f347094a4380be02c24dac63d0cd2384c18f83d3134e0c4a1e0c3c107d126c6302861309190db608a836c935f290c4da89b10b0e26ba521ca470b1a162c5214a47949216245234d4b9a960fa27dec5f11f7711242334fb980720a340484f9588063e527dbc5731cd7163c365875e9cb739ac72d4fb587ba1a8a39bc4f3013d098e02082628e531ca439b4fb3898a147a7d8c4430bc13ebe0ab84cb09f13eb60188fab828e023a7d4c4cb02493e9e33a84fc9d533aa43694fa5886e138e3bb84e29f47192c2d84fa1806e04cc05d808f0dbe1b8c3ab86fb1f3f10447b484ad01993dbe74f84bd1edd3e7622185dc9f370ffc17c4f9982ea02927cbc7250f353e5673c85b90ec93bae0188eea9f2700c47c8c5c919f202427c7c4bf0ec53b2605d8ec8834f069c1704f8d85be02a47c5cd010e553a0e29a84fc8e7f3a0c39f4f898cd2384a7c3c0351d2d3b862288ee09f0b0a547c24195832a02ba7c2c2c7013a02c421e802304e53db62678f6c9f071e6439f4f8180a2115c05247658eb61d927bfc6f51e693d9e0798f669efb0af405447a580b210743d2841a9a37117468d4f7b889e056c04d4f79867e19127b2c03d1ec93dd67ba80cc9eef13f427c863b0cca188a7bac00900cd3dce05d8f489ee30abc04e4f3d82f614ac79e4f6f8eee10da7b6c5c3088910b6022842c9ed700cc0228e070daa1b4c3828d0108593b7e3828ede9bef37dc03f4f69894a10427b3c0451e7d3d9614a809c9ec71d6c3834f6181ce128a7afc5b90b9138e60298d12848f))) (q (q (ReplayFast.packedGroup 6 0x428c37150cb80961b7c3ab87c4a19316fc13950c7808a3baa756c11f1d59394e2258e52a14b01148528d1aa18b17fc23750c3811201447ca50c188e6127285fc1c500fd3d6e25e8f5aa17b09fc04a4735a16a1cd47bc4da79b4e3fa23e2c4530f8942ee2a2846c8cfb197c33e50b98c86359a85bc6290b1a0d261a48644a02b0f1480a45af8c6a16ba85ac62d06150c4e31e8312a167058c84250b184960852840c1cf05f1417622e90808e3f1c7c0fa4d4f897e41746a78092a10b1a4427e469f8cc21a7a83cc643133541ae1a68641040e0c5a80ac6610a161a7a7f5c63706a2196a7b8c3510c6e0c4a6dac2bb05ed237e34785e291831a642f148bf8812102c81247e78fce00b23d2c1811c4a36d23d0c13f012907061aa80fc80d3338c0348b810c0232b40e082bb057a41aa0e0cce300d22e042fd8cdf20f23dc466d85390382225446f8d3b084a22fa0e0cf7119b614e46718069170217ec66f9079038231d47f58c1d0f4a36bc6668d3b08aa1fac46084610a5e335426284450b6e17ac3d0875b081e124c255851d0d5223ba460c069170217ec3d28ce319be41e44604feb9ee2336c29c8ce3038231d480a8469088e14bc66a4f71838231d42968ce300d22e042fd8cdf20f23dc460e87a51b5e34ec46f846511813dc67b88ce300d22e042fd8cdf20f2070463a901502f602a437986f10f4e1e0c2f584350a26124c8428feb199942167b881c118ea05ec84280a89a530b946948092838301a45c081c119b63c5460e853b0c0232b467182bd202a11a421d85fb19be41e44608059083a06348568890a15f18d42b450ad84520b420c6c6a1031a1482460c8911a76230280ac45d00d22e043008cad084a10a46668cdf1a3a01443d5c7ab1cf13dc60348b8108b6114c7b841c18382116467141c180d22e0480a8dc719aa14a42818601195a070402c87a50836107460e8ce3057a17ec2a288951f8608a430e82d1065e127a0e0d0151b8e335429485030c0232b466684950382307402890851a36338a842c6ef0eb6349a0e0c0691702014c0578fcf030a313c25188d5038240b4425813b17cd40560348b81084a10a46668cdf092a40542078ce2a02b01a45c08425199a1254229842919be140c3008cad0ec21bd467190791a3a307402980af1b5e061469d84a311ad3dc660e87a519993c860a380929deb00fc186824f04210d0616f834105c139ee660828317cd14060b29014861f054404941ed80723c82091c4cb1ee101a60918601195a01a45f380310bf6337c11c830f19820a0c16f82bb03d90c3e18782bb0c0232b42fd8cdf047201a45f3803103db338c68b82bd03d90c3e3008cad0bf6337c11c806917ce00c48568c1d19c6345c6668a43210a048c3008cad00d22f9c2fd8cdf04720b8c1ef82df04f609fc64c90ad183a1a4429f803119c6345c666805f0812111c2808ddb088a13dc7e1826f08420ecc239830e8a0301a45f38601195a048c2fd8cdf04720b7c84282e307be09ec13f8c990d2214fc2808129088612ec73d8ef50e0d140622384fd0a020eec263830f861e1232856cce3008a01a45f38601195a17ec66f8239006235766ae8e94a15713148554d8b899605746c550899a5a0aec521508599aa01a45f38601195a3f143718d5b0bf6378c66f40498dc6356c6f14047808e0122395c05f0059048e0348be70e5a2b9c842872b1a021cb45738601195a01a45f380310122023c14181291982422409f813318ea313c1b3812319c6060474a8c1ca11301a45f380310e5a2b9c04784cb211142ae29985209cf7077c8228277189e0d7473d50a982960252853ce95057a4282852c6ef2147356c723479d826a05d41f180ed0f39405e22d9016a1433e2c16f509f853e027a80ac04120291e763ce81b31e7639b284ec0410562027284bc3e31c7d405615880a080d3112c80a860100d232b464c823300c603c4414909710d9426602f87b1083605cc2498512a12f0d5c07f833304b5425629d846891f31ad40ec41ed999a290c60e4069a12a1804031901b211a32640f68be70c0232b401a82331e4234bc37182bb1ab601a40218045016230720f6c4610c0232b411988f918ea21d484b8ddf0daa1b6c382873103da21ac1f181a9035e330441d816502b20e9666a8eaf189d07b63008cad07be0b9413d827d03da027c66083a510cd23e60788601195a08cc0319099213a307429385fb08561ec4817818119b6313c2948cd502c2076447c83f7026a330284cc4610c0232b484c8233213e279c66a848b090e261a84fc601195a08cc031909d183a17ec21587b1030206140de8c4f01fe0d3c14f8cc1061204d44ac509d8c0232b46ef86d31a023a5467150958c02018c80d90951931426e1a78310a13309ec13e809f02be330284bc0f318e942563008cad04661194439509381de06d23d2c42514861ec41ec82bb00be18046568b09083a1e94114802f007a00fc5f38c992126020c1178d2ea1271804656827f16122c2c67f8c75027e0254373873105be08d42fd8cdea1034204053509180b202021b5c36b04e1423e0288e789ecb113c7b2508d8b42040a845c49511a942260998c4e9d0f0a547434179809a05e405250878c6e359a754cea900cd42167e28cd4a10705d462750818de61e9c2f6507f8046153c20e441388aa104a83ec03f1cc9) (ReplayFast.packedGroup 6 0x3c0a8f0c699089a17928efc613091147761ad80fca3b722342588884a3b314e423745b38c9e192c2d951d787ea0be2192c337064a03f28eac2ff060608428e3c3f5238d4246212909082470574091506d86ce09d4138844320d9474e211846aa3a3108c6ea50df888e437a8c7c2ff231d473e2118466a39b1a440b351cb882247263ab86de9f7f0c04181827892933b447df89490c0e1a8a8e3c24d0bfa0be28e2c3ff0c020bd26c0c3f31b01359e3208d66a0fb1ddc2744ecb810e13047658f10873b0e7413b4a8d849641f2544ca8d15120ce28e1c541088e13f2754c0451d51470621d846aa37f0a4c17851bd898a1eca0c3c53b030d46ee29d846ea373154c6c2454787e6151a326c64b0c9a1b128dbc28d1f2716e47c940d7830605541b38dc4814b117402286df0dc634046ad80a5014e035c03351b583b2036c0ea4187830e11b40eb843b01be147a8d9c601235d46c67788126a35f151423751ad885211ba8d5c6ef0eb6349a2a3c2a505f10f1e0a88546868f16d42d985490ad9035e06b83c7057e0d1a8d4c3ff0bfa0a4417c51a78bf639128d2c4cb02ba13f26eac4470a7e3752589d13d16253d4622385331ea13b4e09991971da5468e29691629eaf12947ab51a1825a06d286ac52b21a9467e0298d04a33b0fdc361410f8982043a89ac4532269466e11c8d1683c310340f0802c9a5734ac820519982c613ea8c7c34b0671341601f8d048e7f022c260873e8f4b463c3d2519788b244d28cac0f1026e03328c9c5b90bd54646249817321e9463e00c8fd0a31b194432685228b9f0a1433d85cea31719ec09e84e6a313060472543b58776099c1da51878c820c528c2d0b9062a18f427d518388ee1232895c03f01ee44aa8c0c21f04b945fe30980c49b9304bc07683091b9145f62dc8f5aa2b719ec8ad517b8e0a3d22366c6cd0d9145e62dc84550e7945de2dc84550ec5454607791508aa307842a84e83898a3a0a1c9c35d072545d6142867b0b72172a744c2850cf605247445173897a4382764c08b1d9145c61e883a9080145be30e8564a2db02fc016516b863e03f28b4c2ff0606085a809c44f2025459e17f83030c1a187c2b28216a2cb093c1208338a2c712548a6516181b60ce2705c2851c153a3617081731d19373e0978dcea2bf0a147114e2583263894093515d86ba043274cc12b1d31455625f9154a2b706ec3b984eaa2b30044069515782b636b28aac13109c9453e0ef914ea2a702fc09344ff82b6132c27f5151828206ea8a7c367053209c20edc1df03b545360bb84c10a25401e8a582e48ef3413c33d87789f970a7c6d8c36702b23f2c8038db10141452e3ca872ca26b022c89a43d587aa06728a4c3d1080106e60a281b8a28f014c01f8d7a9857014c02f842a841f04cc09f814d185507fe10781fea28b0bfc1818218a28714642104a6d94da108c2be51419a4a02520cac05b03290b2602e82c8a27f0b2c059513d8c9e194489dc05f084131a60a6814b18d131ae635815118f944e615686990bbd3c0e2df8f02a26f053463d4ec5828e3b12208c455082144d6260873ca2670bb40585131860a0c04092512f8b7e1772896c193015d26460ab81811c4a2642895c24f00f944a631f848ca24f15cc2094ef189aa3bc275ec2771d7a09ca892c5bf0bc9448e21d84430bc944860c580b2a23f181c30b856a9d9f35bc767511d8ca2039c19c511b876604541dd4fa38c9e3e8a88cc5bf04ee3e147875117889a1a640b18d60a22b04cc08450538852414a861c0db01f93e4622a90c28a8f0a3c2a34c8f8076323a7a1c1311e851c0e09887029cff022c73f4e7d811639f26d4c7b11b51353e09d8d4e9eff115c7bf4f1d89823c72087c133021d35fe1468f909a23021c6bf47358852344219fc33f0e69444e22590ba831b14f40c64d2788ae349a824c031209110b6019842ca00b0a3c8024a3b850e28ea2bac0eb0ae943963008e44a1bb0a7486e50b588a24392822c33f21691a7e1e2869e86bf16241af4ffd8532411231ac6351ff940362a1900c9fbb113c7ee51118896027a4dac39d1369140622785009f0b16fc7c24f1f8b823c7a887c0df1a9935063288d408bdb1e7c2f648c1889a2302886c3f305f1442e18a8212a21310242224d0b80b2109468551078846414a882c4cb081235d2881c53b1a3d4406212846aa1ff109468e50fd88123d7287dc4cb02ae13f287cc3cf05a143de1288082a1eb12f42894d218812112469050f387e60752878c6410ac942c601f90b0a10310a404285ff04ae420423750ef884a371a2c9c5490b2633ba29bc4c50a6e13e2876c0311c9143ae265815d09fd3a16875807f1d0a0202875c05700aa33fc1298082a1cf060c87350e985260d941628270a1cf13440aa8120a1cb0adc04e50e380121c4437c80cca1c314b424a84530a25437e299846c9a3b11242fc846a8f57014422b87ab1a39342e01f8d0aa1bb00fc12881df0ac2085286dc171107943662b988ec94970af45255037807a016421290368e7f116439f4d1f8892347a86bc0451e69435625e84e6a1a711146dfc40b1b7d38160ad84cb08963fa404f801b003e38140924f7382563dca868c0ed1e6f04ac79b4e33896e20c2432c23310c937f60188dfd1c6641023b0ce790dbb1d8436e8e46a19f100c25e84530e79433602587c4a147)) (q (ReplayFast.packedGroup 6 0x74101908105a20b9e1e98276840708a4327843b1f86185430e8cff1fca33aa0e8c3d92509071e83b842500b2106c0e38d05007e370c03f80811afa03d46bb83d907b6151421d85211f86073630e8cea838f091c83b8229084a4a0419f808305ce071c24883d905a1071e940844b0892109419f808305ce0ae412390770452016420d8447087614ec0e883eb039a071c17541d1a506020c17382b906de099c02c807f0036122c11481a503a20ebc1d590ad063e0ef41ed82030b2616142ce856f06860f041f4874f0e82287433083610cbe29ba1e0c3c107d21d4c3a787b90e823de432286610c52282a2b7ca2b091624dc25a8a268783287c1df83e90e9e1d041b0865f12aa12d452f41d183a204946b183d922390cfe940824720ee109402c841b01ea0cfc2a2822908de0ba416883cf23c90cfe22382290892112c21d81a5037a072c678846f09220ba416882b9077a0f6c1e9836f07561484675860b0c3a15b47e185850b2a2314245833f144e23444e183e90ea61d3c3dc87411ef21984504433f89160f0419f8d4b11850cfe5088a2b067e28a21e0c56f1a96267c4cb866106761d0c1e04d4b938618ac6a58644a50b15140eb52838656188424f449188de12442cc918085d7020c0e882eb05a14a06212887e848f41dc114864f084a016420d8f151b422fb40c2849f0c3a188467f8083048e15f293ccbdf00a22e624f5c10317ca49ec93c89eaa4ff0a1c832527d851a0a1c641527b80d22f3c1408bc2a4f301a42ac8bc2a1434284053518185da4602849c52d21253cf60a18f3c9e0f05f47578cfb1f011e467e2814d0f211b7602586dd21991076813805f083a1ec405880e71e0e3f0a870c22924853ae63e28eb921c140a66ad90289c9b054c726527782e2371293ac4d12211029636f8d011d2a0292939c0bb1fe149c60b2909ea4df057c84f4e4b8306392a936c09d003a3af2935c03d216949a63d884690a2e409a7a0c35501fd3aee0188f4120811ca601880948617116c24a8ebb203108f618587290479477e8ef828304fe322a8efcca10512320a244c60523bd0376310860d0911036e06d80dd015d2e9e5ed8137174d44de199832101fd3ace07081131d652fb605883d9015d2eee5f6913717752fb60a1813f17d919863308360a4cf00fc10a834d22ca39448b652658276023a931c44b08d911ee23d80e30189395e0ad8e56a4c3017c20e489d861222721dcc2b30771497e0af90508e570c0c18284090e5544c60ab9130808f011c3a74fbf846a0b7a54ac5bf1f7d0ee618082ff0d32058c1dc498586122612549ca9302ea2a5292ec303060a496e03a806f00592b3e58a8235159d387670e8092a4b309ec7eb525785423f5e18183011fad495615e8b0ca4a703cc4105251870a263a45cc329064e0c0c18082d104e1228618082ff1137226c450837d11713e2e7c58e0a941b0e1c1bb8a0c954710d427441f5807607d254ac17306020c145498a9502f6049c2688aa2a49f0c0c18082971fad4836148824b2419493601b808f0dca1c548494e2589a23892898c4cb2261465e0969196a4971c3c0da519799fa465c0098f48a457052491552498d021a82923cf5b0dbd1a8636386c30cb21a8419c52458cea360a921c54d0af949060a18be08d2f0a4c34b523f86e206ca91ecd2509d541ce00080949913157c6444221844241cc2a782149c0f00d4703523b8eae1bda8c2c34f230948e60c980b4a46f13440c9851ea38f0a948e35205889a481291ac1771ce148c601a9230a467012c7cac4551f2948c611b8d169d1f100c25e87658eca4332735c1931d1d104e2b982370ab239ac2094db1855636c2838c04b046e41c473c522f86ce05c2916c14f245719ec27546978996057434b52298916489e243882aa44b18f418c52239d0e2cf23d0c0370f4148867cb85c88f0f1e1c7b94edf89823b7c777521f829a3a043c8cd251fa91c962c787250f21290601c8a40a43b05cc738514d8ee23f523c3d14d0e1a1e1a90dc4af1065486673e87709db73b6c78c52038ab2480a90bc03b02820c24065521581be128a19fc1eb067d484e147828d191507d618481f4a42300dc01d8bc28e3f052c184871f0129483e1638ef8a41b00fc8ea51ffa3fe05c4090520b8dfa1c82444c573111127f684d808293f727ec4c5858b13f9310e0998c42a37f0b1c8df4b3396622ccc19c4bbf8c4218545df520987fe150c0ec4d3f9a7e0eca903c0db0339445605d9114a40b1a648d25203851a16e43b352018d2246928ffc12702420e641cf82f8a3fb14e468f4d6386ae358c0e851fb92a247e630e848c938f271c4fe4e63849600fc0ef8e63151947de30083ff238a061c17c82c5047d47d63008f9aa3e7119417c51f1830614ec0ea424988ba3aa211fc249047e0ce21b5c2c506d547961ec81d4a2730e640934ff99ff247942f0506f80b2109420d42ad82c60fcc1568699077644e4835910c9baf0ccc19080fc844f088c11383388d2f0d9c837468786ce049a1dbc4cb02c60d9c1db81250d0e1a5c01380c31bae09da8f2c5bf23c9395672a8ebca3df442421551bd8a6646f28f6c2970bc517ce12b85f3055a4432781c5f908923c0a8f5c5331a3d0bbe17782ed04e547a629f846ea3cf116c75451e586ce178c34a91189c5314cc7144fb19f62134c39351e3889a) (ReplayFast.packedGroup 6 0x214c42a8e170b0a162c42885490ad5385e322862710ae175c846884699d70c240024cb3843e0b420fbc7b11c2e02ba0f8c03500c900160fb800503e12e1e3398ebc96d72dac6428ceb16c52dae5b58cb304662e1a5b5c235046e2daa62bc55919a5300662b817b18013a3e29684c102ee114c8b18eb90efe00248bd4e75881210aa701ce0318e5396630e861709ad383e30086829c1341f43cb49d188a63a3a4e5ce091396161c4e84e098b1a162c5344e0398ea37962ac8c5e882f3504016841701d2128a341c53924c5174e34185d30d26434a6e1c0311d2d36b60be8ede99f73c4467d90169b2b3c2c7ea4d919f5a1b8c37d8d5b01da04fc2438a588d0f05cc3434d7d890e25026bbc17b2125119e29984669ac7120479b4d4b8c76266a682c44b212933fe0778f36941f009c093447588ee11d40924a079ab61bec52c4663a0121f32189c34d06250e0e1ed866286ff0e3c1bf8a0686e70dcc1c58383141d270e22889c299e308cc675c239192d29b62019134948b06fc8b847bb845229b22bac5751489198622e87ba878b0f143304c9f888e410a537c429233d0e66073839881c7038c7a940178116005a52fc08b1b2129660198f74949b110c7bb4a4182a63fa251ec6cb0db528ee10a8ed5043128e62978fec92ab41dc225803d12aa16648484a35806a41c2519ce091f5928c621d851e9457108c8624a298a76498a513c45b0112340439e800d1e69287e2dc84590bd528762019178942304ec22e81751cfa1b7c7d5800100063d0a505c0091413050c6f249eb80b234124f4c44f02c236b24e1c2a30b7e0274222801d1d5a09da4dece550bc926be2dc8f831ebd267e30e8566932f0a040f94955885211aa49cc29b20d124de2dc8ff4918b0af46c448c380a21b823a9c56913791d0e22e8f7c8b2b383c37843c181ce049a0e9c1d31e8207521ccc5171d990c3e21481d18bf646ba0e3c2991c0503466d08053217d02ae0908f1d189101ce2a281c700e6111c0ed8743198d01ce2ca839903b611bc2148449088e112c0558f151f9e368471c817300e6329c66883c1189101ce24581731c723c54243814d01a201cc93e8e81243e1b7c6258cfd24e501ce71c8053087a10ec21c807322560742068c1bd109102ae2ca839903b6111c0558c17061e1b7c740827b050e0a341478c0f18160344608474f82a22902187c0ab03b611bc214830f0b291d0e2458487119d0c3e15d8c1b0ed60ba460f40ab857629342ca839903b6111c36f80ab061d16ae01c8090861f00dc1878cbb051e42a2187cd3304f60a1c1468ca7192603461f9905881571b7c2ca839903b611bc214844708720c3c05580eb00e201ec03b80d11d0209ec886927c81a31bdc36f85471d0209ec14385c7006e03446ca40ab85760fdc0eb81d902e604a40aa80ab0dda1c142d58e8104f60a1c82c8eaf187116ae01b8095051a49cc618430f861e0aec65f82ed19850c3e147830e8b2b111c2248cd5038e33341cc8595183a3c547e78da119b6313c0b9852908a6125476f459d85260be22caccd505763f1c68343bd8f661b7a1ccc44708962f840ed846f0852071c224844b17be0e6478a8da117c63d84294849514c50e665f28be705762e645f482eda11e097673a82e8840710ec0558ff32031074612e81d080e700fc6be807322cd07460e8803f0f9e394410f820322c90ba62b985b908aa17aa12ec3370c26192c2448d9713c1080e191825d03be00b407080bf03ae074c0b783a9073209da0edc2e905da080c037822f0b3a0ef401f8447091603d423081c70892112c21d82bb03b60f3c1ec83db03aa148409484a30b56009c3a185950b4e3fac10c827b0e9e32a4653921f179d1d3e3a7906517c11d3e8328be517c62f7c7898be88e8701a4175927f0b8f121c65345ab88723652248cc39195205f460741db840610e4174925d05da087c03783bd007e03d467f861305a23f3c0ed42e9877a00fc2238461089610f421d83eb0b260204029805709220ef401f846101020fac2ce844922ce080c07b82e92162084432085650c2239622cec3bd08c2111c225843d0876094468285ff233e0fac2c9805709230b441e783d907a6075413b8127053205ba1dec5fb09223c5423083bd0b26080c223844b0576167417591b3090e324c6698d89194d167622384610916112408180690b56112c3a1921101d618042ce833f0b8e439c15c45ab992616ac66947439786328c51a45c79d02053437186fb019a02ec61c8bfb18623134628823520cd16764f5833f13d112462238203091603d423081c70892112c25180690bf6040c2ce84870b2a1ab42488cd9192a16ae2ac8a348923121c294849114a6328c5e1459d998e324c6698a3d19a108f619e823c8b2b28cc51884ab1471164e00d8021010115be51d89ae892314a490f8a530b8e29621f5c023003a02021f4c14d24050f061438e70877b080c07b85fb23010eae13f8287193d080e23081c70106087c17681d1040616ac1688f151b4206141a1c4a312710cfe93e806885d7121c5f042478c421282101c1c703a2118404182ed043e0b4478a8da100a60614251807f007e46041ac893883a30f3c1ec81d6838f016483b8425083608a4123854508de071c176859905a2080c1e781d0838f41dc2128545038e09ec123822900b2106c21e80810106)))) (q (q (ReplayFast.packedGroup 6 0x112c30f860d00a60e3c01e8d7b053615b43f485fb00d216ae5328b028b331d5c847456795b20ca4193831d0656159c2cc85f5166516662b387b50cfa1f0483b8aad06520c9c16887ab152a2c5a2b3c5990f6a19f43e09077155a49542c28329064e0b442e2856708ba16ac01e87410c4e459c56747418ae6225a2d5c5c50b0a187c306856515de1d042b985aa8acf17142c28329064e0b4418183010ace1f2413c85b70f8d1f2601e91668acf17142c2861f0c1a159c56a82350ab226323e3caa91afe2b543a085530b921e6c3748d328f8319f45568a7b047201143a38b0c8f6f33e47af47b58bf618522d5cb0d057a11742dc85eb0f3e2b9c2d58a9a8cfb17ec5814599845e17ec18e832904c2166483b867c8efb112c84e4747857a1174850467d95b22c34556867d15dd16662cc86148e8300fc8b44381958a08cc53b437b86020bfc1ba895d0d760dec3a0837d070225623a0c30105fe263c1c8895a86eb0c0417f874106ea49423a0c30105fe25641b8895a8cfb014422b82bd21410dee1b78327063a0c0417f86ab0d6a1af420089d9134226644eb89c906f63de44b287b5037e1f2c80a897e8cc726b44e789d30d76161c4eb462f86020bfc6db830105fe0ddc1c3898e8c4f1f6c85080431af516ae2d58ac88c0b452c16f458b99e20ca4193831d06562a2411a8a728a1f227c1b888a889c3215c47844df827e31d21d5c13318790e9e214810286c709049208bb6865b083c1968bab02562ee21a4cba9026e2f820eec03f03b90cb60a18ba2859304dc5d24241829a04fc63740a1806e028207cc64f1f4603e458f420187562fbc1408bc683f3132c26380c483bb09040ee41cf88b63b2a0e4c335059101c6038834f07ee03f2083c5f10bbd02860a68fc51e4a0352038c0710c0a028410f81f9213502861d3834f1e3602840838071114e0d3c4b18605065a10040e7807109622292083c0a1069e258c302832d0802073c10081c3020e138431783810cbe198c3e387c10f721d0418a864103920d24258897d216e260a1a4c963069e18141968401038621820e4c3c306c5041e1a789630c0a0cb420081cf11ca143c050d0b911a60d3c4b18605065a10040e481cf217213ec4648201069e258c302832d0802070c03890b909be02844c08a230786041c1c0865f0f9a1d1c3e483150c4a198a050c20109be0d3c4b18605065a10040e181cf066a01c485c82ff0c4e162c1a4858d0cfa0e046508235047232345b98e51007e0c54305864119da296c35580a08cfb42e41a7918714410d2626f862706921edc3be88a30cc70e0433e458b92f626741e181070702197c331867c8403421c4b18605069e0cb420081c9039e42e4100884c879b162c1e689748b17162c4af858712c1162e2c5858d12e10806100884884e3018c0804201896221520fcc1f9040209c2302c2ff0c0a0cc41f7884a8aff16142bf4739899613da285c7390a1631bc0978c488e7332ec620813118cd142e0a4813d1851028609491852136371428587d70e7202840fe802d087e1482287c4b111e9142e21d85208a13143c28488630a0e216a284c5090a16236a302c34f0c0a463a3ebc34f0fad258e1a780ff069e0c543208a8d213523b6300846c83bb077410a46058c0a0c52473c15102722ad239cc73911ce053462148e78e722e9a287c8e711aa143c42e48578b1623b2425c34f01f91ce60a581350e711f5e18a860b01890f364bc858912c501c6038909a81f3272c4ea8a6a80e30d3c1e680710802077c14880f8845b12943f140718392070c1a783cd03be0c543028607231e291c3eb82010416099c038843b02420d3c18a86090042212c1164851829a052c65d4071879a0d3c18a8605231e1f5c13381cf04160804304884b1a6a11a403880fe909703fc848830f0af51f5e1e6834f062a181c3028a470c82077c17f87d70052499c07f48419cf60a141438bd88faf070c0e4834f062a0f34302918f0c0e291c09089df01fd03e61a7831501f21904858473b8066121c8ca46cf9f86108233fc1750f7e492a333ccfd0e1e424a322c03114650c2e0bd852b097a0c2a316c17b1e7e438c849462ba48a3d42314c17b23cd175e29984c50316437c8558da90d4a3d422cfc5bf053a3e140ef85e10bc6158c2ae8e550cd236fc31184d3088915262659108882b3eb40a38de6871f00f404e431382f61d0a102c201062507fe42a81ff109e18a485b864510a620ec2c3884710a2081439d8465109a12ac4258415221d081642a8849204612d420a859f103a187481241ff90aa214c0ff88411ef2161431582051092408c25a881d108e1f5c41d858b10a2152469b4205908e18fc2c2866710a2162c41d91f9040a20f40f388410c5a25442e285d710ae0e3c82286cf0f9219fc26c848a8ccf1524333462b90aa07fc4208f790b0a18ac41d858b10a2152470b863f0ad5385e42a81ff10823de4315883b0b1621442a488470b0a408c69bc4150af518ae42a81ff10823de431588528faf0d5c03d8d368c571614423862b0e77207425b873a8c5701ec84685f904bd07fe0ff906b1c2d07fe320885310aa081c41d81ff0c8a189c31588571092175c42385a18b4247ea0ffc85310aa16142c5884710a215240ff86678cce212c255873b88ca21320ffc7d72046105439d80e3045607fa70bc6411076) (q (ReplayFast.packedGroup 6 0x131c6208699054221e48cc48a581e235b43698c470dba46f462548a382660eac02280f1189e30c444bc28d1c310eae44b8871027e04cc614814b0252228c4528bfb0bae229c36e83aa914f150468f88a7198231142098e5b185d229e03183f31b1e46d407f8357237d22965fd85850a82439461b8c3b00be1ec45218691238613ec263848d0a32182436748a3912e21c409988a321ca30fa451c13f026630a452485ff1871225e438813f026630a444b88a18bea292244bc897006e04cc72386d515ce4104627489790e204fc0998c29009600dc44b88a1050e41043718d5b1146378c5ff48a3808602c415d8d2d1899228652485f5189d227e2f884231f75225e2238541188e108c234487fa082340c68d4879a252448a438c133029a3122083c68f020d21a62248d1890cf0c8c18f81a08bb717542ed844490cb0a7c04e4863846600d433148618dd63a5228cc5192075216e25e84591f49215e1cf91249097131485947e98b7235fa3eec2871ebe1e4c3cd8d010dd2346c00090408fb7231465047d9850232823e6cca1050208cc85347c99caa178a3e3c5bf08a211123e0d01702fa130474d473b9bc237bc39d47a1850e1e8463a47af8b860da40e347a184f63f5c2df87a1050609fc2248c5f1a7215847c285630aba0aec639835d18ce2b047fe8369185241546df862718e2111471d847d08f231bc3d78c0318ee34c43da8b570062466c89d8c6c8f6b014c73047af82763c5c0be86ed0e0a0432313c4cd0889157e22485f10abe189c2f147a184f616fc3d084490bc91e86141868f18cd0c5631e83148e8308e4853473797da0672395d0cd1e163a7a33ec2a32191198e0228d5c89c7138c3cb4637a01e03f2317c28d1b3510c690782c70861189e34286228387070c861462187b23aaa1a8c3d922c10c5e31b8351062d03a60748bca80e3403c038461f87423e22306c16520a116ae00d8120891f16fc15187370bc50c7604b8a4915ee136c53d860d063a1884195848f01fe121c078882a8b4719d4760458b861224ba2b6c0bb0e05159e2dc845d0ed9136e56c920d15b2136c9278b0889b72c3404b861f0c1a17142b684db0b562c0c30a907714d215cc57744db95b2025c18e832b0852095c23780830a8a03f2233c4bf1ff50c1629d846c86030c0418284d12055110637186fb083b02ec39d4391897a3ae21c0c8ef2436235a181c8190ec50bfe21491ba8427111c23340978c022b6404b827b1fae084c04b82ff05022b2217fc3810bf62cb2109c09704f63f5c04b8213050e01a2109c3910426025c13d830305fe11042d1841d0431110604b827b06060bfc108841d80822a6a109c601012e09ec194831d04c2084a1c8c1e70702025c13d803f23aa09441c88b2d050e10745524381812e09ec7eb83810b0a180404b827b0c3e1834194831d08822b7c1468ac30426098401f8565228911061c085850c02025c13d8329063a0c0c180828704fe110456943818b0a180404b827b06520c74181830107020e4420e8a97088322e413b82130882451c130441d812e180413d8329063a41a4130821315910e4692c80968703025c13d8fd700d2180404b828115b1084e30f860d05fe1594109437b8062360a1bac7af1b35025e3008096864f136c50e40978bea025c1938aa716622b642b3861f06520dd42c18b170bf62cb42b9837b151e36bc3f582bb228e3624569437b8062466a1bac5fb012e0c9c5538ad90ace1854596907721122a3a193c0970ace17ec1bd8327083a2af2193c09706f62af404b8a9b0bf62b642b38545064e0dd46d08fcf1e2a05cc55c8e7116550c9e56c8567064e36bc78a82bb16060e043af8aef1e322bf2193c329064e0c7419582610b162c545448dd30dbe1d5c1c890cd163a175c594458b86561884250860d063a196c2c58a81047221c443984ab10f1162e6fe8a7a883b0cac02f902f177d0dee54d837b161a2b642fd86150ace183418e832b0b72162c395805f084200bc05880af177e196c28d90411b060aec37386750e6210722c5cb030b72185456c85671afe2bbc6fe85730fd629ec8a38ac886eb0dd4548441d9b661b021c8c5b9010e0c0458a8a1d219e12fc5948e25156d0e063d382e915dd0dee56c85fb0ace149c29c853f08ca10743d086e70dbe1b943cc87570eee0dec7448b0d0b720e045948cbd1afe21fc14c8ad08703021c3ee8f5a86f72c9c58d8b1d1e322c421bacb191bfa2cba04bc56715b2189c194831d0f1e096c04b829f1592219453d40978ace189c3c7809715c22b64194831d04b62b241ba823314f50dd617f8984812f1e3c04b806915b2159c3138ae10c3e18342b68329063a096c2c5830105fe0dd44ae85fb06f61ad430a8a650cc625a41c88992812f159c56c831d0f1e112c30d83270c420cac04b872b0cfa00943a080b304d211141c084010f4a15140b086ab09ae128429143818f820ca42b38ad90c4e0c7412d862f11420e04435462f8f820ca42b38ad90c4e0c7412d87b50c5e162e2fd858a8f83186c30684f10d351ed62b3862715d629dc6608ae3158a104c2fd8ae88e83159c56c878f0652025c3958627063a096c52285fb0b161d04435858b06020bfc434886714f60dc45758ae3158a104c5744741951e2cb45988b1724622b4a33ec0970652189c18e825b1af617ec2c587d88c4f) (ReplayFast.packedGroup 6 0x38e460b4a81890e21224fec0330c5127de78486da8c2f179c00e82af0b7e185c93649f196c215645c049dd863e0c4242bc3a110ad17f62fe8f9a8867014421949bd854616fc53589bc8f930a8c2df8a6b0f9127260a98dcc93870a0413e8cc092fb133c22241078566041a40bc817169d25e61b38e2492ef361485c8ddc92b7052484b48f19efe2f2245fc4cb117d23a626587f691a716fc15091e0917f0574313483f898a1112407c495101d206e1a5831083eb302c71c8c82802300440fa48179f962dc240ac7c3057a3e2a408c3e322a120360458f8e86d30a948eb41fd86d209da00fc01f03f9202e00f897c8bb7007c2ed4809803e256a403c01f12f1039600f80e48c43007c3104227803e089a038c01f00e103a600f80e88c6f007c31b47c7803e1f1a20bc01f082d201600f89c29007007c8a34801803e3d723fdc01f1af5199600f86648447007c11147f9803e3db23fbc01f1ae907ee00f81fa888b007c222402d803e00b2193cd83064e1b7a3fac17110a51fce16b883e85e3299417847f189a244e46cf47ef898e132482a91228ca7417c4fe46179caa181c30b8ec28867194c77341f3802a10cc91081f28fd70f6468682d08fcf2e1c13b410d9d4e04323f1c2351d451f8600f844f071e131470f8dae8fbf1dd437d80ce8fb3054463347d39eaa25c23a8c031176d1ae60a88e428c6705cc0c98eaf1851189637d9158845705f422d813b1e65035631f8e00819f035400180ce844b007c112822b00591636474858d11e116be20184bd1cbd162600f84470a6611146ed8d97149915ee1d580948ad333c465a8239046e321a290c9f713ea16244c4449d84e634e4787440d87ee1b1a205cf7f192910260188d5e847b0a14645422d85161f620f5c22f133506661918dea80570664861401f8fbe1fbc23287ef003e1ab43e940298bf610aa012c28518e9007e3f9840b003e0094290807d0102018c3f788bf005600a435c86bb093a16a47f585690c4a10241168801102e200c402821d0b1207ac11e44098816007c012852100fa02043f780290b5242bc3f0423d870e08f2014c0290fe100ae3f7840b003e009429080810fd6103420485970af500a64f8840b0a4200ac014801f004a1f9c03e88bf09561f8a290c7ef0bf639d43ef449d8c66007c012808100fa16942b4443f877e1d441b04439998215bc4bb89dc88171fbc204840b0872119429f8539093a1ae43f88809094e122c4034439887211a44698521150210fa290c5210b5e1fe43fb8a8f0fe91fe63fc8a8f095a20323fcc8110966202a290c5211036204425b88148a431fe43fd84ab0fed10fe21f840b0812127425080e70a41234e21c84691392234a548c0630855206e25784ad10352a3e25484a50ff12a261e98f8495031aa43e9c02b003e009401487d2939316b43ef43618cbe0efc1bb83608fa71f4c3f348d380f639d2425cbd90cf62f8238fc03b0e3d034606890468c4f16fc4e4453582c6234a1c5c40b0c4d076e29a884a81f3192c07c40d181a2076a1bfc38b06fd29de22991a28faf113c93841c386aa070a06cc0d90fad29ce2238e288a3311e428c4a6b803a3b82052c03101491a8632686a094d300dc769471f85121c7a1dbd131076d293621e8a4c8b6716cc71b4a658522398a523c0351b9129162019176946709f46474a2382fa30a228bc517033921c638c876c875b31840958c38867f0cfc93d434990e20d221cec3ad073928868a084e6941f04ec62049f18fbe11943f747d3881610243f884b709561f4c81287e293bf12fc50e45dd8e4e17724ecc0311ac9275e82a821493ab08e433149d382be3fa22b2c6390ac9082e7888f631a4d07f60fe820b0059272e2df83670542283c13b49c986ce0a847e449ad8ac22f924d0c449055217e42f14983889217d485d497f930605044bf499d899e41524cdc2870e8e0af40008d2a9333115473b48db86ae236a164c87105922f424c7c31d157926160ef82991de9260e634897f029e2ee2496c92d096612dc4f849818c7e47ea1f5c24f007e020c1f5834f042125fe4bf813f02862f6a4bfcc69176925f602a916c92f70f441e780b292f30d5c807925b01fd08161d6820487470d2c1d1840092eb131427e49719e8a02d24b4c3ab12cb2edc0958ba88453193c114833892c706648a4495d80722f5a4adcf6d1bf517862fa85e092b3335462b8c9291df0f8c0a28d2891cb10ec23448db843e0d422efc2b30bbd234e2a190848a0b1a8c36043ab829a0eac0998c4883b711bc23481db1b5d0eae09983ab0a0a2d3a452cd010b721cf40068d1a8a0b04fc0998c29118204fc0998c29114a04a4469850511b643bc5fd8daf0576311c6268c4b04bb097478c4505825204cc09f8c29114a236c46990ef088e15040a5845d0b7231046238c4d1896349c3d585731f2212543af875d187212ec3d3876f1b1e13e42f480eb0902141425c48db888e15042628d611c520c1431d899b11af1a9428e48d382663142460c4470a8222a62148468914f10a47de48a5827e04cc6148a49114201a2451c5f508d921e62df82a111810eae438813f026630a4094814b075603c401b88a310f11066328864f0831228e620829911461a448e148a38886131469c8c4b0576116c6b2487990e2052c099813f18520eac2238541006e228c2df88a52212))) (q (q (ReplayFast.packedGroup 6 0x56c26585ab1ef526f622889bc8f5f3e144d387f707a63bea324ce8d0365191e46987f70f5e2b0a2f7c6470c9217ba2fec9330bf9067e34488088183131424b9033018227e40cf851e9a330b2c7e04d0d8b7e11122fbc44d0bed340e0f1871e8a6f058c29b4cffa1462572084d23f021133b60968e728bef1a342fb8670996739948788db8876f0fcc1db43c19a820f0424f4c358c5e40a4371465182ea30d20d0cd8b02460b140d043b785260eda20fc651083d2a968518aa4834303840d04aa5875639ca164c4d9059104866a0849f09a6048221bc403097e021c2dc84370e1229143cf87590ae63e5420785e90012124c34e8aa48777190c1dd46718b7e47b20f2c67103c91fd64bf87f4944f20343ac4543851e150a3efd1551eb23cda33cc1430fbe48aa301cd3d0cf219dc301437982e60de24e5c4bd144d1f062df92748d2b04dc3e0467399221fa466543d9880a180a18fc5b91a2109d68e38c1a83cb19cc22241e3a4ae0a842df827506ce09dc01381e303ca0b4487c8331063e0f644e591b108761a5469f85e4991f45d415e879b0e66382a571c33515c52a8e6ac91749467156451946078cf61b9c37287990eee2a8c8af450585060a1c660431186323dc4188834b0c0e141249ec2351f191e1649e8ffe81b303643c244e38cf6138c8af4c6b8ab2232a634c04d1b250246143804d012123e635988f886370a1418482350ab20c6a026c6e7009a1b7a621c2831c3930f6141900298770af417644cd899a128261bc80119a52a264d386eb951242b2287c64d2491106e20d907f0dd5082636186c704123fac2874a2f8cf6100c25f880d0e7a1d643b88a2e974b1f0c5d286ec985f060c616c15503a91bce26281831c96038c28f438d857a0a0c37686f30f2a1cc449b838d05c1302601c90bc97972f2c6544bff983e337478e8c50941f283c65d81391891283e0a88a0e949702ec09a8a4a97af12543c34bd1851a487a5e5c791194d107e327841e8f8b41cc3e24bc7829632e2026c7310f4e34040264bbf85020a1c5e146d18da21b7c80247bd8a5a1ef25dac0ef103d1ef622d84c1025e1ef46e7476588a61d925d5c79119a92e9e0008d1a914b45d463b47638dda001c3b1450d8a1a22925d2c2831aa11436330850d0e85265e11a8559132d2e8e81391911aad2e1e7b081f687071b1c1c186c496e7204401b8ed90e212b7e11c8ef70e5127de56f841c8d7308e44fb8de08a87054482d86b8881b150c348840c933f182c4cf4b3381e64082598c44521c21082597cfb71e312cb62dc92469613121c52a4b03883a3d647ea48fd828223f23f6c5b90fda3d6a54ad0cb1ba5219e43390c293d7362c1d547dd943a17ae36f8e808b9f3bdc6e943cb87963362213c1751b9d0f2e2ac8c9486bf109c4f5431b8b9e3e5c002421d81de20d2008c011242d013614385b9057a11743ee899b1a3619843e18743068217ac10e835f009a0f2c18d41f1952a07c2562c04b21d928be4be8f6909d1034e0698f5909d1289629788e0944701246e94a1b806e33fa50cc99b0fba08bc8dc49ed87562fc409b8bae8cdb19b42224627854216fc7fc81551612189a496c92d13d9285e2df829d0bc523be5448cb2845b0b4c1164589898a1622319c18b0c651f9e096867e8bc32b14635455fa4be2c0a06ac65101a9157622187e6865311242f041c9865207220fec5c303f9030626680c0890b1574242455b8ab6157a452c0891149174e04b85d290af0a0c477463f90ae384a2b3c0890acd123e227848e83930ccc0e445a18c7e168224cc1cb0105068e07281a28183030424c43eb807e02041f58e50942b41e427b4a1388b636b24f6c9ed125128365068c1918e205d46254a0d9446300c0bb8bfa93b71e4466c499d899a267244dc03f049e0d3c03e489983320702287c50f1432284c1be8a2e8dd711ec016458d8b1a21da287ca0d142e0dc451243779136143c1bb838711310dfe01886ea86f33bc4090437386e6276c1bf8a1506f2286a1b9c3df06e6276a375c04508b63a8437580a69657052c76c4b298dc6356c7504b27985a405c6044b1d81e2408252fc13b097e297a2d1c4bb0b451cde39b80ae9637311c7388cc88c4b00e424386248f7b1c4438787051a021ef258cc0091e652c5e29780ef0ad92c56190840096231c7c642828319191c7e144827f19411896184895d0e3e189437144e59f3e13920fec2a103f92c2626a8fb09607114415187c902a6027a3e4c4510f912bf691d80d2944705ec5114aeba40a0eaa074c0e909451cee05d873a95d33654693410d82fa043251cc453092a14a487a4395828e28e2183c30707292b8688f8ae095c70ccc1908057018a088a570ce5909ae182c2b54adf9e463aba23ec47d01892b5624582eb10912b4e1478d3295a30a3c1438ca085eb07540ec88db05e9160e1258d80844b08942c14acf82960eac6c58cc0958b051c0a28cc48bbf1a642ef4ac3898e415255ec1df01c925f625f918a85e30a4417841dd853a269c7c281dd1e591e1600d901e8b7716f44be44858b761542241c48509061e1213ac5bf054209d255cd06d07552ade26484448fa705cc73e4245848a09543e94aa98612052c0674aa7817610ca552cff102e6148a21fc377087d2a5e06b83aa952b002490b438f88a20e3a11ec0c3024d08b6116823c951f) (ReplayFast.packedGroup 6 0x41a4830841702ca09ec0088cab19be332c40a8cbe802311744988011057a1e1c11a87ab0d9100464988ca100221d648478ca4802332b438e86f90ab20042498cc830f563242364c6c918a50c4e0bd83131e76424a247c48f14ee306c7b28c0b020627947ee81a501f62d240798237123e417c69a893094ef3d9472b8fdd034a03ec22e8a7702060a5468a802f166a2ce45c78f6b18b52ce65bf80f310460a2c65f4b3588ba2cd45c080f321063aa259ac559110e0a2c5b880f310612a4e7b58c3094ef0a5468a9111005e056c5b080f31d5205d46184a3d8bfe10a48ec495f89a23432404c4291a391d1e5f0806b0e8e2024430c5f51c8920265cc886110122cf4022895f1a023a545e74a3582e642aa404c80910c228f4022895f1a02435c5f14809946a31ec4308a35147a011429984c508ba257c6808e6d014e05cc54982bb1b46147c24d84970a6613146cb8447052236f440483d70d1208fc7a88a151302397251ec861167928d651a8bdf1efe2f8a51ac861179a257c8de8bde92bf1b4c7158b3c8b4f3fac2d38db890c3263443048f18a7e4802430d0e5007e2184478820d1742111c5cd8801173e28f43ae878314ee2e4c2df895389961112478cc6317422e6c61d8b9690c300fc20b90e510c121b62e0821490c330145ef421583be36e4878821489b71804179c2d309b6092c01f829103be32cc6dc82f905e618441a58071079e1f3a33ec2910cf91d1e035874712a621844788b95166a21b42f8910721be2e6c7c38b9e90db2cd40798b95172e08cc12f8ba1146a21b45cd8d2721fa11945cf852d10e523c64308953167203cc59d85f1220e437c478803512bd2cee4a98861167203cc5e28b3b006a20044afc62912bd2cee87e8bc896732cec59c85f1220e437c59f8bb916812ce659d8b3904be2d0c11a85f510ed21864a98b9910c22d1459d8b390f0e469c5a149538bee254a5e2c0f3100223c401a862917d628d45f9495397322f148e88952979303cc4fe8bc8978b31e44788b3d01e600d43148be291e323c45e24c7998f2254c63dc5ff0846084a4a9cb3d178603cc08181a517ce180465180fb12a531e65e68533098a2f0c63c87b317bd31e63698e0716791d1e03590e50e8d1066837907708324a0c2bb85bf0fee322471747478e8e26362148dd48e8f1d1c5cc4787846a0a044c64747980a1e1c3a3420da0de41dc212907f04191e1e22e8bdf20de124c87e87f717c6132c29687868e8f2f945e78bc324221d1c5f34c63888e1094603c53f08d11d1e11a82bd05021d1a602cbcf0f562f920e6c1cd19dd105e8379077084a41fc64f841696c710a42ff91e88f0f2f8c3c38ba8949717e443c40118516004236bc6d70ddd01ae5e98c6f00d62f4c6028c07182e1e3c525830f16c530ce4318b7a96c72dec4318ca69497321452590a516c5292e225902d085239340af8d05190a32746468a4b1865301e0358bd3180a301c5bd8aa70bfe28a46314c6582a6394a631ccc70dba3342603c5ff205a10a412b849908dd30165e98be0954f108c2ff8fe280af015c63645b398c242945ab4057954e31c202ac05700aa47742d94bd5995230e48088aa719492f4e8d3806a977346ac3e14b5997be1b745f149c18846371a4afcbd310c62f22430cbcf10c62f0a35cc5ff149101ae03586b9177230144308b5918f6301456189c118c5218663d8861206e31e2430c7ab20f6318a35cc06b0d722f8466989c1182e2dec5618ca68d7301ac66986b9083601ac83d8cc700d621843d58c1690c301ac65346b997c201ae03586b912be301c5ad804521ca391c4308c6492bf1ae48728c0318c22b0c5ab46b998e62edc81b8f6518c231b43d58c028cfb376c659420da1fa105a035cbd502c20264727806b192e083460d859190c62dfa106c591195501ae2c8806b02c20264727825f13ce09ec6ce801d12be1d0411c86b901e20aec33e820c92bf2d245b082bd046a0a8c4af459185a601ae4c7806b0b212f568728d611aca2e845ea90a5168535965cc8bcf15862cf26b0cbe521ca2e648778bdf0f562f3a3b0c04b0ec1354621591b2931b0af401d87478e8e0b7c0058d510e590836020820d13ca247c3eb8d352136264a4afc04104be006c10689f1131a257c13387d71f522dc409a8b4e8837112c01e8059084a393420d49c198de26ae3009112891f17e42478d1e80d743bc6ce89e702c21504524804121ca0a8c017820d04be303c6558b69190601a402280f10ab208dc03589c5123e12ac25889c1137611cc2c489aa98772f9c61d8b98947b423c78c8b9e8b23393c2158dc685e3160c178406b846e15640358a3d0b21041e2b081069abf0e6c477821085eb0ffc7cd864d05e935763c88c949ab31e4466d4d39889e132c69c425384a60bda6a8c71d132d261601f81df059a2614310401181de004269fc487245934f60a78c97189a00ec5e0c309097e02ec0694a3f978228fa69cc15b09f934de6678051183d34d6605830918212d2e15d82f08fa31f4434f4a8582ea468233cc487061203bc33c4209a1f60822178c24b05e11b260ba8f8c8907120c3644a83950a2d2c5418c688a1b34042864d3389962d42698c0331be2377a695c4d1088934a6870844491a70a742df844d11a61794349910a9387270c64c4d2785a633c412f8876958708e401986628b57)) (q (ReplayFast.packedGroup 6 0x2f9c2c281030ab2180452d423b884a46ca05cc0f1011e028436f86e31a02356c37d8d6900ca033415f82c1067a02e411d42c38b7e0a5c86482c31d210f0e2dc848708ba107425f86f70df61c042b38e7f1cfa1dd420384050786180c274450d90c6318220ccb6914f229f40488b80876f0edc656420980623aa202bc4d917a6111c20c805701e2190c3c68c35195a20042df8ca919f61b7461c85491949015e26c8bd30832082402b8b57006e2d84223854116d214345c085f10b32473c5bc459984fe1f0c3768ae712ba02545758b708a1b410437386df0f4e340422e86610a1a1d0c34e8a351505106610480570d7213645e98b57008a317c67f8c67149630d463a420989b22f4c02b82090852230462f857b0be2084c630841918da1f0c3768ae712ba21e4633457b806e14de6308c75157e2aec048428995962b1c6418091193108265b1805789b22f4c02b82890412325c29b80f10f1a111c2bd85bf100232d436e8cfb1962152461f457b81e21e340228897196d14de01c8b5b15162a1c5b68541057a09fc0488b8f0a6e2dd488b920517160eac6408b508a6f00e45458a8701222e3c15e844712ba1b7c68085bf1002341c5c58b8514a234cc884449199e2198a104c0570512097c26c8bd3006e14dc104804501e22b0c72382490daa1b4c5738d010af608dc4ae8ca1092203ec41044918a82445c90284908af720043fb8c8709962c9a104c4d917a6015c144853704122d5c12f85410af6058c90283ab16d208d413f82a112ad15ee3ed871f12ba1b9c3988b69057a3efa104cb5d16a60af42a08209222e48145b283ab14ae2d32104c541088e2d7c61e83df0d1a17d4104453788ba14dc02280f11c8e276436a82bb15ce00dc6cd808f04f615bc0948ab88a6f00dc22e85370fd22dbc15e823504fe3e3416f81730e5a2b3c76c453796ba2d9c53a8a7101210a2629b8289082e31ca144c53700ae0a2426c8bd30af6011469186d515ce257420b8a4b18cd15ee20b8b568a6f015c14484d917a614dc2bd8b5b186a31fa2bdc0390a8215ec0b183f31b1e0754075817304922dfa2bdc44708ea1b2229bc28909b22f4c29b8c751c0646dc5ab453788ea0eac901844d80d22922144c28918be105e2a08d1e851313645e9803716c2317c64c854101e2092481081732426058c879405789b22f4c02b8289082e31cc26c8bd308ba318415e82350f421e1c7c68c7510021fdc2658a0c882f00e48778541082e32ac13f844d19961f0c58286ed08662b9c902857a889b09fc01c8ccb0f8632fc59586ec88672c040488cde882f105c3d587871142333220bc3b7114232b21dbc28d0ab23d7c3c9859919490a2664b893121de317a02bc53700ae0a2445f83b71c0631cc26c8bd318ea0a347af87930eae423c63681230036105a144c0570a6e13645e984330d2631cc22691eb0bf244046338289029600e46388edb18d91a4e0ab844d099615042fc91c31f5e1a4c3f5848c886713645e9847518e6319c2198c7488eb055c2658541088e470c7d7863b091a11dc23a8e4b0cde0ffc3009209215e1b12219c14b2405015e29b8057149613645e9885f0866337c6268447051a3c740ed8cd8886743bc21940578a6e13645e986d71852111c42f91eb0bf24404633813900ad217e6398969240631d236bc54121de347c22384330d93337c65f828b189a3c7466c86518c020c12219c3ab240601a46278ccd21be02ec2198cda8a6f13645e98c5f0a6e19441dbc541088e3ebc4d883b68a6f325c36b8541088e43bc6c780eb006e30c464880bb0756423c3ac86c90df23adc29b46518996325c0ab8541088e43bc8e18faf0ca218ec64c848d0bf21fae30e856b23c51b5e64b90ef0ca2326488186c9986232441058c948ca3322c648861795a6472484744ff851e02521e7c06b0e8e19fc30b8e57034a03ec1e784ff01e61e3432844ff9cae069407d83cf1f96069407d815b09fe1b245b846519f96056c27f86d6879f0f3c321d0a519050f3e077815b16ba0af47e58b5d034a2d7c1f1814111fe23ec87c83cf1629185e008867f034a03ec30b86430ca2217c0d280fb16d20af40b280ef169e06940ba812b11ee1fac47d465195262d82321c1a501f6185c321865110bf03cc314878d806a01141198f008ca32dc40778b69025e2d3a321c0ef1906322c0978c308c2f113c2ff90df1fba185a31ec52d17ad185e0d2819b052a185c88881290c7a190c0798f67103e208c65e817505163002321c1a501de2dc40cd8b81141a0a2c486463d81de2d847b38651103d13fe22783190c7a190c27f46d799421b2607788fc8cff00442cac42920c2327c0d2819b141a17ec42f458f97aa3282008c595002104be1f18175025e163a314cf6b1871165602090128b2332b41768ca48b1f16543a1448f8a5a19fa008c48f0022306c2c7825f1816303c11a81a501f603bc410458f983600f48169069082e059413d8c0b181e30542c78ee113c9163e2b982350b1e1e3438e8d350009004624780110c52325c2c88caa8c53097c53b86d70c521eac11a86c9034a2de487e87c701f62df426580ef02f6066c4854629889e2da407980350c5232a42df883e94ef1b5c53b87870d922e0253bc6d70206097c5b48cad046e156443a46d799062d84364c0f319e21b5c74a4011807a3b8401e848f205a) (ReplayFast.packedGroup 6 0x114e22985ae88b7156c434410d88b6043224cc5d90ba5082610483b71de629fc32142098ca62da46558ca7098a011429d845d01e21d8419e8e470412329415d86d502e6269c573851f195a125c24c85108ca711748728b7b067a2c7415d827b238912660b1858887d3101402b83e9057a14ec24c803f0ca614dc17f85668a6f171429b87ab160a00dc219466199a61eac66346538a764244212822f08d246ec4cd844900d117ce22481df0b7e20044d3829d0b760e2c57d88ef13ad159e66f87ab199914de5788aed18d10fa6187898f00ae10142b3853b007e14dc1f480590be50fa6655845d194a100c847875915ce3a0417f8cad0b722b4440683e88acf101402b85670c5f43bc6858ca68acf14ec29b8ca71956329422390df10021bcc01b908f00d20eac3ac81db15ce2b4404a440580ae10142b3450f8bf6143a30ac4490f81101620290a51679101615e874709b214ec202842908d201cc175848b1401101620285fd8bfa185483b4405953600fc202462795c60b42202c2d3153e2f7c20284490b7e269c3fc838b11de415477e456780ae263c2b38627179e18bc3a34643852247da317c1df0522440c29d8a9f17ce2cf4317836b1fb2126c11f91f48c5f03c401985b915322a7426c82eb08ba02245d48349097e0f0e11583c28c4f189c5e7824d849a46a2313cd51179d17f602c803f0a7617ce212906f20ee424489588e509360634679456780ae159c51e8bce8acf2f3c29bd10309b514465688d9a8a1b00c44ea449191d638cc46e4407852236e46b38d4923e6251a1dec0f1051e408217ac4bd0a52150a178c5b9051e388a164c2ed05760bc215fc5450c020bd2144c48701e208ae33d814f09d21dc43ba873d0df6004c066405780ae021405580a118de1e4463840ab810a015c05580a10456317c14482bf0a1a2d5a15fc22b052710a4818428985a6263c56081f28457317c01c853718be31bc51e8c75051a2d5c31786e30df62d5c07d848b090e03c455489270526319a0f9c4491e0616fc3fc838b0e4d02ae02b80850142317c05591fd18e6231463040ab9c0631bc63a828d1d163d7a050cbb7010b015c04280a101560afc16483bd057a117418781f3007209fc0f683750dbe106468087c316f2151444f41f388ba2d8464a8acd15920114018837504560a248ef81f318610ef61878566859302ac5e1830f080d0afe02b808501422f2c5e741f38be2189a055c2bf01560afc0f98203059223144ed42c99aba080e66988c5192507ce3a38bc317ca2f8c25e852903e62f9c164842504050b265f282bd17be15cc2a285f514ce34ec50242bf877a2f3c6558c83194e32a429482c9057e329483784931426487c6818c38857f14a422e8495057e423a164cca919062f4465640a1810a015c29d82c90142144424882bd08ba159c2f9803904fe07b41ba86df0832340444f87c316f117ce5b08fc71d29159e6198c928a230af429d8499885211a4039889081430b240428057061e2f3c5b48c83194e171c0788fc501421b8c18486fb194210741f4c0d718710b26042805705920fa4055c491015609fc15e845d118a0dd45bf40ab81562d82248cbc3080f218c59e43e987d214ec01b840704fe122c24881ed118a1b7c5828d010866053424387c3089216fc4248881199649d4150816e892323146694407806e325c3d58289192211247e9440598762f921f4c2ff09160bac15e8bc302062f9461d8be717be328c2128a0300e64252164c08500ae0b241decbcf194e0ede7798b6885932f3c16482ff889217d418242c99906329c29d82ff084a46ec0348039078e32841fb8c2f0592480c65542ff876e32aa15fc4bd0eb21d7457387830e9e1444650869d0a8a17d4347919c840717d48d741f3846a117404482810ab226bc00381f2815700c4248408580ae0b4c4c782bf07d2080c0558084838b151474940ab861e122c3c88b7d1186053424380f11992212441581cb1455021610183e919a2324c0559107198e125404286dd16f502168838c930bfe10a42f98257010a2144329846f1976126490a830912cd02ae66a828d01562dec31786df0eae43342b38cc6815717fc2148257010a164c23791c109320714055420387d2440c29d85ff05fe28ac182843b077a10141018ccd186a2de2101c5ff0a760c146cc843b14560bfc881845d01120ffc0c68187126617f417b827b0576101c1ba8203169e2e0425f8a44880b2d844618c90877b324c5bd8cc719aa0ef431743e9880a180c1f44599829a3f521f4c5990916151430091b30c860fa466f8bd119b10fa6330842507d119860a684872406336c7898ccc8c8732542948b088b331664301c5451a3d16666498cd50fd2334a202c4050a76440c1ff86010c9a061c182843b031a094c2cc83e99de62dfc1f48b808b333bcc5b0425380e6094a202d103192633542dc8c57051a1d9c09483ab10a20fcc8f8433d81e22762101c6ed0eb2080a15fc2bf2206015c3a382eb09162f8c294854511910afe02b874705a6263c15f833d17ca10142b3c423236510165f385b9179a022459e840517be27445f144058bfe0ffc2a2864d060a061c21d818d126617f417b8407080a2f7a203c1831fb2038c1338126880b2a6454e85b908ba02241a48ba9145e0f0a19ec2eb09162f942ff8429146d0afe5e182eb0916))))) (q (q (q (ReplayFast.packedGroup 6 0x93405cc4bd0f1e02e43e68c8a849b336465e8ca9050a1d02115c5b916fa2dc45b484bd0a52121c271417f93560242069c15f0556444205cc0330b7211740448288814f16e45be8b7116c219ec06940a595463a52048c0910156336c5f3844d175502460d280a3010a003422e817f0b0a08ac12680910a220a940f380b881230934115817f034a028c042800d014a144401880a701210a9615e828706e9024657a8af90122329a053c5fb0a8a0fdc326844710f614d420686551baa110c2cd85a50aa238ea052c24d045605fc2c281a5014602140f3800d08ba2b440538d9b06ea0af456d8ad70149029e568845d14fa29e45b88b690832013415e800101260e34053424d845605fc2dc81a501460034055845d011201ac5f18b3d179e12f42948e950dda15142fd8302845705fc0d280a3049a02120bfc5b9001a02ac0bf822b054a144421983b6854b11740448be3167a2f3c5f284bd1d2a1d8c4ea422b834a028c04280ab04560a941f985450c0247142a382c5129108ae115817f01560afc29485450c02238215fc5b91a2232f2115c17f0b7206940518085015611740448be304560a9429482d3063a13642a28601057e206409482eb1edd08ae0558be30a521364044884b17b212f42dc854507fe180451688191eb61e4c3b885cb0712139a0bfc1a501460034035817f05920bc40b18447001a0fdc348900d0a6a131c115848d04f60eea178c00d034a028c035817f15a208aa164cb7b0866329a115cb1d0a2105fe0bf80a3034a01ac042800d04560a948728601238a3e6c5bd82bb045e0dfa115c0a3034a01ac00690e516f60ef465d417f81460694035800d015633445be843319521804524400d81560694051800d011a112c0358e4d02fe0b244aa822a859305fc006844b1c9a028c0d2808d00d602ac20d822b99b6313c7838ccc82ff0c3c0bf41eb890e08aa0e7c0891992312c3218cbc82ff028c0d2800d011a01ac8168129007a274c2258e4d0156106c83d878f0c4a163a006c0ab02fe00346ac8be6801b0c3c0d280a3010a00fc055800d039b109402c906f20ee42440e6807e801b05fc00681a50146021401f80ab03a607ac25e8537039d07ae1b582c883a72f7c5f28c3b179d00360d280a3010a0c3c006815580d20bca006c17f03d616e40d280a3010a342c26c80ab08ba022417885830576122c243814d05ea00347ea81d30ee205543fe8f5a85eb33241768cd885e305fc0f581a50146021468580ab059212f417a8cb91f2232fa164ccbd199233648478d5305e107ae2dc81a50146021468580ab01122f8c5ef927908a505fe0bf81eb19aa01a465690ef0a8246b42b341eb861e02ac0d280a3010a00fc035817f05920dac0f585371956073c2c884c10576453c61c436b943232a2164c1a50146021403581eb061e14dc6508cab0c2e32920f5c03f0c5e07ac84841cf99563e44652417f8146069403580850156342c0bf8cdb19aa33345b184750416313a0bfc1a501460214685806b08ba16e40bf81cf0b060a9415d9081001a074c1b584cb05910dae15290810b0601cc125803f0cf9074e62382ed1899073e05181a5010a342c0e78cbb19722d8c65f836b1f21073e05181a5010a02ac0e981a5014601ac0bf86d1039d0dae0bf81a50146021405584c103a6073a164ccc705da334a0e9c2d3063a092c685803f151a0a440ef8db90c82420410a80e906d63fac4c08611080e3a120e7c1a5014602146858c49188e2d8c6268b4b05d905fe0d280a3010a342c0558cd119922d8c1648cd881a714a425e8487029e00ec184885b0026034a006c17d039e3c440068e9c81570fa405581d308a205fc2dd925f065316fc1518a6b1d79074e05581d3145201a405583e902fe112c05190a5034a02340358b4f090e12fc09b822b24de2dc2115d1750cf638220e9c0ab07d20ca42258a2902fe49bc05181a5011a01ac26c845d011226ac65080690b8e00cc61c85b901e212fc115417f8a76060c268815302fe074a194c0ab07d226ac5b442098ac216fc77240ab834a028c202820901560fa419485d90be2158432980310cc608bc7d1859e8ca729fc2cfc5f1089216fc14e8fd70b3e0e2c22d45d9834a028c202820907d242942ec4329834a028c2028209057a02ac1f4845d0ca61a3c1948e95006227541ba86ed05062b9c65f926501ae3132194c44914fe29ec2df829d0ff20e2c82a83288d1f194c0d280a3080a0824347803113aa30da347c65307d220045bd4653834a028c202820907d21764219c03113aa2c1421945d985a6144601b841884130c740d280a30156079c20283e904121614288910316d2200465380b98062011456b8adb09b211742e3814d017114461f481a5014602ac202831d041216140f3824d15b62b5c5b48cad006202942888a97011d0fa60d280a307d21e3c0d280a307d217645148d05085200f47f4812913a6290429d9039011a01ac3128ee100d1189622e80890b72189465f8ccb189a190e0288a2e8c4b0af41768c91063632e22ecc0a3034a0fa43c781a501460fa401e8e4f0a7640e47f48a4113a6341409484290bb2320c2e38ca5195630e4650908f00760c2405d8afc8bb30694051907b07d1174e0318d2683c7415c0f145af88061d920f9d24f03e50b0e92782c28ab7053431241c98642072223fc4d308fd) (q (ReplayFast.packedGroup 6 0x3a400685b9021a05e45b08fb90dbe272c5be85390a5e122c07d80ef1af905e606f90e516f6043601780e9011a003422e810d028e14bc0bc85ff04ae10a48e080830b2603ac24580371f561b9438a81b5043b05cc8ff81691501078e2978147011a00dc7d586e50e2a06d40b991ff186105e601780e90b721174006810d0a5e325c7dc86df13963364300853911c104366498fb90dbe1b94680871519a617fc12b842908de470404185930a4e03ac54280a9811a31248ff8173038636d405440fd827e424a027c13f08ba1b7c68081790dca1c5437186fb19fa00e40ba80bb1f323a6405481b3222a485c065804f09860b0419d86cc81bf03f408680df005e03a42df84490bf243fc8848671097619d45b08b7b0072051c2978ec0821b037c07e802f021a00e42fc84490b0a03a42df82971e0619c433a86390ad6127415d822b198e051c2978ec10976376a086c5f9089216142df82971e0619c431c849d057608ac64840fd81be292c06f8585052e3c0c2fc84490ce218e488c85bf093a0b1477d87f681bf00bc2c2800d0206078c0868059084a41bc10e80df1ae203f403a835b0c0226ca10ec58501d20434212907f20ee020c121924305de08720f1cb610fd22e02086c1e3021a18048ec41e381d2078c6668f7f19b5078e2c2802f01d21fa42058672821b00bc0748585020600340868dd700f61604300858d215e43940f18cd5199a121c2b988cc83c7161486c8672821b03bc2c2810310624394245922712b103a601781e3021a023405180e900ad078e017808d0146015c00681e3005e02340518057001a09246858b5684930034636802f011a028c02b810d134e0aec115ceff211d0436017810d006201140068c750dc2391c0788c6f0daa2c741248ae7051e05cc04789eb18cd0436086802f011a028c02b800d03c72d5c02a8c72821b00bc04680a300ae00342c28c7516ae00fc1258d0b18da0bb415d8e67052221b2017c02f021a03cc006806301f6078c2fc8834821b078c017800d014601ac08685e7003a098c26c848b00c603ec157911108a203c42438c5f0bf216fc7818ef9058a19c413b86390c3e0d9c18c858b18cd078e0178063001a078c13180fb045603c412680a3079e3352115c00d005e018c07d822b01e60934017822b01e6003403181e301f6098c05183cf19260a54411828b19763dac7e58c48845716e4006802f03c6117404480a300d60a2415282ab222205646148abb157e08aa152c00d18cd0a260198289097a18043418c70849b1364914422b81e200cc24385b908ba022425f81370785078e01781a381461d1c08680f30a5e0034031817f81f60282086c00d176d028641a882908ca20ba02acd0b049600fc02a4085826205d490c9154805f00bc0428263167a003401f824b1a16028402ac4290bfe1cd402a90f6814300341318bb71a16028426d40858146098c3a3402f801a00bc26c808501f6122c5ab80a5890e4072042d07b0146015c04290ff01432f7c18591fd17c5021605180570a5e2f0c26c82eb09162f9c33c8bd90c020fd404282570b3902165f38bc30206328c52d402f81461d1c1e7907b16f500360bf81a5014600bc0468085014a1364006845d1d7e02840188d690dda2b9c047808d014621440f18348814302840178791014902ae22481a281430694051802f011a05fc042800d01562df4654809120a633243d58cd8805f0294126800d01422534115804509b23e141ae802f06ce0d240868ba8805f0284006829d0b7e028c4a6822b02fe02e40178bcf13aa26b44348be4849b0034050894d01562f8a115c00d014225340508b3d01460034224817f0156068e01f85bf053a3f5c7c289a703be02e41e988ef06ce0b440d18211066a0e741cd839707d6178c23281d4814300340d280a30142073e92f84490b7e0a8c535855f013e432413b85f102a60b9c709911f137905fe301800c814b02940d280a300d60234042800d08ba05fc3018ebf039e08ac19e8b7a84570694051808d010a00342b085f11d7e15042ef889f0456093478286ed0dde2b9c3ad90cd178e32e41418728849b2de45d28b7084572da436e8ca4839f028c00681a500d6023404280ab014a180c75f845d039e09342a0822a849b2dec2868cd2845711242df829d1fae3e144d381df1e5e0f4c37582d1090a0ccc19a8321226e234c2b1865b1c7644248f78342839f0cf45b4417f814a00340558cd116fa105c8528ca881d33afc22e833c814b00340d280a300d6023404280ab014a029c0bf82b30122112401f85bf1fae078c7c289a703be3cbc33783d301d2084416881a3073a0cd42848a1708ca0faa0bfc0a3001a0694035808d010a029c01f80b98b7e0a7478640a7855217e412590590a8e2992052c1a5014601ac0468085001a02ac66880910a8233240528ca90f56229c66c40a5855217e412582f9055a2992048c03f06be0732006c0ab034a028c0068091011a112c03580a51702336c0788695189e29040a98041013e32643c6829519590296048844b001a05fc053926f01460694046806b015608ac05c8cbd014a32a2053caa701a6098c05181a5011a01ac2dc80ab08ba02240538033039e12f44e882891971073e2dc80a3034a023403580ab08ba32f40a78c65039d05fe048844b001a05fc93780a3034a023403580ab0456) (ReplayFast.packedGroup 6 0x2eba121c44711e108ae3488e8281bf052429780ef090e037a110c1750f790876426846510a508364be8773084d080e26887b283a7111c5398d4b1d050686826816a81bf0f8c8ad404d8342037c006804d1eca395c0dacb831ed63142026c04d02a9037e06f81a1801a32ba06fc0df009a41ec0aac00d17d1037e0068cd7091603ec052408585d620aa02bd1bd0dbd0136026800d1ae605e436f8cdd00ae335c64f842500e346f4667405789b214bc243848b0a722322026c00d218e2e0a01ccd47012500be6928f20801b021402680a3005e01ac0468057007200fc038800d18de437463987ab041a31b2042c0a3009a00bc035808d010900be06f80391dc600ba097c0411e560ad4044cf85134e077c6af80b8805f0034017804d01be00e4630904d18ea037c81684d9001a05ac094903708960af4026845d011216e46368403090e3dbc63382ed025e10a4639412fa2ea1e5c3bb8d3f18e2149c67a8d2a8073013401c800d16ad037e02680a300ae00bc00681df01be16fc14e89a705ce3cbc45c81a305a20cd4190812f014600340178039009a015c06f89a70346055426c829d09162cdc3d08487110105564d381df053a16fc17382d106420cd445c8f2f16aa04be01f87ce810b00bc006808481bf0034026802f010b15ec5db4071801a00bc0268c6080b30a8492b85bf20ee109402c906f083e348423c845b0a9e432417390ac80a314e444a404d81460134046805100e213644a683ce80e3003401c804d00a201c407782bd005e028c042903720a60874330407180a2013401c802f01bd014602680a300e200442ca8039009a014403884d9011a028c1e7850100222e045b8881523a22de2038c051057a013401c802f001a028c0778071010a40dc10e866101d310a402a408581de08745bd407181de0af40268039005e00340518071205a04a410e831319a101c65bd81e316f901460268039005e028c5b48cad0cfe00bc026803916d240b483485b908ba329c2e3852f010a30e40ac8ca10cf20a6c641404d809a03a440080a3001a00e402680710e8e014415e80e901de04fc189815508ba04bc66c87ab199241bc6a080a31a421eb42658c95141a09fc49e412f8be221e465e812f11d2312a0aac80116f903a602880a300e21d1c0268039005e00341b18b7b15ee0c4c6688293040600fc2f9405180e201340178ca700a220046544051814601c43a3802f027e03bc653804d0a5a1f9c79f8c3900a2132c6908ca480e30134224852f00e203bc0f181b50ada2f8c4af8ba880e314bc0268449005e2f3c7fd84bb1a19013601c802f014601c402684d90e8e1444077813f062603a40348cdb042610a4212856681d304fc01b82bd08ba0a1c6c9887f03421b8c00485ef0df6032c17d8c68809b01c400680a306c601343a38af915ea31a466a404d80e20af401c802f08ba028c297815501de0c4c24381b517ce01340e980e920ee016401f85710a9e464c016879f0f5202dc37c86f5174e28220dac0371f8a1b7c3718d010df6282c68d404d857a117405185b9009a323c5f18bd9036a49e468d905d0dda1bc434e8dab0e2a13ac0dd867507be14e42fd86c2836b2a6c83b906f0936125c2b885790aee464c3d1871503760f7c29c850e80e300e40178b69179e00dc09f808f0dbe1d5c0388ca7131a32ac8478c63194901c6017813f006e32b404786e50e2a35dc65487770dc61bec077852f00e2282469f81b509a202dc3438ca0843b1364243848b1126068c41541e3890e050c0778f3d034f0004077862c8347375c168832f22d506863cf87a90f4e2b9c3998fcd034e024a026c287009905562888b3c81d32efc0268bc30f0e2f92026c2bd08ba3c8437386df0f4e34042f791930f8601342b8907715d9037e7718b6880e332b461c85b9142100e6031802f001a16cc85280df0072028c0178ca7079e01c422591570c51037e0798063005e003426c80fb0b8e122c4154071834600e6017800d08ba431c01c8c6080ab17ec8ec4039857a1e841ba402f82aa17dc01c829101d2037c02a80ef005e00dc00680fb14f605540518b81034235cc37186fb0c0224ac1478b7100e21a445a78d631ea106865be8179827e35cc0bd86e50e2a424a0aac00d01d2015406f8b7b024714bc07d810d81de028206fc02f218e03a2054c0f30a5e1052038c15d024601c4061858880e3068434b4039805e03a4863803880ab018c01c80e9001a02a408684d90a5e015401f824b052236e454681df1a1608842d380df19be16fc2fc8f8513420be44da834b00e2202c35b91fd058620bc25184890ae90436054800d00aa00fc1488d0b0442037c66985f719bd037e1488a8d007e169c12581550bf2138443b40a9801a171402a84da809f05146a384fe8073439406f802f01d204340278b7b028e2dfc2ff8b6100723eac372877717021124338867521aa2df453f81f2809f00bc074808d001a117402781470a5e02a401c8fab0dca1c540bc85ff04ae10a40418593238203ac0da848b043905e60bc80390a5e051c66f84490ce2168c2248f030bb619c20bcc5f919bd02a62978147192e17fc12b84292382020c2c980eb006e078c0ba8b190e05013e01780e9001a324c66985ff04ae10a4041859323822024075803908ba2c84591813f011e013c36f8d010151043687280df005e))) (q (q (ReplayFast.packedGroup 6 0x180429d8ccf161a2c3c00b405180ae003466b8ce302aa03d433a802b047632bc02882870376149c05f405782aa003402b8b8301860034022802b0a82333c36e8aa50de63372061c15500ae003407a8b830062338c223867521ca32bc1439041085e360c36f85b71a02152441f8e6d18a205f466e405782aa03d4015800d21de338c66790e5195e00345868b0f088e00ac2a080571b263ebc0ab86df0c761234680861d01860de47c040f5837203d40aa8069014600340c18d37199e180465781c100d20034657800d19ae115c015848b029a0a443c88d930c0e337466180d711923e8462841c18056111c87d8057850e00340518bff00ae364a0c1c1830c020146034800d195e335c015848b05221e4466e85fb19c201445c185fd1936040c6354183801a00ac8778b83008a111c87d8aa481eb06e40e08155001a333c0f18cd711e62384038c4dd1bf1005e182843d00e603d462884bf0276100c01b8071017609ec00b40f5860a10ec0c18e9307fe063407a825283c70034015844721f6314400690df041633720e0c1b9001a06ec0aa8b83038200340e5cef319ad0706524802a8377109423741b980561504006853b17d2335c3c88cdc836b19ec243831b1a79069e01e902d04ae072c81c417b85a6097c0818b7f13e22d3c11a900082eb112c93741218076121c5e040df84721cea05fc14d090e48f474040918882374a038c13b006e121c74080bb0dbe1b8c37287570df61ddc272406f96fa14a45bd406d8c163a92015c00d005631da028c0311ba608e4594404da43e31c2015c04d00a200ac124800d05222c5c2168b88805700ac400804d05120146028803d1dc200aa028c00d00a201340da4051805601340368169100200ac026806d02ce028c094805121fe0162036c04d001a01bc81680fb00da07040d3406d80da00aa037c02b009a01b4245832d001a0a5a036c5f508921a3429f84fd1f3a13f43c284fa809b00ac026844912be003466b81e319b9014600680a301de337469b8f3e809b132c3fb802b801a338c028804d0056003406f8cd680a301bc036402b809a01bc015805100e20034048879d18a102460068b8280e300345bb8f6b188901460158051089601bc02684cb02b601c474180ef01f601b41f18091028223fa048c5330d4e074c28e407180560144037804d05a6028c07780fb00e20f8c0a0815b11fe0664708853f024234e448389050d6212ac4844071801a00ac077806f16ee27f465e402b81460134169806f00a2418403890df012201b41f1800d18a205d442c802b01de209a048c9630d5642aa038c04d00de0144830806d07c60b4c00680a30336092c42c8899176901b60068cc280a301b4026806f00a201c2036c0bf00de01340368090817f0134028806f001a02fc0aa820d07c605ec67380a9172105ee026806f00a202fc0aa820d07c600342f0850501261b9438a817b037214bc5998b888373178404986e50e2a1b9c3a581bb037203cc0b982a5171105ee0068293037606e4079817b171908360068cc50c8a2dda05fc04d00a201bc03680718a0a00345998b8280db0134028806f001a2fe45a38bdd01e60f8c14291a700da2fda028c05100e202fa048c00d17f22fc45d78bdd0a5e0832038c07100a201bc02682d3001a028c0b38a730902055409f809107c608841268c5d01de05d447b896311fd0936026806f00e20554282800d098a111c14e84448443059c29984c50056074c28f4091988a33040778d93006e1b8c37d8f3680e30144037804d00e200346608c5d044233a2038c05100de013400680710a5a32f41f180ef04990146037800d00a202444bf8171034f03bc0d342a58cf60e4c93b4091801a338c006806f009a02445f48505088e34ac268829d8b6e04fc66183e301261b9438a86e70f3214cc22380ef006e06cc0b9851f131a33846bf88570b9235e464d822f0aa619d401f81df142a085a048c00d012201c6037804d02aa1414077807080a301bc006805102e225fc14e40918a5a3372038c13f0072024c0bd86e5197a1c54408405180de013400680510122327c2128be90a0a04fc04980710dbd024629682d3113232f467483e3050a21f415c809103be00fc90a8637115e0d6c25588b680a30134169806f1132028c0d182a50a66014464f88b100f60b5c43942a580de013400680a310ce0a940bd8cbd17ea33a41f191511a8a2b4a152c53f10b9095e2128eb082f3051c01c406f801a05e4077807502f201bc05f904d01f507060a1812b18a902fe00680be834f122c1488902817f27b40b4829c80df3f2c006817901de01bc03ac48b052220aa037c00d009a05e40d380a305a6068c05f8257053a1344245829101f622b444982d505ae2204437839f00ea01ec0378df722a635c205fc1c3038202fc3f8429d89160a5e1488848834f3f2c006817904ae03bc0068291052e069c79f4297801a3372149c52d0a5e3392148c48719ad095e09f814317e105e60bc8165088e08ac12b817902ca40b4144c0fb001a03bc051819b0496207a12bcfcb02f300346718243009a03bc0bc8155050e35cc01b86e30df609240ba87551e6e10d4240862a849300346284179801a09240bc8cdc8493003412480ef175e123c5fa424d8492092c0d987110e1e2b9c6c98baf0f7e2fd2125c17502f63162124c13f0256) (ReplayFast.packedGroup 6 0xa2c03580b90021037e7e5801704ae01ac0d28011002e0a74076814901be09320a4c4d90bf6122c07d8487128902e61428149017101ae0fe806b0896054c04f829500d6112c0da8011023e07b425e8175051602fe0a781ea80d71e3c035829705160a740088137017d01ae0ba81fc8023005c12b808d00d60444008801701e617ec0d28e30802f018c2dc82c100b2005c816906905360a2c158809902be0a5c14e820d03f90a6e243902d025241a413d844b0cf617343cb87771a7e13a429784bf03fa393414e4017802e41a42e282c308520ab415381e3023e0a6c12642c388960b0c29c846885870b040318059205a04a422580170b720b0c0f181ed03fa3f54726877114da0a72161c0630582016481682c312720a5a161c52f041a19e414e815905150b068168017011a13640ad806b002210a464f81e303da0a7422a863c821b14bc086429b8f1e15cc14d8e790ebe1b2c3f18296853715cc025829b052e000400582350ab21c944cb429b853641a412b40138c1645ba007c013001e45f215fca1d05110af63c88292856b0a2c0a686068567121c08841f181da1c8439186fd0db607c2006c00d1a6909d6006827483eb00340fa42ad801a2792155c00d15610aa60068c24854b003455742a1801a2ab214ec00d17f50a5e0068c0a852700345cc428f801a309a145c00d18210a260068c1e84af00345a4424d801a306a125c00d155508ee141823a849308d4172423b8a5a2dca110c22111a212bc41542218952129c41b42178cce3dca106c52f01de00ec24387de84172b4c36f87570dce1e9c3cc803702960a3c04385b905d211542b98a1d1ebe3c642078d790bd2197423885550aae0f243a640f59f5a1b9438a80f4840716ec1944201801a287460a41a7850e069a0fec00d180507b60068c1883c7003460a4133801a3072071c0e300b1047e0068c0e81c7111c603405980b2329c0068a8f16f503662ff91ac812703bc49f408980be2fb43d88a430b7e0a8c3e38a6b059a201413b809f022e07f431f878b22862b8202ccb7b01120164071893917c2038c088811f007e36840ef80e51b5e0b340298bed1006024c06c912b1f9e3b3c4738ae4823f29bc6d78da110060a644c2864f1626222458f40d9927225fa049c03f00a6077c0168daf0576024c83286e7045e1e6403e8f5f0aa6361410b80d911363f3c31b40e381c6047c0888daf059a324c6d78da1057610a45f08afb15ee34bc0f6822f0dce020c3cc83511ebe154c05b411f822200f421480d081c7334c07185c50206256444340e3801a04cc15d8c170b72038c6d7811e826716e46498559046a18142e4411f801a30346bf8b9c81c700f402987fb0b8a0b4c6d08daf19260b341328559046a343c072802d084a0e9c57d8cc71c36038c69d88750ae60d5c1ac838081132dec02c811f19aa06e42df8111026602247c24145846a215a099c11119a63b8c6498cbb1b5e0aec11a82df0e5a2b9c0998fcf17c2283c604413397c231bc0a28c08823f2dec8298cd4807303bc01c4111801a305a05bc5fb0cb216d202cc0b716f60b6413d80590222078c16c805904fe324c2df8f85037202266d084491d5a111202cc00d04f60b4c8348b9d05060a1c13f8c13184a303482b8059151243744d3803f11de2ff46108c23011204cc2b98960816f00345bd8c1704f602dc088d0691b4236bc1008803022214141438b251309044613d90690402200c6d78da117de2a84142898517b502de0f1827f00a6368422480b7192600fc03e80db0b7e077c7c28445005a047c23e40b79b5e0aec0f1827b05a608bc1718fd70e5a1c1405b81b9162102de22485bf088a12ec6d7821f1b4205cc01f824f03be3e143da862106ba047c05b81111569078e13d838f17c1072e1458cea8383004403541a1834240b20ddc4cf0cd611120dcc4490bea16fc15088de836b054c7ed89c8834f024c67c89368307269c62f417d888e13da0abca4d12a505567da86c082430a342ac87b7012903d62978d0881af15c450f40c38506412205fc67b024102e68ba867b07c602ac3cb822f0e920c1c6d240aba2ea0f8c80340a790a60ebc47940a3850a0b9204cc159205901d651f843880a308cc002402b9c06273a00bc1a7206d003603a800d1de60142006c0170056003404c81cf17d1026600b800d129a2fa203ac00d00a201d45c184d90916005c224800d0132028c0468c9b195e0a440a6827f0f2221244408cdd0b7e0a84695816e8147005c77181548133005c87f8fdf02aa005c0159103001a05346678ae919b901d60068b830056005c05180a700af00fc22480ab0b7e3e144d380b901ae0e2c1b2862680a3003466b802b1142005a022c5410d320acc1dc81632332470c4d887ee802f00ac006801719c601445c180f1008a122c14880750f1e05d464d8cc321362272022c00d002e00ac6718051170600cc078804502c2026464d90e5195e08cc03286d502ea1c746618a33234e3382028c00d0056112c727803d034e393466b89d3199e31446618f0719ba341483d878f085232bc0da8c9a802f055400b800d00ae072c5c1401781ea055402b800d19c601446678017195e0a1c0068cd70cea122c0a682911b261e4405f884911021b7c66e8527075e080c0b74017801a015c66b8155029a01446678457014634dc0158ae919ba)) (q (ReplayFast.packedGroup 6 0x1bc5bf815304be08d44bd840106962652037c03b167a095c3d280fb16ae2df407e8059220e2de45c3848b092a121c049403b80762e04224814f16d2000c14180fd00b20544046836f14fe29ec05e8b5707c6215c6218f2105761b9c4d3874b0b7e2d840a28b7f0be201bc5be85bb025e34ac1c5867502da1c9c0f48972817b00ec4c18b80807703f402c831f00072dc4001806b00762df40378b3c8077112412b85f508da0c144bc8148802b11242fa846a80072dc407e8059029e2da45c08003002a2df401d8b3d010e0a1c2f580fd00b216e412b876b219e2de452192610576035a01dcb710006112c23485451f96052200ac257002a2cf422581191a0a0524234401581fa01645c085b904ae021c29c8cf508de23944bc8b4f075612fc00a8b57224240bc34582bb16f21a7422a8a450bd9005607e8059097e053c5b48b81050e021c12b8fe70dce1b7c2fd879919fa28745bf8f5f16f227c43d8817322ba071a001cb810076000c29c8b7c80072dc4001801500df03f43c88058807703f402c8b8116e2053c5b48257017a2df40018b4f000e06045ab852b0076205c59e82871e421f94596403b810e005640b8b3c800f2df407e80590b72095c3d880af16f2010c0fb806f101e114a001c0fd00b216e412b808b000605cc3d880af16f2010c2294003820a022c07e8059097a11642dc814f16d2005459e8287075639f436f80950006001c763401588b203f402c85b9029e2da43be8b61007604dc7648e7d002a100c38d8b79132e108c5bf40bd970203f402c825712f22d3c05e8b3d0272062c098413984ae02bc00c904a817b053c5b48287010e095c07e8059097e02f45ab902f0fba2de205ec0fd00b204ec25f814f16d20a1c0438a7d14f2095c7f381a70dce1b7c33b87990e6228747af8b7914861ec421182bb02e62dfc832834105c2353c1ca855504620f8405e848281fb111c07e8b3d02722df40af8b7102ca08aa0afc0fd167a057c3c78b6082bf095c09c8b7d0bae2d5c0a78b6907c60dbc64f90df03ce0c2480d8801170242340af85fb16fd057e0f38559046a26a440d8992827303f459e8139017604140a78b6902be04d43c78b6102f62d5c0a48f4924c61c2c2fa91a70e462e045198b7e82f703f459e878f16c204e40af8105088e053c5b4854108da279c0b082a30bf605ea0afc0fd167a1f5c5b8413981fa2cf47028b4e81fb095c09c8b4f132203f209cc1eb16e2053c5b481cf170202342238257020a04e40af8b7d0bae14cc2628e0d034d057e0e78b810b72053c5b4815f16ae3f9c8cb86de82bf053c5b481c104ae371c8d3815f243a02ba0f5c1eb039e2e042dc814f16d22d5c07e8b4f1fce1b7c0f8919716f907c65ab81cf1702053c5b480fd169e3f9c37186fb025a069c33a8f510902286a0f5c53f088e11b48d380aa839f1fdc2658b4f13062d5c0a78b690382200491a8b7c838329fc53d828704fe0a0c5c08b610c8e2dc207ecb5704ae132c0a78b690fee2e046c986e70dca1cc438a81c1057602cc0b9819301fa2df20e0ce0b04862dc20cbc28715ce1e5404a893702523e9a0afcc2b04ad054e722815316fa057c2a28b57029201640a78b69032e38545b841978f223f2c59e415f9c8a054c03788e082a7391402c853904ae11bc215902f144a2d5a0a7c25702be180423781c914fe29ec0a7819507da054c73482c70856091417b415f84ae053c29d8e6b0291053e12b8d13029e23b412b922304ae017c5bc804316fa021c0af8b810b7214fc229805882bf008c9078256829f057c2a28447029e18045bc8b7d04ae2e1c24a806f14c5057e223805908962cf45ab814716fa12f404384491702053c5bc8a1d2299053e73482568293053c0a48b3c82a7065c89f414f8a7e0164098cb4f16ae04c407d848b090e03bc481816b0efa08345b04149829214fc02c4149969e149c233412f88920e2c2ee41198896064c7128d2b021b09bc05940ed8bea355206fc2870b72021c01883271ba502ae0b184470a821a4429a8e8307ee1324055815503a902ae0b186bb03b242bc806406b88a201ac2de80ab088a135405cc9bd00d616f422880ab088a13544a6911f0be21f22055c5bd0c3618643078451056e1a142f2894d08b6447a035c06b0c1a381419440899f6a1a8c1ed80b280d716fc228844500d6182c30e84d3011200144a68451056e414485a8019003a02ac15b845111bd02ae5f685f10ad618fc13b406b88a21114035808988a211141518a6b04ee0ca408c809e80d70014228926b20a242d40ac801909ae02bc28a846924c617c4215800d800a25342288088800b0a242df8451000a3ca42f3801d055e09dc2fc867107420a2c0028263052e0c2400282631e0617e422886711e52179c00e82af0b7e09dc1d08273058a187c334836d0b5618e418c81cf1fbe095c08881fd01da122c07d8487125d0016151906904ae0a8c834812f000a16140e781fd002e03ec0868110800b04bc08f82a30b7e073c12681fd10d2154c0dc829704660a2c006827d03e2001200bc4d9011a0702007c01100d602e40078281002e08cc055828b1f96037a00bc01704ad003e08f80b900d600440078db101bf083414e400f851601ac00b80110172095c076800f1c1e07b2007d04f0ee21dd400786fb242d02e605c829704c6047a05cc0df052e) (ReplayFast.packedGroup 6 0x1414980170262000c09f81ed1b8600ec0f19105053904c609981ed01de14b4098824d000a0a4c09f84470512050487f81e3092a3c64747875d053a1dbc25c84810a7e1a3439c4141800a0a4c09f811f047600ec14588bf053904c60028293027e2d8c0bf811e819b005c0f680cd049a05045b1811f02620a4c09f817f847600ec14582430539050600b80cd049a000c0a08131052505060f68dc323a2078a066c0cd052616142e2801703da069429680ef02fe000c07d818d02820a2c7ee8501023e0ab4081825f19e2247a0c6c033031a056c480890708ca20d20c6c1ed034a0a740cd8a0d01763dcc47b890f0e0e33f40b284f30df61c3c145891101960e1c0db417f834a41848169037053a04a474781e2819b005c0f681a5027e0a2490182970a5a03bc0bf803f051200dc09f858503da023c36f87571e3207340f14017802226341268177002e0a240088c9f084a078c06690e5023d03360778037027e14cc262818d012a1b7c37186e50eae1bec38a840f1cf2124c004851f019a05cc7ab418d850e200409940178a66111c14980111152005c144418b849a07f408f82970512054c0a38c090dce1cc43f4824902660f8c0dc828a829f111c0fc84f8824718c432d40c18c3a18242464011829e1614091828901820a4c0028011002e0aa2060c123018204420c3c031030d03060a782890a6613146cb8447000600c401481fd054203cc0c381e303161b8c6ad86fb027e29642408f510182067a0c5c0291ae607f20c3d1271d6a086a0a7c02902460a24001814f049a17fc0c3800f052607f4088821308463cc40f14187849a044429984c51b2e07cc099414f849a047c001828900da04cc0078293006200a46e986e31ab6053c64f842303fa086c0f1414f8222048e0a781ed005207f4014812282f707b40bbc02903f9011e02383e682db051c07a415f850634b20a9c11f04fe0a5a0a7c145057905262938fbc828b0a2409ec00f000a04ca051c2391c6a37a4051413b97da088c058410d830230b2076c19304790246223883f03260434712407393ba0c42017c147005e139a036c44901d90036036807301221854224800d01b31094934400d89b200340148b5718c203646ab82bb01fa1e8469640fd80522eda06cc02918c208e4614817314be2eda006c585001902460148c6c80e710c4036c06d0006078c212903080db001414980291b2207f2014c2ff00e600a408f809101fa00a406c8293050e14ec0368e81090e0ad41fb8c2e81b3112c0da4091812200a414e4091805204cc036802901b204ec0488292827700a4098c00f0511036601480d904ae0c3c12640d980da00a406c828b0b0a04dc25f808b04ae4134149828924060a1c14b8e810bfa080436f40d9826e0a1418d8257052e121c49c86071d020a4a039c0730ca1034e22a843680e7034c169831d220614ec036802908763664001813300e619ec14583f30c0206340c3825280e700a4036910301b2034c2258293000604cc039843d05a613642458e67090e05340fa8103055a0a3452e855b13de25bc1d7828a81b3034c29d802901b2095a069c02901a626ac14940d38052440c018806d01a60a2c09983c70511034e01480d3052600c403680870a760fcc617910302660a7425f813b0262078c09e8297051a025415f86de827b00a409881e300da14ec1f98c2f053a12fc881813301a60a4c0438289246609d2098c02901a60a4c036853b07e630bc14e813b220604cc15582d3063a28ac126828924060a5c0ef90e90c020da40c3823e80db14f4036802902620a4c22784c502c213f48898445012e1a942e0812f0a3904c6098806d0052111c328811e82630bfc01481330262000c09e806d088e076c01490ef054a092c14582890416078a09ec13100da00a41268139931a000a098c13105fe01b422381db0a0a00a41268dd5049a108c56281e282630bfc036844703b608e42e785051982052c56f412f898a365c5398473149903f60148132817b0164147406d822200a60c5853d00520cac04b902f08da091c5184029831614f48178195224200a47f283db099a148a014c53d031606548c68d4307de40fc8908d87003200848178f15044e0d6c036851f08762394014846c80db361c01180210032201c29e818b03aa06546a185d7130640bc05e8f150942187411280fd00da17ec4cf842b0afe341489082bb1b0e010c05e853d1e2a062c001833f17ca019c655406d930646bc215806d0b6103f630c860b0c021b1c7cd83af0d3502f60c5853d231a02f48178d43032a091c81f83ef03aa13340c68d87004600640109121032a175c11388070f1e0d3c1088267053238940b740d7a396374a05ec18b0a7a3c5428f843b1b0e017c236802908d1019e0188d9b0dce1b8c3988d5b05c237b403340b989da0e6459840938ba21112037c05f0f62409c5f680e70a2d00ee0bb8216800f12640be40039706095c001836f00762cf42258007023201bc1018b8080df03f402c800304ae00ec59e800702322d3c09e84bf0116053c5b4867b22ea1e4c3cb8a1d0eee2de4273902f0a5e2d5a003c03b167a095c00180fd00b2053c5b48b7d08b201bc5c085b9050a45d43bc879316ae15143d28b4f000e04f43e9406f80762cf4001836f017217d4001825700762cf44a68b6106121e941b7814f16d2)))) (q (q (q (ReplayFast.packedGroup 6 0x12056c0ad000907ce0118caa83e3008c15c41ed859e00120f5c023194907a6011826083cf008c12d405380a600120f2c02304bd078e0118c82816702cc00240af815e0012058c0b10009064e0c98004830306040024185830a00120c7c18f000906260c4800483b7008c5d9405f80be00120e0c2391f6e449a0a5c14b0382076c4dc41dd83ba1294254882e83bb2354259882c828b051446a88c7096223620edc4a9137d073e13d911b00e9073670d800483931564140898a838b0714490891706fa24520cac0051a9a065486041c59246247448d89170a0e1f441e241c1896612b44db4075804601d20dac35b06a104ee09d8004835307941b641a3800a017410f80b0829724640a5891c834320dc41885871065063641b882f095620b209ec3370662067208fc0051a7602c207ac02318c21e845db408590a20252033c005050e39c40b98da1015e02cc00180430576019a030c005204e498452187b10a3234a2011c0051a26010c71c800300460214552405b909a03d440e402380460184300805a80c33464002405b80460184235805b07f2001471c82c71cd20bdc12a842a80b7001401182d3063a072476783371d0e016a030c00500460b4c18e81c908960184767833700b50186011802907f201842a28ed10cb20632030cd130009016e0028a9b03922a7c19c40238046439408f813c8047008c08f8be28047439400280850a06008c3d8818b00be1cdc073902708460724030857d0c12196c08f8a9b148644f41a8819f206a117c4a34023823e2f7c002805b0982022c2818e39000616bc2db802280b7047c0428ba88047001404282c71a2602cc011805b07aa09e20cfc7bb0a9a39642224197846e1564523920b0395062e1918f4a82ff1a8c3358ab682ef207441781af104d04c60028323065e063c4b8411f9d0e0012080c031012a3eb43ec40f583622112042c0051cd20212074c0950dca1c540748c7101ea3342074c0e91be631ba074c529097a05da042c0051c72021407489ab01f503a600280850c02064471c80e9034a35ac08083fb1cdd03a6002860121ca03a40c8817f03160724169898f023e3f440c0854507fe02cc098818c823f31dc6388c6d000a38e4001804b032e2edc63785b9010e114a042c0051c72000c078811f010904c61c1864d1bfd047e00281810389021600280e921ca38e408f842b170e06440c581c91d0e122c0428005091638e40018241033e04c46368c710e5631ba0cfc031105a023c11086e30c9619646ad833904362bba08fc829000a38e408f419b81e620d20cbcc7519b633346e18be68323001402d818f015d06360028c2b08dd062e00282cb032202ca0bfc431000905ee0a88177806228820acc7e10009054e002844b084649a20a0c005007e034208cc141027a00a408c81a0828b11940a29075094a23420a2c4a7095623220a0c00301e205140a080290232142c09e844b028a427a0a5c4a5123505160a2802901f620d42328828828b122c09e8119005205ac035877d01f6112c9318469211a05144a089430296246470785fb1c0614bc5b5414b800a16b480d8c2b2265051601480fb028a20bc2588836828b001409e844b08d2498c3be80290b523a1c07d80030b8e406c6788820828300a479c413d805204640b4832d027a2b5208cc1110232001209ec029027a31bc002814502823fdc0018031011e1b8c24380f1140d0516002813d005230a40a280031c7236840b98c6f18c212fc3d08754828b00a409e8c6f027a00a41078c2900623c9c20e41418052090209ec13d011a044209ec005011a00a4107816901de04f46d0881d21860d6c245884710aa2124258821c827b00a4107808d02d203bc79c4133800a14e491b4131890e31ba08fc0f10005044600280291c4a48bc713410f925224340d4892481d339ac00240cd800a14cc2238c2b08d101d62b78074817b15944a88f50812714cc22384c50052059c74181d311ad015e4f189f50a621e243e5869f13fe1aa428d89c6802f111c1154011850e3e4a007c4250005001602b8011000a005c03180bc800b044402b8005002e122c159852f0a722952002c0570022003c0748057000a0a4c2fc8449012e00a4155818b019a267404940cd800a0a4c01481dd0315003e06680570a72180407480290a06005c243848b02f604cc144852f01de003c4b68941052605c40b481a3229e062a074c05701d2043a088c17700ad043e0088057802e015c08840cd82520534816829280af005c159828903da14a425e813d00ad026604c815901f6240a02bcfef052501262938468808b04ac01d4017a1ca033400b81ed03fa15040878133008a227c0f188a70dba000a022c10f026603340fe811f002e07b4126804521de078c14485bf00ae0a5c11a8b2f0aa617d476b4045821e04cc06681fd0a82000c0a282930262047c024815305060114145404980921ca2098c3ab029648141454049849a012408f410f819a005c0f68145052600dc0fe8541023e092c1528447050e0a242dc8131049a05040018dd31c42360c37386750f3243ec7af829d0aae15540878a690cbe0f641b041418b720a1c01b8541088e43bc0f184031e3229a43ac829d0996065a098c11f061e0a242dc8287006e021c2a084470006374c6c186df0cea43ec14e84c123a20802066c0cd0266) (ReplayFast.packedGroup 6 0x64c292828d005203340a981270172111c07d80f100360084013883f02660a9c07e80d101ab1a246ec40d19002111c41f90ab037614cc7a880c101aa09a451d8075021e1aac49540cd823204bc26881930a4a0a3401490ab088e14cc07d83d7107e04cc400826b04de091c14980b501a235340668659021224b20b3c199039104be0978119098a14cc28e844702ce1a9423641678052059c067412f823213142238ddb107e00a454d8167025d074e03a81f1107907261aa827082a7064c0a94187807e061c0b68080836f014c05841118102236c0014061801e018207fc2430221018e03180fe81f7018c07d41b580c607a20d9c06303cd01fe03181e4800701fc00140818102000a03ec07d0005020e041800281ef03dc0014197849e000a03dc07b0005063e12c8002830f0944001407980f2000a03bc077000505b62148002807b00f4001403f807e000a029c0530005051623281448147028c003412f8a6604ba039d22500e5057e11a81c882b3057c0034153805249da0a0cd2d000d04de32581b4823f165c08f4131812237d2096cbbf000d04867748006821708b400341099082001a077ce35000d03b60488de081c7024468b40d98baa0ab2068c32b0261033e2238e8280ff014c03f408180a6020203ec05300f902e626880ec8133414c00140918472001a047c05f0841013e12b8af28093076c5de82811761005e3488243002e3d4423d8eb31f65011e02f82750842118428c91088083111c02f847b03f22cc201dc0890b8619b2011cd2b0326094c13780b2800f008c10f800703d6080402080030076087402382b103e5011e02491a7040500ee02482030076469c0f9403b8076085c10080410006001c0c381ea8083008c10f85b90076085c00381eb0092080c109828b00c6088c11f80e308520aec0f982e904ba15cc3cf821113322b9c0488159000207f410e812d09fe048414282a903c500ee011821f000e07ac2018049040600a4122821103fa469c10081f30b7215cc01d8003047e0aec39f403b805208440248203048a07f4260808b0046087c003923303d5008e02488610405001e02482030046091410b8007042214b4077822b02e60104702821d006e132c142804f1a42087a011c007042207f426080bb00820a140118049040608ac0b9810b0e0e1c2437d86e5007643bc001803301e2032c18481e313d2087427f87af043d010602482030d22001c02f80490406111c115804121d646940c78ecd04be108c05c823a80830124101853f045608ec0248203000e017c2238469084600ec8cc80c1207a1b3a01dc1fd000e084410b82970075001e1158029042e0124101844701b2000c105820d02e6064c0fe800719fa010410e812d01e600c404786e50e2a06cc37186fb017644546e583bf02120cec0238eea8083064c0fe80490406111c06c80030052085c41f805f02a608ec0f990e10842074c0b2828500d61e3c10f819703c5001e0c981fd0092080c22380d9000600a410b84c5107e14cc02f821305161bdc04c821d02a6498c11d81f321c200cc86884210902074c24b847b1ea2001c0b28665043e0a140cb868903c6188c02081e081331b7c0c981fd005233b410b404989b20464067821d042212f409b8cfd029a01240fe8eef02e6088c58180028093012410b8211026e1d5c11882890006017c04c40cf8092085c10881370eae33f411e81fd1d5e05cc111822b0006026686681ea8093084409b875709b206942958049043a034400180f3219a07ac115816d02e6087c067804104f2122c0f189f7028619e40fe80990509033e10881370eae034400190cd03d608ec024821d19ee08ac7f48267025205cc079852b034a136413c848b01f63f544fb89350eea1dec0fe86fb0e32026406781b706e20a12068c049043a04dc3b48223007a05cc0689173055d012611b81370ed2088c0b9917303d610940248141043e0a0c90f42b382e608aa11bc0031f5a1b943bb84d9046e084413c8ec485631e3c20981e2826f136409b8119042104de09b821d0ee2166209bc771046e08447ea8137028607f411e8216846f136408c416d82da01ac10e416d99fa08ac0b9805f02da085c1448eaf03f9012625e8449009208dc22c8200855f10940f542ad8a961592086ccf124a50016086800480df01bc002408981120012048c0910009036606c800481db03b400242ab970e0012154c9850009008e0119010854f48e400242a58c920012151cba300090a8639b8004853b18cc002429b804615a20ccc02303310a5e01183ac852b008c1d1429392e20012147c97b00090a3618080048517008c56c42899fa200120fbc1f700090a160118ca08507008c93e427d80460cfa13dd237000909e601185c681b7036c0024275a4c20012139cbed0009098e896800484c33d5400240d181a2001212fd0270009096e589800484af44f40024255a3120012129ce25000909367678004849738f4002424998560012123cd57000909164c880048483369c002423f9b5e001211ec7a5000908ee5218004846f426400242319f9e0012115c7b1000908966b780048447368400240b5816a001202ec05d0009087e0118cac843b008c5e7421780463182109c02315b908460118ca8841b008c56b420b80462b6a101c023194d08060118cae83fb008c61c41f5859a)) (q (ReplayFast.packedGroup 6 0x2cc02e81df0052019c223844501fe131c6e3878f0a82091404b805f04ae2704055822b0476023c1268ead0aba06143dd83fd0c120104024848d003e01cc27d86ad028901ce278837680cf008c4308029087a110c033805f149215043c780b1138202ac11590e1021209a40478141207a1ab427c81bd1259019e00b8dc700af469c548402390c2113400b80290046113c93789e702c208f46ce8019048202c40b982bb04d2111407f8057192a30c464d8c8b026a02ec7a3870b0e0e1e9c3ad8a1f219a15c40478c9080af005c0878017000e08cc014844f13ce367400c80b104d2111407f8161048206142a080b300ba371c524809704ae2704023833900fe1eec1fe860901821d4c0ec4023949204b400b800710c2371c84680231786469c03f80c517ca07c40af4023802e001c0148dd30dce1b7c37187310eae356c0c9823319e232544e090cd1921005e0db81f5002e00a40118a4900a602bc09c844700c23d846e380770a82025c02b81d90d76251c4d8815280af005c01480230272111c0308053015e3d846e380770a82292402b86ad09ea251a02bc01703c2008c00d825510c21504524806902c6012401f81f100a602bc22381a9037e00a403983728093001c0148cbd17b2019c6204023802e00a402984470a8209cc0bf802300ae1b044308017009201f40d181b705762924034805304e604e43fd802906a6093457f804f160e097458740578092005c0148139088e018402980af1ec215040118947149213d447c4049802e014c43080af030a001c524806904e606dc2a082450ff6078401480f7037a012402b814f02762bfc54f80671565015e4d8863b2306089a024c01700a602bc0e18023088e00a4139817f0a821b02011c01700a602bc2a08a4902721ab401190af037a13ea011c017027229240db824500fa0d640dd9180802f014c430853f03d2025c22381b700ba11b40578049002e015c41f84c51b2e008c130826903ce024c13e888501aa208a049c3f10125015e00b8057009214fc223846902da003c02980af08da06dc0f48861055602f4150819701c20364134844500d225a41e5852d03ba213427788c881c3218413e40d992d6221441186bb01ab06c443e40bd802e14fc0db8097032202f40e686130c9626c44f040bd888e14fc0f4886108da11a40b68243036e254c134800f055600ec00b805703ce01d403483cb111e22142838882802f014c13980af03d214fc00b80d5240d005e223846900ee11b402981b7107e008c136802d002e024a02bc53f088e11b402980af00ba06dc04b81e900ae20fc2628d9700460984134826f017a070c1a780930d220eca05ec8610a7e111c234816d00ae20fc2e080bd036e09bc1348053015e13146cb805d012e098402481e903ce038403a869107e20ecc7f5849080af0124430853f088e11a40b681b703d2015c265824312a6376c134826d01aa03f44a880d902f903560db844712a609b42658ddb0a7e11a400782ab00a602bc02e8097064a01dc0ab80d481fb218407e803f01a228ec10c831502f903f603a80e19062237444381ad036207c442783a91165015e02980af031614fc223846902da0a844308273240e03840ca80571276124202bc53f088e014c234816d015e0a844308273240e003c0708195055603f2024c8610a7e111c029846902da003c13980af012e07a4560804900ae0aac06a82a1240e03840ca81971c06047a0cbc03f15790656029810303f600fc03e411f812e111c560811f01ab1ce44a9847f01a9047e90380fd81fa298452984a9129d03f607e8943095a293a07ec4b3094a252a02bc4471ea229cc01191cc809321840f484470a7e014c234816d158211b400780af00ba06dc04b84d9032a0124281883f0046001c13089f901fa1704134826f01260fc435287a1017a0ecc02b8c7518e60c346f24049888e014c01d853f08d2003c0ca846d023e05b4057805d036e025c0f48861032e42340f5807918e6001c4308e03009207b44308e03088e1ab449d818b234a31c40f881e30a4107b64308049088e27ec0f88269048607b422240498f4201220f6c4ef12d20f320f5c53f088e11b40298469001e047c4308097036e01740cb908d1e3e05b413980af02ae09b44a992070316460403e4157805a188423b8eb302ae062a0cbc053015e00fc0ef862101a2065c2d0897683d300f47bd844f013a014c0db80af04d2099441f80e581ca0a820f3c03f01a1050681e851902f902d604881411b1a0aec02180b483cb025c139911d015d078e4f9850713fd078601e8d9c8377014c05781850375076e11e844b00a606dc01e80af19ee06141328269005a11f422241d380a602bc0c28289037700fc09781b7012e077c0e6917f005906d602c829083270b7c6c682bb008602c207fc51903ed02ce0f681890165037607f8020812f025c06e844708da14fc06ec19301ba025c4674193890e2bda02ec05d03ea02c20a9c28f07fa0932099c1a3036904be01f80f701a1049e03f810d000d043e2258545222611a42fd8a9081a3065c03e40c59b8e02ac54840b986a606d2055c9c101562922040c8c908ca233a009c053015e06dc4bf81d3007e061c0408ddd002602e41328269005a031408e8445019b118442940b99b72074a013c00f04bd0086097802100a6098a010c12f09a2) (ReplayFast.packedGroup 6 0xa1c1ef8545011a0d2401581d702e600940148091008217ec44588e100e2029a020c007050e33647388c4c8057002c0068e730dc6356c01880eb005606f46e880ae8057036c015883b06ae018a015c017001a002c00387d50062260c043802901220b6442980950bf601a436f8ce119b245f46694025802e002c006808d069200c400385451306025c01483df0a0a02140b786e70dc607540ec883d0f321cc46ad818901d6017401280b10576099c09b88431da221542fd8069068a0b7c21f8091126e3382012c00d0062001c02180ad0fe60192006c00b001a009408781da804b002c2a28017001608ac3c78057091608ec11e844b000e00a49318469001e108c0cf8cf100fe011c1349111130e26240de84b31225003600b800b00522f845f189830a8a01bc006805f05122ea42948be9045605cc11d82bb097a11642dc80250fca2032012c4590efe1e7c2899193092615c4047400d802e002c5ef854500522f8c5f082ab09160bac7f0400b802e001c0058025001a2edc225806b053e1df408c809d1f96017400c8c29054202bc19181730366005c0458c6f18ea317c6388c77097e16e475782330502116438687ff0ed90036012800700160f7c3d08d9b0dce1b7c3cc87a70eae1da4006802b008231b4866805518e1010600b8c6f04be09d42b8857918ee06e463a89370cea0104638852908b2287c15d82a2808317ec04b853909361a82015c02b18e5003600b802518de00ac6398423001900ae00387a100ce009600b8007004a1e8402980af18de3a0436f8cfd053a0132012c00b176e0056225803d10c9002e00380170016319c6378c770a7231c425e8015017e31d200ac06b002e31bc005853918e212f4293801518ce2edc07a854302f6040463a8675070e1b9c22485f50e4644bc50b855300a2317a005c017002a319c0129263176e1d443d0802b18de040437386e30e46356c0058c73113e00367768c6c8017005c637815118ee1e8404880e302b2102405a800d0576002c0b9818303de0e1c074402b804a498c5db87a118ce366c373879900ee229463a4025802e319c2fa85fb008231bc633802518ea31dc639867b22ea02443cd86e91b362edc3c7807f020600aa020c5fb0bea19d43568077015619942258bb702a20102055c017134a37042b2802518ea31dc639917501221e6c3748d9b176e1e3c03f8e03139a271425889ba802b005c0298c67002a02ac04f8151011a02bc0db8171016607c41348265007e065c0168ac10172111408e847c8173014c057803f036e025c06681108167005c63380150156027c0a8808d004a436a04fc017013d02ae5db809b802e112c01e809b02d6028e02980af036e112c01e809d013609a408b8444802b005463380a300d62eda051c0170126027e02c8c7c81271e840a88053001e02bc636817300da31c451c877f0f022b9c3ad87c480ef005c6374073802e335a02bc00700d605d408589c28093005c02c8cd6808b005c57f8afb243e2a7a019c01717ce336c90f8cd4804733447388c488043005c08c401f800e04b45f3827f1931005e0248057002e008c079801f02ca05745d48033008a2f8c3488f510902434437e86d9043603bc5ef91d117c9007e02b801701e6012400380230252218429f806f003e00845ec8be307c636ec051870f17ca1d5c8e890cd17bd007e02b8017003e1e3c07d91a7024d01be5f3806924c5012602b8017004604a4430808d0062012403781090e521b8c6ad821b026233348e88cde80df015c00b8861009203cc01880230252057462780450176336c3488f510902434469886fd01221b6466f821b23a23332024c01700de001c6e986e31ab61b7c67e803100ae086c0988017004603c40ae805702521a4402484811ea201cc8e88c471ee63322039cc4d1ee63362037c06f000e015c00b8dd30dc6356c018821b0262469c665406f802e03c40038dd30dc6356c02b806f0262474465f406f800e005c6e986e50e2a1b9c398828700ae008c09483e30549015e00f805701ea005c5db806f158a31b2037c01f00de4744639406f803e005c02b8bb701ea019e6cd86e31ab603b202bc861003e31d400b8007004604a4223878f02ca056c078803318be319c61480bb04660c2406586ff0dfa1c8c36c81cb1c5a380c636842300de11a2024ca07002d010663b81a718e9008e00f801701f6015c011801f002e01040248067104a08144108091234e31ca033c049103a019c1c288270d6a3912033c0490082007c3488c668093111c00f8017019e14fc8d3846909fa13ec1248a91099603fc057808f031618d40c640418046111c00f80170a7e39148d38469105e05dc12486b5051e1aac05880af09fa25d40a082951072110c265882d033a099c0c585070332071c099829b0389008e2238861013e008c0208109104501060118017003e001c223809f10c20104282883d018e005c00f8007088e027c43080410a0a14fc8d388851fd60122011c02300af03c400b4049896e2232011c023104501060798bb68047001c01182d9104e20d402e84470a7e469c1f886bb08d209240f2818c80470174223809f002e001c00f882100460a1c5db853f234e02e40bb4023903a2184223809f003e31d4011804104862eb2020c12b1039008e00f886109bd007e00b8dc700ae21840118a4900d2))) (q (q (ReplayFast.packedGroup 6 0x9d42bc825f0bf6374c008837b0dce154c33a8731005600c411782bb016e091c03383dd07a2000c361401b803601a400285c5000e009400e844b0f1e08ec02e802305760a04119802f0e5e356c021803b020601c403f813100b6005c03b40438bf6474a00ec01b004a001c002800b1ba60a1c373873100620aec11d401b800a001c00d801d008600ec2fd80290d0601dc75d800a803b001c002801d152a002a00ec01b007617ec3c7911300463e1c03b401b800e00142e285851446002c3c78071038201ca002c01b000a01ac00e8085000e012c5f281310db21c544ad81b917b1012e04280f3034a01b48838be305562f7c7c384951786012c416810702cd02160358983176d000e00188aa8103025c0884017812e054a009c0170025016600b805880fb005c1074079802e0d2203ac097045101c600b895880df025c1a84069802e096a033c0972239019604b81cc80c7000c71f405b800626a202bc0031169014600188b08097000c4574047802e2fc2021c01719a100ee00b8cd2806b005c57d403180060b82017c00305b900ae00182e4804b005c6634023802e324a00ec01700d62f82002c017003600740118007198e260c637910719a604c436a8ae701860012011c01b003a000c4c18007089202a43d08c6d1b3617d43738731004605cc12382bb05b602441198c730412317a011c003000e02a43d08d9b0dbe1da40118c73084640c40a4825f18ee31c42498f4c8047000c00380a90f42019a00ec01b130600747a78007009600c43d08e48803b005c7988c6e8037005c0018097003a337c048801b161633540548c750052151401188b110e6068c0a9401d80d2007463a80290a8a46bc66d802308463334155908a803b005c001801b0152335200dcbe708961e3c00d80691932444c8e98683006a31d46668e9719b5006e5f380070f1e01a42e940198006112c7f184690d7a268a006c00300fe33c4435400b802e2f82002c1b91975000e00281a50006002c07980fb0bf620d2005c0050006002c00640158892228a006c017034a0d8c24580fb01e620ac175800d1ce61b8c6ad8130801b005c2438cd28017005c0028003034a046400383e30f1e0174005829f1f9633dc00c8273015e062c90381b3021a005c0018005000e0f8c08c800b1f96069414f8cf7003202bc13992070bf6066a005c1a501f6005c24580a51975000e00281a50006005404d4003802e000c2fa8005034a06e43fa4003801a007c00b8025091600340108053015e05cc139800507be000c76885fb0206002c46488cb0a5e2562005c00523b607c400d88e3096a002a00dc017020600140d784b110aa23ac1d7895909ba23d2001c0170006001402980af01d6149c24581730016020445d400b802e0bac0bc81b48007005c012848b000a06940018169065a207400588488007005c012848b036e000c134900a8007001400e8003104606ac41e4003802e007402e81b70322149c012848b001a008402980af012e00141ef826704ca07c4001800f02da119422f84a30b02040c222803b08fe3c7c25d811d0d7e00b433a868100f203e40178a9e800706dc0018083003604948e085fb0d6646041a683b4803b005c012848b0042014c0578005034a0f7c0b88117022a111422f84630006007413b83af0d7e022430c83c1044222f2012c017001a014c05781b7012e00140d283df0c960c5c012805d008600ac13481f1008e1abc1da8169022e092c222835908be020a023c017036e014c057800d000a069404b8025062e010c015826907be011c0b4832d00b5011e02e864b00a602bc04b8005049619641ac86570206020c00785811e3e3bc42228461106a06c44704043802e014c057800d000a069404b81b700ba0c5c325848b004201d402186af0d5a11bc007816d0556160408181231e3e062c23f86808087005c03a8005034a0f7c1da81cf02d100ae00b848b019100966eb8136801b005c00281a50042061c0068105007e014c05781b7012e122c0ef805d005a044c08d8d41004e16040128849108609e41df83e507c60bf43a287b903fe192c09b80d10495009600b8005034a0f7c4bf8bbb03563ff414c85c107620854103830d1fd6430c0d0400d80a602bc0cb82a0801712d442a4005802e0034046800b000e025c01483df130615140028053036e02bc1448173030a00940de8043091600ac019822f00fa020c01f800f02da0aac02081dd046a232464985291929010e0468007050e007c585812f039900ae00b8053051205bc24580af037a06142a280970052011401581a3044a0d644f0892d0c320ebc0aa402b8106052c00782aa804b005c005800500a602bc14481b70a8a260c006808d012e00a41ef81d9069200940468007109a20ec01188db050e0112012c00b000a014c006808d0a8a0f7c0ec80f7015e06140db8007012e00a416c80450399008e00b8cdb0a523352002c0170016151400683df0046060400281d710a200aa011c017001615144c1800d011a0f7c1a48e730dbe33f401581d702e60e9400b83df00161514006808d069200ac0eb8173000e00a41438023002e002c003800d050e02341ef8545069200ac0eb81731ce61b9c3988029004a010c020812105be0aec11d8b1a8087005c04683491ce61b8c6ad81d10846390452f8c46804b005c0058007001a) (ReplayFast.packedGroup 5 0xdc4b48007003e3b72007c00b00f20074007801b0002002c00f80290065006e000801b0012002c007801d003e00a40128c951ce230c2012c00100360024005800f003a007c003802918121b9c398804100323efa011c003009100760058001001200640078007003e01f400e8023007608d4832401d8016000400d800900fa003c00f801520c630a200ac009003614bc01c400f8022000c00a801d001e2acc01281d302790096004804f006a14e40698b0e803b2c1c007401580022c2c007c00d000600440cb8065004204bc0c5400b811a0026010800b00122f8a005c00d00060044002803d19ee09940ed80a301c90026000801b00162f9c25e800905562f7c24a8a390efe1e043ad8be91e3229145f285fb10250026008800d002e000c0008a9f004e003c13a80e7093e020403a860b0c3a00fc00485fb031e19641a340099f860032000c00300d600540008059008d000600d8003013201b40358015003a11240308be317be28e41c8877f0002002437c8a08802b000c024801b003a005429381472499007600184490bea11ac4c1806b000e01dc5db81b90126319a00dc1730021006615d800c802f00141394011800a02ba006c003036d00160298003804200340018007000a00445118dd31996432c66c40118022000c5ac40118006003454880070f1e33c403f8018801b17ec001800d0022043c93182ab0a4e005c07980570142036c0e440178006001400d8c7118ee31b425e84950b72204c2d740118022000c002801b17c62f7c5f484bd092a16e42d782ab102500460018007003600140438dd30dbe004466787ed1991004600d8d91000e00146e986df0eae433466e8c7101be1514470400d8bf600a43418539001a09ec0088003000e00146e986df010e00a400d8d9118ee30a44ef8c6c8023000c002801b176e2ea45ef896517d2022c25f840308aa018c2dc8870801b124c0068003000a006c00e80dd17be2fa45d48403082211542dc8a26801b00a40018007000a31dc5db80d718d9000e0038005002200340128017176e0a1c0018c76802f003421181d0801b004412b80050b8a00ac3c7805d020633c403f800d10ea005c701402b8056004463982b30056017c0028029051201045f2402b8022095c00d80050122288c0158bb7005215145f1852910e601441a981328057024400285c50f1e0174081807f001a21d400b8de480230014008871115ce374c3898d5b005600bc3c78cf11be900be0988be480570014008871115ce374c38b87a70846009413a823b0ae2015415d8be9143e2f8a012c44b008500766c8801a8023006c0a180630035000e00285b90846)) (q (ReplayFast.packedGroup 2 0x1bc1a7808100f6077c6dc802d0532044c0094007803600040048007050e2c2a00dc00b0042011200ac009002a05340018017002a027c09f8008802b008c00580010042005c004801f002a013200cc191001d005e00780050511003e00b80110006000400c800b0012003c0b681d100aa481c041822f030e) (ReplayFast.packedGroup 1 0x6005401f8007000a00040684005801a00640324001801a00140078011002e000400180190016001c00a803f1bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26479 : (runProg 6 (evenMask 217) (s26479,get4 s26479 0) p26479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h104 h108 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z5542 u36 36),Z920,Z920⟩,⟨Z1653,Z7065,Z1653,Z1653⟩,(R u128 (R u104 Z2905 104) 128)⟩,⟨⟨(R Z190 u72 72),(R (R Z4804 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1108,Z5994,Z1108,Z1108⟩,⟨Z2117,Z7501,Z2117,Z2117⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z616 u108 108),(R Z4911 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6553 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2381,Z3420⟩,⟨⟨Z752,Z5282,Z752,Z752⟩,⟨Z1510,(R (R Z6845 u34 34) u98 98),Z1510,Z1510⟩,(R Z2645 u119 119),Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4735 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5674,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),Z7139,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z298 u69 69),(R (R Z4838 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1130 85),Z6080,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2220 u108 108),(R (R Z7633 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z666 u69 69),Z4950,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z6661,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2432 u103 103),Z3493⟩,⟨⟨Z775,Z5361,Z775,Z775⟩,⟨Z1536,Z6897,Z1536,Z1536⟩,Z2685,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4755 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,(R Z5771 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1899 101),(R (R Z7343 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1168,(R (R Z6312 u34 34) u98 98),Z1168,Z1168⟩,⟨(R u37 Z2291 37),(R (R Z7694 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3313 128)⟩,⟨⟨(R u10 Z683 10),Z5022,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1399 27),Z6726,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u104 Z2476 104),Z3589⟩,⟨⟨Z807,Z5391,Z807,Z807⟩,⟨(R u27 Z1560 27),Z6948,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4781 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1040,Z5817,Z1040,Z1040⟩,⟨(R u104 Z2049 104),(R (R Z7424 u34 34) u98 98),(R u104 Z2049 104),(R u104 Z2049 104)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6494 u34 34) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2348,(R (R (R Z7764 u34 34) u98 98) u119 119),Z2348,Z2348⟩,Z3373⟩,⟨⟨Z712,Z5083,Z712,Z712⟩,⟨(R Z1469 u21 21),(R (R Z6796 u34 34) u98 98),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2580,Z3651⟩,⟨⟨(R u65 Z866 65),Z5443,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1614,(R (R Z6995 u34 34) u98 98),Z1614,Z1614⟩,Z2802,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4560 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z5589,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7083,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4808 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,Z6014,Z1112,Z1112⟩,⟨(R (R Z2164 u98 98) u108 108),Z7509,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z639,Z4918,Z639,Z639⟩,⟨(R u10 Z1324 10),(R (R Z6558 u34 34) u98 98),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2389,Z3446⟩,⟨⟨Z758,Z5320,Z758,Z758⟩,⟨Z1514,(R Z6872 u119 119),Z1514,Z1514⟩,Z2651,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z5711 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1863 104),(R (R Z7297 u34 34) u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4847 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1134,(R Z6094 u119 119),Z1134,Z1134⟩,⟨(R u44 Z2227 44),(R (R Z7647 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u128 Z3295 128)⟩,⟨⟨Z671,Z4959,Z671,Z671⟩,⟨(R u91 Z1384 91),Z6674,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2436 44),Z3512⟩,⟨⟨Z787,Z5367,Z787,Z787⟩,⟨Z1540,(R (R Z6922 u34 34) u98 98),Z1540,Z1540⟩,Z2690,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4759 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,(R Z5780 u36 36),Z1026,Z1026⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z7356 u34 34) u98 98),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z475 10),(R (R Z4869 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1180,(R (R Z6362 u34 34) u98 98),Z1180,Z1180⟩,⟨(R u101 Z2310 101),(R (R Z7736 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3321⟩,⟨⟨Z687,Z5029,Z687,Z687⟩,⟨(R u27 Z1403 27),(R (R Z6738 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2516 121),Z3602⟩,⟨⟨Z815,Z5401,Z815,Z815⟩,⟨(R u27 Z1571 27),Z6954,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2776 u38 38) u56 56),Z3879⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4787 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),(R Z5853 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),Z7438,(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1231,Z6518,Z1231,Z1231⟩,⟨(R Z2354 u38 38),(R Z7846 u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3380⟩,⟨⟨(R Z719 u74 74),Z5121,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1482 85),(R (R Z6819 u34 34) u98 98),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2590 u98 98),Z3666⟩,⟨⟨Z896,(R Z5464 u36 36),Z896,Z896⟩,⟨(R Z1629 u64 64),(R (R (R Z6999 u34 34) u98 98) u119 119),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2827 u56 56),(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4624,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R Z5598 u36 36),Z930,Z930⟩,⟨(R Z1787 u36 36),(R (R Z7118 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),(R Z6022 u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7522 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u128 Z3200 128)⟩,⟨⟨Z644,Z4935,Z644,Z644⟩,⟨(R Z1354 u74 74),Z6578,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2403,Z3470⟩,⟨⟨Z764,Z5341,Z764,Z764⟩,⟨Z1519,(R Z6881 u119 119),Z1519,Z1519⟩,(R (R Z2673 u36 36) u56 56),Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4745 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z996,(R Z5753 u36 36),Z996,Z996⟩,⟨(R u37 Z1881 37),(R (R Z7310 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4852 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1138,(R (R Z6132 u34 34) u98 98),Z1138,Z1138⟩,⟨(R u44 Z2235 44),Z7656,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u128 Z3303 128)⟩,⟨⟨Z675,Z4985,Z675,Z675⟩,⟨(R u91 Z1389 91),(R Z6702 u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2459 u40 40) u64 64),Z3550⟩,⟨⟨Z796,(R Z5377 u36 36),Z796,Z796⟩,⟨Z1547,Z6932,Z1547,Z1547⟩,Z2695,Z3841⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4763 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5793,Z1031,Z1031⟩,⟨(R u101 Z1941 101),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z483 10),(R (R Z4873 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1199 u119 119),Z6382,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z2317 101),(R (R Z7754 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3341⟩,⟨⟨Z691,Z5039,Z691,Z691⟩,⟨(R u91 Z1424 91),Z6775,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2537,Z3615⟩,⟨⟨(R Z824 u72 72),(R Z5408 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z6976,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2780,Z3886⟩⟩,⟨⟨⟨Z176,(R (R Z4791 u8 8) u72 72),Z176,Z176⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5973,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u57 Z2076 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1248 u72 72),(R (R Z6535 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2365,Z3386⟩,⟨⟨(R Z723 u74 74),Z5178,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1501,(R (R Z6829 u34 34) u98 98),Z1501,Z1501⟩,Z2594,Z3742⟩,⟨⟨Z905,Z5478,Z905,Z905⟩,⟨(R u128 Z1645 128),(R Z7025 u119 119),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u104 Z2897 104),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4659 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z5659 u56 56),Z934,Z934⟩,⟨(R Z1812 u103 103),(R (R Z7132 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4826 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1126 85),(R (R Z6061 u34 34) u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2209,(R (R Z7528 u34 34) u98 98),Z2209,Z2209⟩,Z3204⟩,⟨⟨Z654,Z4943,Z654,Z654⟩,⟨(R Z1358 u74 74),(R Z6594 u119 119),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2421,Z3475⟩,⟨⟨Z771,Z5350,Z771,Z771⟩,⟨Z1529,(R (R Z6891 u34 34) u98 98),Z1529,Z1529⟩,Z2680,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4750 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R Z5758 u36 36),Z1008,Z1008⟩,⟨(R u101 Z1890 101),(R (R Z7333 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4857 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1147,(R Z6286 u119 119),Z1147,Z1147⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7688 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u128 Z3307 128)⟩,⟨⟨Z679,(R Z5013 u36 36),Z679,Z679⟩,⟨(R u91 Z1393 91),Z6717,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u128 (R u104 Z2469 104) 128),Z3570⟩,⟨⟨(R Z801 u8 8),Z5383,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,Z6940,Z1551,Z1551⟩,(R u37 Z2703 37),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4773 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,Z5800,Z1035,Z1035⟩,⟨(R u37 Z1972 37),(R Z7390 u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u91 Z541 91),(R (R Z4880 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,(R (R Z6454 u34 34) u98 98),Z1212,Z1212⟩,⟨Z2329,(R (R Z7759 u34 34) u98 98),Z2329,Z2329⟩,Z3355⟩,⟨⟨Z705,Z5075,Z705,Z705⟩,⟨(R u91 Z1429 91),Z6787,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2554,Z3644⟩,⟨⟨(R Z829 u72 72),Z5417,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6982 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2793,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4796 u8 8) u72 72),Z183,Z183⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5989 u34 34) u98 98),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z7455,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3175⟩,⟨⟨(R Z612 u74 74),Z4905,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1253 u72 72),(R (R Z6547 u34 34) u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2377,Z3413⟩,⟨⟨Z729,Z5184,Z729,Z729⟩,⟨Z1505,(R (R Z6839 u34 34) u98 98),Z1505,Z1505⟩,Z2630,Z3747⟩,⟨⟨Z911,Z5491,Z911,Z911⟩,⟨Z1649,(R Z7034 u119 119),Z1649,Z1649⟩,(R u104 Z2901 104),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4444,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z5553,Z921,Z921⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7072 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z192 u72 72),(R (R Z4805 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1109,Z6009,Z1109,Z1109⟩,⟨(R u44 Z2118 44),(R (R Z7502 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3192⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4912,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6554 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2382,Z3441⟩,⟨⟨Z754,Z5292,Z754,Z754⟩,⟨Z1511,(R (R (R Z6846 u34 34) u98 98) u119 119),Z1511,Z1511⟩,(R Z2646 u119 119),Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4736 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5677,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1850 104),Z7159,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u121 Z2945 121)⟩,⟨⟨Z300,(R (R Z4840 u8 8) u72 72),Z300,Z300⟩,⟨(R u85 Z1131 85),Z6082,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2221 u108 108),Z7640,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z668 u69 69),Z4951,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z6663,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2433 u103 103),Z3495⟩,⟨⟨Z776,(R Z5363 u36 36),Z776,Z776⟩,⟨Z1537,Z6917,Z1537,Z1537⟩,Z2686,Z3822⟩⟩,⟨⟨⟨Z88,(R (R Z4756 u8 8) u72 72),Z88,Z88⟩,⟨Z1021,(R Z5774 u36 36),Z1021,Z1021⟩,⟨(R u101 Z1901 101),Z7347,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z6354,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z2296 37),(R (R (R Z7695 u34 34) u98 98) u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u10 Z684 10),Z5023,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1400 27),Z6727,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u128 Z2477 128),Z3591⟩,⟨⟨Z809,Z5394,Z809,Z809⟩,⟨(R u27 Z1565 27),(R (R Z6949 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u8 8) u72 72),Z141,Z141⟩,⟨Z1041,(R Z5819 u56 56),Z1041,Z1041⟩,⟨(R u104 Z2051 104),Z7428,(R u104 Z2051 104),(R u104 Z2051 104)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4886 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6498,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2350 u38 38),(R (R (R Z7766 u34 34) u98 98) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3375⟩,⟨⟨Z713,Z5085,Z713,Z713⟩,⟨Z1470,Z6800,Z1470,Z1470⟩,Z2585,Z3661⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5448,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1620,(R (R Z6996 u34 34) u98 98),Z1620,Z1620⟩,Z2803,(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4592,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z5592,Z926,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7085 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1113,Z6015,Z1113,Z1113⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7512 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z640,Z4921,Z640,Z640⟩,⟨Z1329,(R (R Z6560 u34 34) u98 98),Z1329,Z1329⟩,Z2392,Z3447⟩,⟨⟨Z759,Z5321,Z759,Z759⟩,⟨Z1515,Z6874,Z1515,Z1515⟩,Z2656,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4742 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z5714 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7301,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z326,(R (R (R Z4849 u8 8) u36 36) u72 72),Z326,Z326⟩,⟨Z1135,(R (R Z6129 u34 34) u98 98),Z1135,Z1135⟩,⟨(R u44 Z2229 44),(R (R Z7648 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u10 Z672 10),(R Z4962 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1385 91),(R Z6682 u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2439,Z3545⟩,⟨⟨Z789,Z5370,Z789,Z789⟩,⟨Z1543,Z6926,Z1543,Z1543⟩,Z2691,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4760 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R (R Z5783 u36 36) u56 56),Z1027,Z1027⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z7357 u34 34) u98 98),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z480 10),(R (R Z4870 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1182,(R (R Z6363 u34 34) u98 98),Z1182,Z1182⟩,⟨(R u101 Z2311 101),(R (R Z7737 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3326⟩,⟨⟨(R u10 Z688 10),Z5030,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1421 91),Z6743,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2519 121),Z3603⟩,⟨⟨Z816,(R Z5404 u56 56),Z816,Z816⟩,⟨(R u27 Z1572 27),Z6956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2777 u38 38) u56 56),Z3880⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4788 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1077 85),(R Z5857 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u103 103) 104),(R Z7442 u119 119),(R u104 (R (R Z2060 u72 72) u103 103) 104),(R u104 (R (R Z2060 u72 72) u103 103) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨Z565,(R (R Z4891 u8 8) u72 72),Z565,Z565⟩,⟨Z1232,(R Z6526 u119 119),Z1232,Z1232⟩,(R Z2355 u38 38),Z3382⟩,⟨⟨(R Z720 u74 74),Z5132,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1487 85),Z6823,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2591 u98 98),Z3668⟩,⟨⟨Z898,(R Z5467 u36 36),Z898,Z898⟩,⟨Z1635,Z7004,Z1635,Z1635⟩,(R Z2829 u56 56),(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4633 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R Z5604 u56 56),Z931,Z931⟩,⟨(R Z1788 u36 36),Z7122,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4817 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z6030,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2170,(R (R Z7525 u34 34) u98 98),Z2170,Z2170⟩,Z3201⟩,⟨⟨Z645,Z4937,Z645,Z645⟩,⟨Z1355,Z6580,Z1355,Z1355⟩,Z2404,Z3471⟩,⟨⟨Z765,Z5346,Z765,Z765⟩,⟨Z1524,Z6885,Z1524,Z1524⟩,Z2677,Z3810⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4746 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1001,(R Z5754 u36 36),Z1001,Z1001⟩,⟨(R u37 Z1883 37),Z7314,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4853 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1139,(R (R Z6256 u34 34) u98 98),Z1139,Z1139⟩,⟨(R u44 Z2236 44),Z7674,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u10 Z676 10),Z4988,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1390 91),(R Z6704 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u104 Z2463 104),Z3551⟩,⟨⟨(R Z798 u8 8),(R (R Z5378 u36 36) u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,Z6934,Z1548,Z1548⟩,Z2698,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z5796,Z1032,Z1032⟩,⟨(R u37 Z1969 37),Z7367,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u10 Z484 10),(R (R Z4874 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1201,Z6390,Z1201,Z1201⟩,⟨(R u101 Z2320 101),(R (R Z7755 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3351⟩,⟨⟨Z699,(R Z5043 u56 56),Z699,Z699⟩,⟨(R u91 Z1425 91),Z6779,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3616⟩,⟨⟨(R Z825 u72 72),Z5410,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),Z6977,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2781,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4792 u8 8) u72 72),Z177,Z177⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5974,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1250 u72 72),(R (R Z6536 u34 34) u98 98),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2371,Z3388⟩,⟨⟨Z724,(R Z5179 u56 56),Z724,Z724⟩,⟨Z1502,Z6833,Z1502,Z1502⟩,Z2600,Z3743⟩,⟨⟨Z906,Z5482,Z906,Z906⟩,⟨Z1646,Z7027,Z1646,Z1646⟩,Z2898,(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4664,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5661,Z935,Z935⟩,⟨(R Z1813 u103 103),(R (R Z7133 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4827 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),(R (R Z6062 u34 34) u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2214,(R (R (R Z7529 u34 34) u98 98) u119 119),Z2214,Z2214⟩,Z3209⟩,⟨⟨Z656,Z4944,Z656,Z656⟩,⟨(R u27 Z1377 27),Z6654,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3488⟩,⟨⟨Z772,Z5352,Z772,Z772⟩,⟨Z1532,Z6892,Z1532,Z1532⟩,Z2681,Z3817⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4752 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1011,(R Z5761 u36 36),Z1011,Z1011⟩,⟨(R u101 Z1891 101),Z7334,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,(R (R Z6309 u34 34) u98 98),Z1148,Z1148⟩,⟨Z2276,(R (R Z7691 u34 34) u98 98),Z2276,Z2276⟩,(R u128 Z3308 128)⟩,⟨⟨Z680,(R Z5014 u36 36),Z680,Z680⟩,⟨(R u27 Z1395 27),Z6719,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u104 Z2470 104),Z3572⟩,⟨⟨(R Z803 u8 8),Z5384,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z6942,Z1552,Z1552⟩,(R u101 Z2732 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4776 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R Z5803 u56 56),Z1036,Z1036⟩,⟨(R u37 Z1973 37),Z7392,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z544 91),(R (R Z4882 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),(R (R Z6455 u34 34) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2332,(R (R Z7760 u34 34) u98 98),Z2332,Z2332⟩,Z3357⟩,⟨⟨Z706,Z5076,Z706,Z706⟩,⟨(R u91 Z1430 91),Z6789,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2568,Z3645⟩,⟨⟨Z830,Z5431,Z830,Z830⟩,⟨(R u91 Z1597 91),Z6986,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2796,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4800 u8 8) u72 72),Z187,Z187⟩,⟨Z1095,(R (R Z5990 u34 34) u98 98),Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z7475,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3178⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4907,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6548 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2378,Z3415⟩,⟨⟨Z733,Z5199,Z733,Z733⟩,⟨Z1506,(R (R Z6842 u34 34) u98 98),Z1506,Z1506⟩,(R Z2641 u119 119),Z3749⟩,⟨⟨Z913,Z5494,Z913,Z913⟩,⟨(R u128 Z1650 128),(R (R Z7058 u34 34) u98 98),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u128 (R u104 Z2902 104) 128),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4528,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R Z5568 u56 56),Z922,Z922⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7076,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z4806 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1110,Z6011,Z1110,Z1110⟩,⟨(R u44 Z2129 44),Z7506,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3193⟩,⟨⟨Z618,Z4913,Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6555 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2385,Z3443⟩,⟨⟨Z755,Z5314,Z755,Z755⟩,⟨Z1512,Z6852,Z1512,Z1512⟩,Z2647,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4738 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z5703 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1851 104),Z7160,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2946⟩,⟨⟨(R Z322 u8 8),(R (R Z4842 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1132,Z6086,Z1132,Z1132⟩,⟨(R u44 Z2224 44),(R (R Z7643 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z669 u69 69),Z4955,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z6664,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2434 u103 103),Z3496⟩,⟨⟨Z777,Z5364,Z777,Z777⟩,⟨Z1538,Z6920,Z1538,Z1538⟩,Z2687,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4757 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,(R (R Z5775 u36 36) u56 56),Z1022,Z1022⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z7351 u119 119),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1176 85),Z6358,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2304 101),(R Z7721 u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z3315 128)⟩,⟨⟨Z685,(R Z5025 u56 56),Z685,Z685⟩,⟨(R u27 Z1401 27),Z6728,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 (R u104 Z2481 104) 128),Z3593⟩,⟨⟨Z810,Z5397,Z810,Z810⟩,⟨(R u27 Z1566 27),Z6950,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2753,Z3875⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4784 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1069 85),Z5820,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 Z2054 104),Z7430,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4887 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6510,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2351 u38 38),(R Z7835 u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3376⟩,⟨⟨Z717,Z5086,Z717,Z717⟩,⟨(R u85 Z1475 85),Z6801,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2588 u98 98),Z3663⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5452,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1623,(R (R Z6997 u34 34) u98 98),Z1623,Z1623⟩,Z2804,(R (R Z4023 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,(R Z5594 u56 56),Z928,Z928⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7089,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z247,(R (R Z4810 u8 8) u72 72),Z247,Z247⟩,⟨Z1114,Z6016,Z1114,Z1114⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7516,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u128 Z3198 128)⟩,⟨⟨Z642,Z4922,Z642,Z642⟩,⟨Z1344,(R (R (R Z6562 u34 34) u98 98) u119 119),Z1344,Z1344⟩,Z2398,Z3449⟩,⟨⟨Z760,Z5334,Z760,Z760⟩,⟨Z1516,(R Z6876 u119 119),Z1516,Z1516⟩,Z2662,Z3794⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4743 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,(R Z5734 u56 56),Z985,Z985⟩,⟨(R u37 Z1879 37),Z7308,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z343,(R (R Z4850 u8 8) u72 72),Z343,Z343⟩,⟨Z1136,(R (R Z6130 u34 34) u98 98),Z1136,Z1136⟩,⟨(R u44 Z2230 44),(R (R Z7649 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u128 Z3301 128)⟩,⟨⟨Z673,Z4963,Z673,Z673⟩,⟨(R u91 Z1387 91),Z6690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2442 44),Z3546⟩,⟨⟨Z790,Z5371,Z790,Z790⟩,⟨Z1544,Z6929,Z1544,Z1544⟩,Z2692,Z3835⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4761 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1028,Z5789,Z1028,Z1028⟩,⟨(R u101 Z1939 101),(R (R Z7358 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z481 10),(R (R Z4871 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1186 85),(R (R Z6364 u34 34) u98 98),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2313 101),(R (R Z7738 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3331⟩,⟨⟨(R u10 Z689 10),Z5033,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1422 91),Z6765,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2525 121),Z3613⟩,⟨⟨Z819,Z5405,Z819,Z819⟩,⟨(R u91 Z1580 91),Z6971,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2778 u38 38),Z3881⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1081 85),(R Z5863 u56 56),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),(R (R Z7444 u34 34) u98 98),(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1234,(R (R Z6533 u34 34) u98 98),Z1234,Z1234⟩,Z2356,Z3384⟩,⟨⟨Z721,Z5158,Z721,Z721⟩,⟨Z1496,Z6825,Z1496,Z1496⟩,(R Z2592 u98 98),Z3670⟩,⟨⟨Z901,Z5474,Z901,Z901⟩,⟨(R u128 Z1641 128),Z7023,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R Z2830 u56 56),(R (R (R Z4035 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4640,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,Z5606,Z932,Z932⟩,⟨Z1799,(R (R Z7128 u34 34) u98 98),Z1799,Z1799⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z4819 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1124 85),Z6038,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2175 44),(R (R Z7526 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3202⟩,⟨⟨Z647,Z4939,Z647,Z647⟩,⟨(R Z1356 u74 74),Z6586,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2412,Z3472⟩,⟨⟨Z768,(R Z5348 u56 56),Z768,Z768⟩,⟨Z1526,Z6887,Z1526,Z1526⟩,Z2678,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,(R Z5755 u36 36),Z1002,Z1002⟩,⟨(R u37 Z1885 37),Z7315,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1140,Z6272,Z1140,Z1140⟩,⟨(R u44 Z2239 44),Z7678,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u10 Z677 10),Z4993,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1391 91),Z6713,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u128 Z2464 128),Z3564⟩,⟨⟨(R Z799 u8 8),(R Z5379 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z6935,Z1549,Z1549⟩,Z2699,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4765 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R Z5798 u56 56),Z1033,Z1033⟩,⟨(R u37 Z1970 37),(R Z7386 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u10 Z485 10),(R (R Z4876 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1203,(R Z6394 u119 119),Z1203,Z1203⟩,⟨(R u101 Z2322 101),(R (R Z7756 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3352⟩,⟨⟨Z700,Z5056,Z700,Z700⟩,⟨(R u91 Z1426 91),Z6781,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2542,Z3620⟩,⟨⟨(R Z827 u72 72),(R Z5412 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),Z6978,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2784,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4793 u8 8) u72 72),Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5975,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3158⟩,⟨⟨Z596,(R (R Z4901 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1251 u72 72),(R (R Z6545 u34 34) u98 98),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2374,Z3390⟩,⟨⟨Z726,Z5180,Z726,Z726⟩,⟨Z1503,Z6835,Z1503,Z1503⟩,Z2618,Z3745⟩,⟨⟨Z908,Z5488,Z908,Z908⟩,⟨(R u128 Z1647 128),(R Z7029 u119 119),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u128 (R u104 Z2899 104) 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R Z5669 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1814 u103 103),(R (R Z7134 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4829 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),(R (R Z6063 u34 34) u98 98),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2217 u108 108),Z7552,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3211⟩,⟨⟨Z657,Z4945,Z657,Z657⟩,⟨(R u91 Z1378 91),Z6658,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2429 u103 103),Z3489⟩,⟨⟨Z773,Z5354,Z773,Z773⟩,⟨Z1533,Z6895,Z1533,Z1533⟩,Z2682,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1013,(R Z5762 u36 36),Z1013,Z1013⟩,⟨(R u101 Z1892 101),Z7338,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,(R (R Z6310 u34 34) u98 98),Z1158,Z1158⟩,⟨(R u37 Z2278 37),(R (R Z7692 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3310 128)⟩,⟨⟨Z681,(R Z5018 u36 36),Z681,Z681⟩,⟨(R u27 Z1396 27),(R (R Z6721 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u128 Z2471 128),Z3574⟩,⟨⟨Z804,Z5387,Z804,Z804⟩,⟨Z1553,Z6943,Z1553,Z1553⟩,(R u101 Z2734 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4777 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z5805,Z1037,Z1037⟩,⟨(R u37 Z1974 37),(R Z7395 u119 119),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4883 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1223 u56 56),(R (R Z6456 u34 34) u98 98),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2341,(R (R (R Z7761 u34 34) u98 98) u119 119),Z2341,Z2341⟩,Z3359⟩,⟨⟨Z707,Z5077,Z707,Z707⟩,⟨Z1447,Z6794,Z1447,Z1447⟩,Z2574,Z3647⟩,⟨⟨(R u65 Z859 65),Z5432,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),(R Z6990 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2800,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4802 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1106,(R (R Z5991 u34 34) u98 98),Z1106,Z1106⟩,⟨(R u121 Z2109 121),(R Z7477 u119 119),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4908,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6550 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2379,Z3417⟩,⟨⟨Z739,Z5201,Z739,Z739⟩,⟨Z1507,(R (R Z6843 u34 34) u98 98),Z1507,Z1507⟩,(R Z2642 u119 119),Z3750⟩,⟨⟨Z914,Z5496,Z914,Z914⟩,⟨(R u128 Z1651 128),Z7062,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u128 Z2903 128),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4556 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z5587,Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7078,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4807 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,Z6013,Z1111,Z1111⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7507,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3194⟩,⟨⟨Z621,Z4914,Z621,Z621⟩,⟨Z1307,(R (R Z6556 u34 34) u98 98),Z1307,Z1307⟩,Z2388,Z3445⟩,⟨⟨Z757,Z5318,Z757,Z757⟩,⟨Z1513,Z6870,Z1513,Z1513⟩,Z2649,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4740 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z5708 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1854,(R Z7161 u119 119),Z1854,Z1854⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z323 u8 8),(R (R Z4846 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1133,Z6090,Z1133,Z1133⟩,⟨(R u44 Z2226 44),(R (R Z7646 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z670 u69 69),Z4957,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),(R Z6666 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2435,Z3508⟩,⟨⟨Z780,Z5366,Z780,Z780⟩,⟨Z1539,Z6921,Z1539,Z1539⟩,Z2688,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R Z5776 u36 36),Z1025,Z1025⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z7353 u34 34) u98 98),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z471 10),(R (R Z4868 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1177 85),(R (R Z6361 u34 34) u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2307 101),(R (R Z7735 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3316 128)⟩,⟨⟨Z686,Z5026,Z686,Z686⟩,⟨(R u27 Z1402 27),(R Z6729 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2490 57),Z3596⟩,⟨⟨Z813,Z5400,Z813,Z813⟩,⟨(R u27 Z1570 27),Z6953,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2771,Z3876⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4786 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),(R Z5843 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R Z2058 u103 103) 104),(R (R Z7434 u34 34) u98 98),(R u104 (R Z2058 u103 103) 104),(R u104 (R Z2058 u103 103) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4888 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z6512,Z1228,Z1228⟩,⟨(R Z2353 u38 38),(R Z7840 u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3378⟩,⟨⟨(R Z718 u74 74),Z5119,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1481 85),Z6803,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2589,Z3665⟩,⟨⟨Z883,Z5462,Z883,Z883⟩,⟨(R Z1628 u64 64),(R (R Z6998 u34 34) u98 98),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2805,(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4621,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z929,Z5596,Z929,Z929⟩,⟨(R Z1786 u36 36),(R (R Z7108 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4812 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1115,Z6018,Z1115,Z1115⟩,⟨(R (R Z2168 u74 74) u98 98),Z7519,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u128 Z3199 128)⟩,⟨⟨Z643,Z4930,Z643,Z643⟩,⟨Z1351,(R (R (R Z6564 u34 34) u98 98) u119 119),Z1351,Z1351⟩,Z2401,Z3469⟩,⟨⟨Z761,Z5340,Z761,Z761⟩,⟨Z1518,Z6878,Z1518,Z1518⟩,(R (R Z2670 u36 36) u56 56),Z3799⟩⟩,⟨⟨⟨Z35,(R (R Z4744 u8 8) u72 72),Z35,Z35⟩,⟨Z989,(R Z5748 u56 56),Z989,Z989⟩,⟨(R u37 Z1880 37),Z7309,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4851 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1137,(R (R Z6131 u34 34) u98 98),Z1137,Z1137⟩,⟨(R u44 Z2233 44),(R (R (R Z7650 u34 34) u98 98) u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u128 Z3302 128)⟩,⟨⟨Z674,Z4982,Z674,Z674⟩,⟨(R u91 Z1388 91),(R Z6694 u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2448 44),Z3547⟩,⟨⟨Z793,(R Z5376 u36 36),Z793,Z793⟩,⟨Z1546,(R Z6930 u119 119),Z1546,Z1546⟩,Z2693,Z3837⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4762 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5790,Z1029,Z1029⟩,⟨(R u101 Z1940 101),(R (R Z7359 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z482 10),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1188 85),Z6366,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2316 101),(R (R (R Z7739 u34 34) u98 98) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3339⟩,⟨⟨(R u10 Z690 10),Z5036,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1423 91),(R (R Z6769 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨Z822,Z5406,Z822,Z822⟩,⟨(R u91 Z1584 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2779 u38 38) u56 56),Z3883⟩⟩,⟨⟨⟨Z175,(R (R Z4790 u8 8) u72 72),Z175,Z175⟩,⟨(R u85 Z1083 85),Z5872,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R (R Z7447 u34 34) u98 98),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4895 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1240,(R (R Z6534 u34 34) u98 98),Z1240,Z1240⟩,Z2362,Z3385⟩,⟨⟨(R Z722 u74 74),Z5159,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1500,Z6826,Z1500,Z1500⟩,(R Z2593 u98 98),Z3729⟩,⟨⟨Z904,Z5475,Z904,Z904⟩,⟨(R u128 Z1642 128),Z7024,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2831 u56 56),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,(R Z5648 u56 56),Z933,Z933⟩,⟨Z1811,(R (R Z7131 u34 34) u98 98),Z1811,Z1811⟩,(R u121 Z2939 121)⟩,⟨⟨Z290,(R (R Z4821 u8 8) u72 72),Z290,Z290⟩,⟨(R u85 Z1125 85),Z6046,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2207,(R (R Z7527 u34 34) u98 98),Z2207,Z2207⟩,Z3203⟩,⟨⟨Z648,Z4940,Z648,Z648⟩,⟨(R Z1357 u74 74),Z6590,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2415,Z3473⟩,⟨⟨Z770,Z5349,Z770,Z770⟩,⟨Z1527,Z6889,Z1527,Z1527⟩,Z2679,Z3814⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4748 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1005,(R (R Z5757 u36 36) u56 56),Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),Z7332,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨Z406,(R (R Z4856 u8 8) u72 72),Z406,Z406⟩,⟨Z1141,Z6278,Z1141,Z1141⟩,⟨(R u44 Z2242 44),Z7682,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u10 Z678 10),(R Z5002 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1392 91),Z6716,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2465,Z3568⟩,⟨⟨Z800,Z5382,Z800,Z800⟩,⟨Z1550,(R (R Z6936 u34 34) u98 98),Z1550,Z1550⟩,Z2700,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4766 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,Z5799,Z1034,Z1034⟩,⟨(R u37 Z1971 37),Z7389,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u27 Z518 27),(R (R Z4878 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,(R (R Z6453 u34 34) u98 98),Z1206,Z1206⟩,⟨Z2325,(R (R (R Z7757 u34 34) u98 98) u119 119),Z2325,Z2325⟩,Z3353⟩,⟨⟨Z701,Z5073,Z701,Z701⟩,⟨(R u91 Z1428 91),(R (R Z6783 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2552,Z3642⟩,⟨⟨(R Z828 u72 72),Z5415,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),Z6979,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2790,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4795 u8 8) u56 56) u72 72),Z182,Z182⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5986,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2100 121),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3166⟩,⟨⟨Z608,Z4904,Z608,Z608⟩,⟨(R Z1252 u72 72),(R (R Z6546 u34 34) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2376,Z3412⟩,⟨⟨Z728,Z5181,Z728,Z728⟩,⟨Z1504,(R Z6837 u119 119),Z1504,Z1504⟩,Z2623,Z3746⟩,⟨⟨Z909,Z5489,Z909,Z909⟩,⟨(R u128 Z1648 128),(R Z7032 u119 119),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u128 Z2900 128),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4734 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R Z5671 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,(R (R (R Z7135 u34 34) u98 98) u119 119),Z1815,Z1815⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4836 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1129 85),(R (R Z6064 u34 34) u98 98),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2219 u108 108),Z7554,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z660,Z4946,Z660,Z660⟩,⟨(R u91 Z1379 91),Z6660,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2430 u103 103),Z3491⟩,⟨⟨Z774,Z5360,Z774,Z774⟩,⟨Z1534,Z6896,Z1534,Z1534⟩,Z2683,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4754 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R Z5765 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1898 101),Z7339,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1167,(R (R Z6311 u34 34) u98 98),Z1167,Z1167⟩,⟨(R u37 Z2285 37),(R (R Z7693 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3312 128)⟩,⟨⟨(R u10 Z682 10),Z5021,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1398 27),Z6722,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u128 (R u104 Z2475 104) 128),Z3577⟩,⟨⟨Z806,Z5390,Z806,Z806⟩,⟨(R u27 Z1554 27),Z6947,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5816,Z1038,Z1038⟩,⟨(R u104 Z2048 104),(R (R Z7401 u34 34) u98 98),(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4884 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6482,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2345,(R (R Z7763 u34 34) u98 98),Z2345,Z2345⟩,Z3372⟩,⟨⟨Z711,Z5082,Z711,Z711⟩,⟨(R Z1468 u21 21),Z6795,(R Z1468 u21 21),(R Z1468 u21 21)⟩,Z2578,Z3649⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5441,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1606,(R (R Z6992 u34 34) u98 98),Z1606,Z1606⟩,Z2801,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1107,(R (R Z5992 u34 34) u98 98),Z1107,Z1107⟩,⟨Z2112,Z7483,Z2112,Z2112⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4910,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6552 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2380,Z3418⟩,⟨⟨Z751,Z5206,Z751,Z751⟩,⟨Z1509,(R (R Z6844 u34 34) u98 98),Z1509,Z1509⟩,Z2644,Z3752⟩,⟨⟨Z918,Z5498,Z918,Z918⟩,⟨(R u128 Z1652 128),Z7064,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u104 Z2904 104),Z4255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26479 ok26479)
