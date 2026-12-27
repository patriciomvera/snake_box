import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 1306097770557636643) (lf 136354877866086) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 128107132035271) (lf 8117414146134136815628) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 130855843250256) (lf 15638012073) (lf 15638012073))) (node (node (lf 1188972293469052934) (lf 17046790270) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7305793436785970806798) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 120960238452816) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 117661167542358) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 9371981922920320254016) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 8117450182627737239578) (lf 139103322218653) (lf 139103322218653)) (lf 140203773386943)) (node (node (lf 990895282853224602) (lf 136350717116456) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808193998979228) (lf 8707709954294892953608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520133) (lf 8560280130087163756576) (lf 59930162520133) (lf 59930162520133)) (lf 3211569))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 8264852999531353325596) (lf 125905424130211) (lf 125905424130211)) (node (lf 647179) (lf 127552744914956) (lf 647179) (lf 647179)) (node (lf 1941613) (lf 107764756545596) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 878307490923020316) (lf 1269899) (lf 1269899)) (node (lf 129753983254668) (lf 1135017068535447592) (lf 129753983254668) (lf 129753983254668)) (node (lf 134154714497220) (lf 122055320911886) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443547861) (lf 130857722298476) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1144052856904466556) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528627387) (lf 8559919828922833928200) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025195735) (lf 8781641055673546145818) (lf 123710025195735) (lf 123710025195735)) (lf 1729450434685042752)) (node (node (lf 88521357615247) (lf 105564793733166) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 8560226073697495678984) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 103365099356196) (lf 134705812644037) (lf 134705812644037)) (lf 3506491))) (node (node (node (lf 303109) (lf 13087473688) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 9297996768450533867548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 6936696425724523053070) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 8781650081564498575420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 878300894926897196) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 9297969755648862617644) (lf 4362444841) (lf 4362444841)) (node (lf 6241869851) (lf 7674566195271317061658) (lf 6241869851) (lf 6241869851)) (lf 16980599019)) (node (node (lf 2214830107) (lf 92369446043676) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860061) (lf 7305604282303086018568) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 1310752) (lf 53332690051153) (lf 53332690051153)) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 138550948364346) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 7674485122781442850828) (lf 1630403) (lf 1630403)) (node (lf 13208364209916567371814) (lf 129753378816036) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 12886040640) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 9150611967044938924060) (lf 2751782921) (lf 2751782921)) (node (lf 14966972559) (lf 8707601871202370748430) (lf 14966972559) (lf 14966972559)) (node (lf 16040960233) (lf 8781641078763290329156) (lf 16040960233) (lf 16040960233))) (node (node (lf 5704491033) (lf 1144021519816441908) (lf 5704491033) (lf 5704491033)) (node (lf 134152768102564) (lf 8264979113515059462196) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725987057749) (lf 114359544709146) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 4093878285) (lf 105563719991326) (lf 4093878285) (lf 4093878285)) (node (lf 103916399599773) (lf 8117306057544056471560) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709958095008) (lf 8117450185926272122912) (lf 123709958095008) (lf 123709958095008)) (lf 3293467)) (node (node (lf 106113677910173) (lf 16913072252) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 8781370831999322030092) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1605700) (lf 66527500754985) (lf 66527500754985)) (lf 3178845)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 7305793435686459179020) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1933420) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009357) (lf 900822191330246696) (lf 4094009357) (lf 4094009357)) (node (lf 51132995625029) (lf 8560172033800502018062) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 8560280156475442823248) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 138551888470140) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1135043458961997944) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520860) (lf 8781532969282489057306) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 140203706269886)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 107761266884616) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 103365099356196) (lf 57731139018789) (lf 57731139018789)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 900812294920142876) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794255) (lf 8707854071681992327180) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 108864268189756) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206988891270258698) (lf 1134992877333479452) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4228243471) (lf 8412724196293774934056) (lf 4228243471) (lf 4228243471)) (node (lf 1540282755446358038) (lf 8191345238716696985614) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1693419988130267192)) (node (node (lf 87421711769747) (lf 94568200896536) (lf 87421711769747) (lf 87421711769747)) (node (lf 137451571470490) (lf 78074452492296) (lf 137451571470490) (lf 137451571470490)) (node (lf 140202833862815) (lf 6936714450018637217824) (lf 140202833862815) (lf 140202833862815)) (lf 3318163)) (node (node (lf 122606352326807) (lf 126455514972206) (lf 122606352326807) (lf 122606352326807)) (node (lf 532541) (lf 129751499767816) (lf 532541) (lf 532541)) (node (lf 134706081079461) (lf 8117450188125295378468) (lf 134706081079461) (lf 134706081079461)) (lf 3309885))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 6912532515) (lf 8486367050803601473564) (lf 6912532515) (lf 6912532515)) (node (lf 5302181903) (lf 8117288046444081840142) (lf 5302181903) (lf 5302181903)) (node (lf 13503516619794991923246) (lf 8191246189211708604484) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837191354310794) (lf 954870334929666092) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 167130062766124) (lf 9150449846254446313516) (lf 167130062766124) (lf 167130062766124)) (node (lf 14832853203) (lf 8781370839695903424538) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 1946378253) (lf 102265050841116) (lf 1946378253) (lf 1946378253)) (node (lf 35738221912093) (lf 8559982879317617229832) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332689952801) (lf 129753110380576) (lf 53332689952801) (lf 53332689952801)) (lf 3244303)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (node (lf 1459221260487139394) (lf 5903651734897633214476) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777095) (lf 8781641061171104284708) (lf 131407277777095) (lf 131407277777095)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 14228217940) (lf 11208302727) (lf 11208302727)) (node (lf 3825541129) (lf 9372062967922403770396) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 108861181181966) (lf 184724396580942) (lf 184724396580942)) (node (lf 15973843176) (lf 8781695121958818873412) (lf 15973843176) (lf 15973843176))) (node (node (lf 10182836931263069306884) (lf 1144021520219095098) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515687) (lf 9298023803242437673012) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 127553684439066) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664395965)) (node (node (lf 88521223397517) (lf 136350046027806) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557073053) (lf 108860778528776) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 108862389141536) (lf 6913040483) (lf 6913040483)) (lf 3178785)) (node (node (lf 123708011454623) (lf 139652204838996) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023060679) (lf 8781388846397831544844) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 129755526299716) (lf 15638257893) (lf 15638257893)) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 7084306412609045069848) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 108861046964236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8255299691) (lf 129757136912476) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 8412580081105698816040) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820741) (lf 8117459183229922230286) (lf 6241820741) (lf 6241820741)) (node (lf 7852433461) (lf 127558113624156) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715631349897) (lf 1117015862219309152) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 9372081019704308629600) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 8117504225823265783834) (lf 69825498701911) (lf 69825498701911)) (lf 8523849793)) (node (node (lf 52229017165851) (lf 116559775957036) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 8707745983091911983112) (lf 12953575611) (lf 12953575611)) (node (lf 107598678058756990325784612) (lf 1343524) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8486258964412544385052) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925315) (lf 6051225688587089690638) (lf 1925315) (lf 1925315)) (node (lf 1639378441399468076) (lf 120958896275516) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 85771370446980) (lf 954870333990141982) (lf 85771370446980) (lf 85771370446980)) (node (lf 131404458745999) (lf 9371972902526925963304) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060220809414) (lf 8560289127390813863950) (lf 122060220809414) (lf 122060220809414)) (lf 136905574121656)) (node (node (lf 120407194820755) (lf 13423018008) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026797) (lf 8117206978352254140424) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 8117306070738196004896) (lf 140202699579551) (lf 140202699579551)) (lf 3211529)) (node (node (lf 105014032031887) (lf 102266661453876) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118368) (lf 8781641045777941495816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003074085041039229092) (lf 108862657576996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 11342766215) (lf 1026930676673052700) (lf 11342766215) (lf 11342766215)) (node (lf 14027448519) (lf 90169483231246) (lf 14027448519) (lf 14027448519)) (node (lf 17114718443) (lf 120959433146436) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403111059) (lf 1144008872681259052) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 8412724198492798189612) (lf 4094074917) (lf 4094074917)) (node (lf 16846151899) (lf 7305649328194964455450) (lf 16846151899) (lf 16846151899)) (lf 9372081034554964132026)) (node (node (lf 51129237069837) (lf 123155772080156) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 87970057289736) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 8117414157129253093408) (lf 6510321697) (lf 6510321697)) (lf 3178773)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 84671790792716) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999238) (lf 108864268189756) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 8265006123018195828766) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101206729) (lf 122055320911886) (lf 15101206729) (lf 15101206729)) (node (lf 15839592656) (lf 122059079008326) (lf 15839592656) (lf 15839592656))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 9298167921729048674362) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 103364428267546) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1139548161054572732)) (node (node (lf 121506572230797) (lf 98967321215016) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 122054918258696) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 8707800039481580060704) (lf 15772459235) (lf 15772459235)) (lf 3326241)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489772093634) (lf 1146892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257833) (lf 120959567364166) (lf 15638257833) (lf 15638257833)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 7822203197156533583896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249731208) (lf 8560226075896518934540) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846266603) (lf 130856782774366) (lf 16846266603) (lf 16846266603))) (node (node (lf 122891) (lf 783712106397941788) (lf 122891) (lf 122891)) (node (lf 130303739076749) (lf 1008916278968844328) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206597) (lf 8191291195521168441358) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 129757271130206) (lf 16712114357) (lf 16712114357))) (node (node (lf 101165338640520) (lf 1144037463741677664) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 6936606350433440595976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 122056126218266) (lf 69825364418591) (lf 69825364418591)) (lf 8389599329)) (node (node (lf 52228882882575) (lf 136350985551916) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 8560181037701221892104) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 129753378816036) (lf 130307497681061) (lf 130307497681061)) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173398139018) (lf 8117261024846317568014) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 139104127639781) (lf 130854501072956) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593097067773902854) (lf 878297596123529256) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130854635823246) (lf 9372080988917983051816) (lf 130854635823246) (lf 130854635823246)) (node (lf 999917328870719638) (lf 8781713106670514438158) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389615675)) (node (node (lf 8043618172539944263818) (lf 126454038577176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 6051225685288554807304) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 103364830920736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178765)) (node (node (lf 7010483411371519295630) (lf 138550545711156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115490054304) (lf 8781713103371979554824) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892455) (lf 8117504231320823922724) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 12080734260) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 9150593952646429409308) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 90169483231246) (lf 14966972615) (lf 14966972615)) (node (lf 17114718415) (lf 130855037943876) (lf 17114718415) (lf 17114718415))) (node (node (lf 1946361875) (lf 1035935128356700206) (lf 1946361875) (lf 1946361875)) (node (lf 134702859460773) (lf 9372062976718496792620) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 8781388854094412939290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389500989)) (node (node (lf 6241394717) (lf 138548935098396) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187765) (lf 90169080578056) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025113761) (lf 8781496943784004911136) (lf 123710025113761) (lf 123710025113761)) (lf 3326229)) (node (node (lf 10625756967207516225564) (lf 15034024032) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 954873085387358340) (lf 7674566187574735667212) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 129754989428796) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 16644137080) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 7822194198753371848744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430150867) (lf 7305757407988951777294) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8191345269503022563398) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 9150593972437638709312) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 8707709964190497603610) (lf 121510733455517) (lf 121510733455517)) (lf 2089087)) (node (node (lf 121508719763613) (lf 116559507521576) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 7231970428395444469768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 127554087092256) (lf 15772442787) (lf 15772442787)) (lf 3227941)) (node (node (lf 1008911880453079196) (lf 139653010145376) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489704943750) (lf 129751768203276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 120960238452816) (lf 136904835899593) (lf 136904835899593)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 8191201122429109239820) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 1802332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1188972293469052932) (lf 17047249022) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4094009381) (lf 8264952085320225423400) (lf 4094009381) (lf 4094009381)) (node (lf 14698569875) (lf 107761669537806) (lf 14698569875) (lf 14698569875)) (node (lf 137455329886418) (lf 122059750096976) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14429708439) (lf 123158725681248) (lf 14429708439) (lf 14429708439)) (node (lf 94300641436780481642561560) (lf 1035953272043389028) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053717661) (lf 8191237158922709663770) (lf 139103053717661) (lf 139103053717661)) (lf 140204511707358)) (node (node (lf 8117414157133615939724) (lf 138549740404776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 8781496930589865377800) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 8781641058972081029152) (lf 55531981545509) (lf 55531981545509)) (lf 3244337))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 9371657643955939688476) (lf 99517413499043) (lf 99517413499043)) (node (lf 876635) (lf 129751768203276) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 8117450201319434911804) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155085) (lf 109961632899100) (lf 1155085) (lf 1155085)) (node (lf 129754989961356) (lf 8265096200508301541416) (lf 129754989961356) (lf 129754989961356)) (node (lf 1098999269653364932) (lf 127552879132686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 8560289170271767347292) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 85772107743256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222637210) (lf 8781280757807751200776) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202833862875) (lf 8560289133987883630618) (lf 140202833862875) (lf 140202833862875)) (lf 3162371)) (node (node (lf 105014166282395) (lf 13423198254) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 120955406614536) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 7305793448880598712356) (lf 134705812644005) (lf 134705812644005)) (lf 3522875))) (node (node (node (lf 565253) (lf 10470121500) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 7822284264148849655836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 7231844330904412749838) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598572) (lf 8781695117560772362300) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 837764098019508268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369129474180087848) (lf 7084387488397454164012) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376087579) (lf 87971265249306) (lf 6376087579) (lf 6376087579)) (lf 16980599003)) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977645) (lf 7674539163777948139528) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338141) (lf 120957017227296) (lf 6510338141) (lf 6510338141)) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 13423345728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (node (lf 13208337187768711561254) (lf 130852890460196) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3293511))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 2751766537) (lf 9150620974244193681436) (lf 2751766537) (lf 2751766537)) (node (lf 16040714383) (lf 8781388847497343172622) (lf 16040714383) (lf 16040714383)) (node (lf 16040960209) (lf 8560289157077627813956) (lf 16040960209) (lf 16040960209))) (node (node (lf 5704687641) (lf 109964250529850) (lf 5704687641) (lf 5704687641)) (node (lf 134153036538020) (lf 9297996781644673400884) (lf 134153036538020) (lf 134153036538020)) (node (lf 53332555767837) (lf 1261594) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149)) (node (node (lf 6241361933) (lf 13423067166) (lf 6241361933) (lf 6241361933)) (node (lf 106115557138605) (lf 8707601867903835865096) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 8191237162221244547104) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326235)) (node (node (lf 123705863954589) (lf 17047289982) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687948871) (lf 7231862344203410636812) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 120959433146436) (lf 66527500738601) (lf 66527500738601)) (lf 3195229)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 139654889193596) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595131529) (lf 107761535320076) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742819) (lf 1949806) (lf 7315742819) (lf 7315742819))) (node (node (lf 756688309476966532) (lf 878300893584719896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315365933) (lf 8264979106917989695528) (lf 7315365933) (lf 7315365933)) (node (lf 6241820755) (lf 8707745986390446866446) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 8560289163674697580624) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 1144031966183538774) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 9371972926716181774420) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 108861986488346) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1148555359906676926)) (node (node (lf 18144022454295) (lf 102266124582956) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341791) (lf 8117450172732132589576) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918533) (lf 107763145932836) (lf 64328745918533) (lf 64328745918533)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 7822176177757792567324) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 8781641047976964751372) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 8117459208518689669180) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9887652997285959254020) (lf 1144000076588236828) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449468943) (lf 9150593959243499175976) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 8560280120191559106574) (lf 122609976631495) (lf 122609976631495)) (lf 16712106216)) (node (node (lf 120407194837147) (lf 95667712540696) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451705688218) (lf 6936615357632695353352) (lf 137451705688218) (lf 137451705688218)) (node (lf 140202699612375) (lf 7231862355198526914592) (lf 140202699612375) (lf 140202699612375)) (lf 3547567)) (node (node (lf 105014166282383) (lf 136351119769646) (lf 105014166282383) (lf 105014166282383)) (node (lf 532513) (lf 130851011411976) (lf 532513) (lf 532513)) (node (lf 130307497435301) (lf 8191237164420267802660) (lf 130307497435301) (lf 130307497435301)) (lf 3326269))) (node (node (node (lf 13221568645) (lf 11275427880) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 9150449837458353291292) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 8191075022739054264334) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 8560181070686570725444) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7600842271574514024582) (lf 1008900883859898412) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 167130062766120) (lf 9298023798844391161900) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846135515) (lf 90170288537626) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 4093878299) (lf 105563585773596) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 8781343808202534502408) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338081) (lf 130852622024736) (lf 6510338081) (lf 6510338081)) (lf 3260687)) (node (node (lf 53328528793625) (lf 125357211287616) (lf 53328528793625) (lf 53328528793625)) (node (lf 1459212463387459588) (lf 6936669403027247153164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608413863) (lf 8781650068370359042084) (lf 128108608413863) (lf 128108608413863)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 9372080982320913285148) (lf 7046766601) (lf 7046766601)) (node (lf 22549241934) (lf 114358739402766) (lf 22549241934) (lf 22549241934)) (node (lf 130857723298000) (lf 8781713136357328388164) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981046451145162756) (lf 109964250579008) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515671) (lf 9298167918430513791028) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 129752707727386) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104127525053)) (node (node (lf 103914654638235) (lf 139648580960286) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472877) (lf 114358336749576) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 114359947362336) (lf 7181492323) (lf 7181492323)) (lf 3211553)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (node (lf 118210990497927) (lf 103363488743436) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659625) (lf 130855037943876) (lf 128108608659625) (lf 128108608659625)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 8264916047727113371672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 114358605185036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355992209000642732130) (lf 130856648556636) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 900812294652502150) (lf 1008889888743620632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 9150449844055423057960) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 8191246159524894654478) (lf 7852499029) (lf 7852499029)) (node (lf 16980582645) (lf 129757136912476) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 1135030260728823904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 5239505895649074839560) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 8560226083593100328986) (lf 53332690001951) (lf 53332690001951)) (lf 8523817057)) (node (node (lf 18144022421519) (lf 117659287601196) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 8781532959386884407304) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 120957285662756) (lf 128108474425541) (lf 128108474425541)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9150341751067296202780) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 84671925010446) (lf 1925339) (lf 1925339)) (node (lf 15906726117) (lf 122058407919676) (lf 15906726117) (lf 15906726117))) (node (node (lf 94567463469188) (lf 1008893187278503966) (lf 94567463469188) (lf 94567463469188)) (node (lf 104465350049934) (lf 9371981909726180720680) (lf 104465350049934) (lf 104465350049934)) (node (lf 122060220809366) (lf 8781650056275731136526) (lf 122060220809366) (lf 122060220809366)) (lf 16712007864)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026781) (lf 8559928836122088685576) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194702) (lf 8191093047033168429088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227913)) (node (node (lf 122606218076303) (lf 105565196386356) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304824) (lf 8560289124092278980616) (lf 106115624304824) (lf 106115624304824)) (node (lf 8707908163813707907236) (lf 8117459195324550135844) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195205))) (node (node (node (lf 882795696314450053) (lf 11678081070) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15503532199) (lf 1117002669220626460) (lf 15503532199) (lf 15503532199)) (node (lf 14966989007) (lf 6936714440123032567822) (lf 14966989007) (lf 14966989007)) (node (lf 16040943791) (lf 122058944790596) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136868) (lf 9298167914032467279916) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070875) (lf 90170288537626) (lf 14967070875) (lf 14967070875)) (lf 2072701)) (node (node (lf 51131384569883) (lf 125354795368476) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 8117288043145546956808) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223393) (lf 8191201133424225517600) (lf 6510223393) (lf 6510223393)) (lf 3195157)) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 8117261023746805940236) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166999206) (lf 1540156) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 15301959780) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 6641602578033813061672) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329751240) (lf 127552879132686) (lf 123159329751240) (lf 123159329751240)) (node (lf 811091) (lf 127556637229126) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 1035935129564659776) (lf 5838725143) (lf 5838725143)) (node (lf 104465954029718) (lf 1117002671636545600) (lf 104465954029718) (lf 104465954029718)) (node (lf 123709890978005) (lf 8117414153830718210074) (lf 123709890978005) (lf 123709890978005)) (lf 1139548160517701820)) (node (node (lf 121508719730843) (lf 102265856147496) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 127552476479496) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8781587015776552484896) (lf 15369789603) (lf 15369789603)) (lf 3457315)) (node (node (lf 864779649745649816) (lf 126458870415456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7896134315035445444742) (lf 120955675049996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016101) (lf 122059079008326) (lf 16712016101) (lf 16712016101)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 7084360455804573614104) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 647235) (lf 8707800028486463782924) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 130857453863016) (lf 16040943843) (lf 16040943843))) (node (node (lf 221195) (lf 878297595318222876) (lf 221195) (lf 221195)) (node (lf 130304812884109) (lf 1026930677478359080) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653364932) (lf 8560226076996030562318) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549861) (lf 130856782774366) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1135043454868357240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414197357364871227) (lf 7231754255613330292744) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 105785658228184424664186958) (lf 127553684439066) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389599297)) (node (node (lf 86441664369572614550798358) (lf 138550008840236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 114358336749576) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 130852890460196) (lf 125909316706469) (lf 125909316706469)) (lf 3309881))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 8412526040113757855906) (lf 9150395794262824747036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 8559982882616152113166) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8191345264005464424508) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105863866925062) (lf 109964250382376) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3154485289) (lf 6862999537914772619308) (lf 3154485289) (lf 3154485289)) (node (lf 1794139) (lf 87971265249306) (lf 1794139) (lf 1794139)) (lf 8523833435)) (node (node (lf 8043618171440365453450) (lf 136349643374616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 84671522357256) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 107762877497376) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 105565599039546) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 5903597691702104670220) (lf 565315) (lf 565315)) (node (lf 57731273482311) (lf 120957285662756) (lf 57731273482311) (lf 57731273482311)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 9298167905236374257692) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 8117306060842591354894) (lf 16040714439) (lf 16040714439)) (node (lf 17114718383) (lf 8191345268403510935620) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704458259) (lf 109964250480692) (lf 5704458259) (lf 5704458259)) (node (lf 103366442524836) (lf 9372080991117006307372) (lf 103366442524836) (lf 103366442524836)) (node (lf 1810525) (lf 103364428267546) (lf 1810525) (lf 1810525)) (lf 8389369917)) (node (node (lf 33537319477261) (lf 139648446742556) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 6936714436824497684488) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890896033) (lf 7305793446681575456800) (lf 123709890896033) (lf 123709890896033)) (lf 3162395)) (node (node (lf 10625756967207516225560) (lf 15302459492) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1026930679425286276) (lf 87970325725196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 130854501072956) (lf 1908841) (lf 1908841)) (lf 3408215))) (node (node (node (lf 1188963496369373188) (lf 16644595832) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044928033423917192) (lf 8264916056523206393896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 103363622961166) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8560280150977884684358) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 1144019867797536832) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 9298167925027583557696) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 8781496940485470027802) (lf 139103053766813) (lf 139103053766813)) (lf 8523735135)) (node (node (lf 121508719730829) (lf 123156577386536) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 103363220307976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 129753110380576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)) (node (node (lf 1008911880453079192) (lf 126459138850916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455614661) (lf 130851279847436) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 122059750096976) (lf 136904835899561) (lf 136904835899561)) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 8560136003903971360780) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 1818718) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110511187370119) (lf 878287699444989976) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020201997) (lf 8412526037910170271784) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 8117450176030667472910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 129756331606096) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 125357748936804) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 1117018065336205412) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520916) (lf 8560172040397571784730) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 140204511707326)) (node (node (lf 990895282651873420) (lf 139649252048936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 7305793433487435923464) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 8707908125872637149216) (lf 59930430971973) (lf 59930430971973)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 6346436651858344083484) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328519692063621130) (lf 130851279847436) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792478765) (lf 8560172059089269456956) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1206980094170578948) (lf 109964250284060) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 8412670153098246389800) (lf 1433647) (lf 1433647)) (node (lf 134155184283844) (lf 129751902421006) (lf 134155184283844) (lf 134155184283844)) (node (lf 16443416757) (lf 8707908158857985982556) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 86871619387416) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705696443) (lf 5682236760618164142088) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025195679) (lf 8781695098869074690074) (lf 123710025195679) (lf 123710025195679)) (lf 3195139)) (node (node (lf 122606352326811) (lf 116559910174766) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 122054918258696) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 7674728330355460833316) (lf 128108474179749) (lf 128108474179749)) (lf 3195197))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 7896071240443822080028) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 7674566188674247294990) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 864785695783780396) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1369129474180087848) (lf 9297996777246626889772) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6107586587) (lf 8117288053041151606810) (lf 6107586587) (lf 6107586587)) (lf 16980598971)) (node (node (lf 33537319477275) (lf 95667980976156) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 84671522357256) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 122056528871456) (lf 53332690051105) (lf 53332690051105)) (lf 3162383)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 8117206980551277395980) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 8191345250811324891172) (lf 131407277777123) (lf 131407277777123)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 1638539) (lf 9597689991) (lf 9597689991)) (node (lf 7046766629) (lf 9371981903129110954012) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 103363622961166) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 8781650085962545086532) (lf 16040927441) (lf 16040927441))) (node (node (lf 5704687645) (lf 1135009370007896122) (lf 5704687645) (lf 5704687645)) (node (lf 1396149973103722518) (lf 7822284277342989189172) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725987057693) (lf 120956614574106) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 6241624093) (lf 117658348077086) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 103363220307976) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709957996704) (lf 8560172043696106668064) (lf 123709957996704) (lf 123709957996704)) (lf 3440927)) (node (node (lf 106113677910169) (lf 123159530176596) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027664488512300269574) (lf 90169349013516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621353597059760168) (lf 122058944790596) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244381)))) (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 7084252369413516525592) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 8117450174931155845132) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255283307) (lf 122060555403356) (lf 8255283307) (lf 8255283307))) (node (node (lf 900803497552822404) (lf 864774700667502616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234829) (lf 900825489865179176) (lf 7315234829) (lf 7315234829)) (node (lf 5704933445) (lf 8781532962685419290638) (lf 5704933445) (lf 5704933445)) (node (lf 7852564565) (lf 8707863116264642429008) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797321) (lf 1026943873429831776) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 9298276029010826690656) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 8191246166121964421146) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523849849)) (node (node (lf 18144022454287) (lf 105564659515436) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 8191237149027105013768) (lf 4228243487) (lf 4228243487)) (node (lf 59930162274341) (lf 108862657576996) (lf 59930162274341) (lf 59930162274341)) (lf 3473717))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 8264898035527627112476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695883) (lf 8781695091172493295628) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517228) (lf 8560181066288524214332) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 95118293049477) (lf 878300893987373086) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 9298167911833444024360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 8707854072781503954958) (lf 118211661586583) (lf 118211661586583)) (lf 136905574121656)) (node (node (lf 120407060603027) (lf 98966247473176) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548349) (lf 7231763262812585050120) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 7674584212968361459744) (lf 122610245099679) (lf 122610245099679)) (lf 3383707)) (node (node (lf 122606352326799) (lf 138550143057966) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691421857) (lf 8191345235418162102280) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705543946405) (lf 8707745998485074772004) (lf 134705543946405) (lf 134705543946405)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 9298023790048298139676) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 8560009904213916385294) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538181550126) (lf 8117504248913009967172) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 221203) (lf 1116987274916986924) (lf 221203) (lf 221203)) (node (lf 167130062749736) (lf 9371810775139363586092) (lf 167130062749736) (lf 167130062749736)) (node (lf 14832853147) (lf 6936714446720102334490) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 6241361947) (lf 13423050780) (lf 6241361947) (lf 6241361947)) (node (lf 33538661785629) (lf 6936696422425988169736) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321745) (lf 7231970441589584003104) (lf 6510321745) (lf 6510321745)) (lf 3293455)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459221259480481796) (lf 7231817308207136849932) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143526599) (lf 8781713118765142343716) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 10134610055) (lf 15033171979) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 9150341752166807830558) (lf 92919941079177) (lf 92919941079177)) (node (lf 184724396580942) (lf 1163278) (lf 184724396580942) (lf 184724396580942)) (node (lf 15973843152) (lf 114362497499206) (lf 15973843152) (lf 15973843152))) (node (node (lf 10182981059645553131524) (lf 963877535526600768) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564839) (lf 8265006138411358617658) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 130852219371546) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139548161054703836)) (node (node (lf 121506840682651) (lf 94569274638376) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472861) (lf 1114120) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913024035) (lf 8117504229121800667168) (lf 6913024035) (lf 6913024035)) (lf 3277089)) (node (node (lf 123705863938201) (lf 136353804124246) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007083520135) (lf 107761535320076) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016103) (lf 114362497499206) (lf 16712016103) (lf 16712016103)) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9297933715856727310360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044945627757707400) (lf 8117504218126684389388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 127558247841886) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502148) (lf 774704907143184412) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915460010125) (lf 9371810772940340330536) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852433477) (lf 8560181040999756775438) (lf 7852433477) (lf 7852433477)) (node (lf 16712114405) (lf 130856648556636) (lf 16712114405) (lf 16712114405))) (node (node (lf 87971199107208) (lf 1135030264486920288) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622825) (lf 5903588682303826657288) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 8707800036183045177370) (lf 69825498701855) (lf 69825498701855)) (lf 8523817025)) (node (node (lf 52229017165839) (lf 123156845821996) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 108860778528776) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 122056797306916) (lf 128108474425509) (lf 128108474425509)) (lf 3473719))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 125905692565637) (lf 9297915703657241051164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794187) (lf 7231817309306648477710) (lf 1794187) (lf 1794187)) (node (lf 16980484331) (lf 127555966140476) (lf 16980484331) (lf 16980484331))) (node (node (lf 94568470126730) (lf 1144001176099864606) (lf 94568470126730) (lf 94568470126730)) (node (lf 130854635823270) (lf 9298275998224501112872) (lf 130854635823270) (lf 130854635823270)) (node (lf 118211594469526) (lf 8707908115977032499214) (lf 118211594469526) (lf 118211594469526)) (lf 8523849851)) (node (node (lf 6862900449933387776138) (lf 123155503644696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 8707502788712033533960) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 8560027928508030550048) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293449)) (node (node (lf 122606218043535) (lf 116560312827956) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304800) (lf 8707908112678497615880) (lf 106115624304800) (lf 106115624304800)) (node (lf 9003056068993060733092) (lf 8191246171619522560036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227973))) (node (node (node (lf 1105927) (lf 11677491246) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 8265105201110486532124) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 7231862345302922264590) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 127556503011396) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 878300895061114926) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 9371972904725949218860) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 8191093043734633545754) (lf 14698569883) (lf 14698569883)) (lf 68727732019261)) (node (node (lf 2214830093) (lf 126454307012636) (lf 2214830093) (lf 2214830093)) (node (lf 95509714830349899919622172) (lf 8191075019440519381000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212113) (lf 8560136014899087638560) (lf 123710025212113) (lf 123710025212113)) (lf 3227925)) (node (node (lf 10625612834976808796184) (lf 14228717652) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125907571875973) (lf 87970325725196) (lf 125907571875973) (lf 125907571875973)) (node (lf 1044962122311188646) (lf 120958896275516) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3260753))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 6862963506918730334248) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 129751902421006) (lf 5839167571) (lf 5839167571)) (node (lf 1666398940121808978) (lf 129755660517446) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10268893331) (lf 1116998270033264704) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 1135017070146060352) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 8191201130125690634266) (lf 123709890977949) (lf 123709890977949)) (lf 9335178535360133824700)) (node (node (lf 103914654638221) (lf 105564391079976) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 129751499767816) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 120957017227296) (lf 15772475619) (lf 15772475619)) (lf 3522851)) (node (node (lf 1008894837821505688) (lf 136354475212896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486430125394151096454) (lf 122055186694156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 127556637229126) (lf 15638241481) (lf 15638241481)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 7822284261949826400280) (lf 95119098552483) (lf 95119098552483)) (node (lf 745551) (lf 120955675049996) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 130857722298476) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155211) (lf 878300893853155356) (lf 1155211) (lf 1155211)) (node (lf 103365704188044) (lf 1035937876733116456) (lf 103365704188044) (lf 103365704188044)) (node (lf 120960574963908) (lf 8707800029585975410702) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980549845) (lf 129757942218856) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808427144) (lf 1144050654123114616) (lf 101165808427144) (lf 101165808427144)) (node (lf 11585104751533025091610) (lf 76974940848136) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 105784551419033653416149022) (lf 129752707727386) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389402689)) (node (node (lf 86441664369572614550765582) (lf 139649520484396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 8117504215927661133832) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 7231970443788607258660) (lf 130307766132933) (lf 130307766132933)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 9297969746852769595420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 6051252710184853962766) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 8560280145480326545468) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105864873598986) (lf 1008898684836642856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362461229) (lf 7084360466799689891884) (lf 4362461229) (lf 4362461229)) (node (lf 6376104027) (lf 6936696432321592819738) (lf 6376104027) (lf 6376104027)) (lf 8523833403)) (node (node (lf 8043618172539877081226) (lf 138548666662936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 6936669400828223897608) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 108862389141536) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 78074720927756) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 122056797306916) (lf 61029942616135) (lf 61029942616135)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 12483387450) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 9371954881531346681884) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 8191093037137563779086) (lf 13893165199) (lf 13893165199)) (node (lf 131407411994799) (lf 8560280149878373056580) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704491027) (lf 954870335466537012) (lf 5704491027) (lf 5704491027)) (node (lf 1098981675520925860) (lf 9298194936729743179822) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718605909) (lf 107762474844186) (lf 68725718605909) (lf 68725718605909)) (lf 68726792364093)) (node (node (lf 51129505521677) (lf 94568603549726) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 7231862342004387381256) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095056) (lf 7674728328156437577760) (lf 123709958095056) (lf 123709958095056)) (lf 3195163)) (node (node (lf 10625756967207516209176) (lf 15436677222) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412670170696942895236) (lf 8117288045344570212364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 108864805060676) (lf 66527500755045) (lf 66527500755045)) (lf 3424599))) (node (node (node (lf 1188972292462395396) (lf 16912572540) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1044936279962468488) (lf 9297933724652820332584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14295916691) (lf 8117414147233648443406) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 8560289158177139441734) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 9371954901322555981888) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 7305793443383040573466) (lf 139103322218709) (lf 139103322218709)) (lf 14093884496544365527102)) (node (node (lf 846764701413228684) (lf 125355600674856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401632412) (lf 8117414143935113560072) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 130852622024736) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 1008911880453062808) (lf 136354743648356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128106595147973) (lf 7231970430594467725324) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 127557308317776) (lf 16712016073) (lf 16712016073)) (lf 3424615))))) (node (node (node (node (node (lf 286727) (lf 3441003) (lf 286727) (lf 286727)) (node (lf 124255955353763) (lf 138555109113976) (lf 124255955353763) (lf 124255955353763)) (node (lf 128107132035269) (lf 8781496932788888633356) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1900648) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 711652313336627224) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234853) (lf 7084387486198430908456) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 8191237152325639897102) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 8191345275000580702288) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 126457260564582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1117019164847833190) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329564) (lf 8707745992987516633114) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 140204511576254)) (node (node (lf 990895282853224588) (lf 95669054717996) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362592303) (lf 7674728314962298044424) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 8781713116566119088160) (lf 59930430971941) (lf 59930430971941)) (lf 3326257))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 7084306414808068325404) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695939) (lf 8191345237617185357836) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 8781532987974186729532) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206988890263601156) (lf 954870333855924252) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154436111) (lf 9298113868637915480104) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 130851414065166) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8781713156148537688168) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957988797898440714) (lf 92369177608216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261210) (lf 6051171642093026263048) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025162911) (lf 90170691190816) (lf 123710025162911) (lf 123710025162911)) (lf 3252619)) (node (node (lf 88521357582479) (lf 123156980039726) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362575905) (lf 127552476479496) (lf 4362575905) (lf 4362575905)) (node (lf 134706081079493) (lf 107763145932836) (lf 134706081079493) (lf 134706081079493)) (lf 3277117))) (node (node (node (lf 9463472261) (lf 10604339230) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 8265006121918684200988) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 87970459942926) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 8117459212916736180292) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837190347636870) (lf 878307491996762156) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 167128854790184) (lf 8265006130714777223212) (lf 167128854790184) (lf 167128854790184)) (node (lf 14967087323) (lf 8191075029336124031002) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 51129505521691) (lf 98966515908636) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 8191047997842755108872) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 127554087092256) (lf 6510338129) (lf 6510338129)) (lf 3211535)) (node (node (lf 53328528793629) (lf 117660629778496) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 8781289767206029213708) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 8707854084876131860516) (lf 128108608643271) (lf 128108608643271)) (lf 3195211))) (node (node (node (lf 10134560903) (lf 1638595) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 9298275991627431346204) (lf 57727112224777) (lf 57727112224777)) (node (lf 184724396580942) (lf 107761669537806) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906709713) (lf 8707908145663846449220) (lf 15906709713) (lf 15906709713))) (node (node (lf 5704687621) (lf 1144016569262653498) (lf 5704687621) (lf 5704687621)) (node (lf 1564857) (lf 8265006135112823734324) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 122056126218266) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527037)) (node (node (lf 51131384569869) (lf 123155906297886) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 107761266884616) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709823778976) (lf 8707745996286051516448) (lf 123709823778976) (lf 123709823778976)) (lf 3490079)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 8117306059743079727116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295080) (lf 127556503011396) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3277149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 6346436649659320827928) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747652) (lf 8781532961585907662860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960547) (lf 127558113624156) (lf 7449960547) (lf 7449960547))) (node (node (lf 900812293645844612) (lf 109964250251288) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538124849165) (lf 8265006128515753967656) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045637) (lf 108861181181966) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 122060555403356) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520954929289) (lf 1035951072684589152) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 9372063005305799114848) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 114359544709146) (lf 1826911) (lf 1826911)) (lf 8523849825)) (node (node (lf 34636831121435) (lf 13423181868) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341855) (lf 8560172030501967134728) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280612) (lf 114360215797796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130181) (lf 8412471988117571960860) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794243) (lf 8781713105571002810380) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 114361826410556) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907278172292) (lf 864777999202385950) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 9371954888128416448552) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 8781641049076476379150) (lf 122609976533143) (lf 122609976533143)) (lf 16712106168)) (node (node (lf 120409073885339) (lf 105563317338136) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026805) (lf 78074452492296) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 90170691190816) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 122608365609119) (lf 139649654702126) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557171361) (lf 8560280116893024223240) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041039229124) (lf 8781532974780047196196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 9371810766343270563868) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 8781370833098833657870) (lf 7449731087) (lf 7449731087)) (node (lf 16040943847) (lf 8560226106682844512324) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812127763) (lf 1135001673426501676) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 7231862351899992031258) (lf 14967070931) (lf 14967070931)) (lf 16846119099)) (node (node (lf 33537051025421) (lf 116558702215196) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 7231844327605877866504) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 103364830920736) (lf 53332555735073) (lf 53332555735073)) (lf 3326223)) (node (node (lf 53328528777241) (lf 136352327729216) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940565910645915652) (lf 7674539165976971395084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 107764756545596) (lf 131407143297191) (lf 131407143297191)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 15033524320) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9297915704756752678942) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549364817) (lf 120955809267726) (lf 22549364817) (lf 22549364817)) (node (lf 15973810384) (lf 120959567364166) (lf 15973810384) (lf 15973810384))) (node (node (lf 2080579607) (lf 1008911878976176192) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 7231970438291049119770) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1139548161054703804)) (node (node (lf 103914386186381) (lf 95668786282536) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 120955406614536) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 8191291205416773091360) (lf 15504023779) (lf 15504023779)) (lf 3293473)) (node (node (lf 123708011454621) (lf 139652339056726) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044231) (lf 108861046964236) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257865) (lf 1622086) (lf 15638257865) (lf 15638257865)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 9371720692151699734552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747592) (lf 8191291194421656813580) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726115) (lf 129757271130206) (lf 15906726115) (lf 15906726115))) (node (node (lf 106507) (lf 878296495806578716) (lf 106507) (lf 106507)) (node (lf 130304812884133) (lf 954873083440300072) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785989) (lf 114358739402766) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 127558247841886) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808427158) (lf 1144037459983581280) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 76974940848136) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938719) (lf 120956614574106) (lf 52232909938719) (lf 52232909938719)) (lf 8523620417)) (node (node (lf 52228882915343) (lf 126455380754476) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 8117459179931387346952) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 127554355527716) (lf 130307497681093) (lf 130307497681093)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 9297933718055750565916) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 84671925010446) (lf 1925259) (lf 1925259)) (node (lf 15906726061) (lf 129754989428796) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 130853629116558) (lf 9372062974519473537064) (lf 130853629116558) (lf 130853629116558)) (node (lf 122060220711062) (lf 8781695092272004923406) (lf 122060220711062) (lf 122060220711062)) (lf 8389615723)) (node (node (lf 8043492070650799079562) (lf 125354526933016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 5903651732698609958920) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194654) (lf 8707601881097975398432) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326217)) (node (node (lf 122608365592719) (lf 123157382692916) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624272032) (lf 8781695088973470040072) (lf 106115624272032) (lf 106115624272032)) (node (lf 9003074085041038983332) (lf 114360215797796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 13087653934) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 9371909845535072895004) (lf 15503515811) (lf 15503515811)) (node (lf 14027448463) (lf 7305649321597894688782) (lf 14027448463) (lf 14027448463)) (node (lf 16040911023) (lf 129755526299716) (lf 16040911023) (lf 16040911023))) (node (node (lf 115459056910483) (lf 1026927929101942830) (lf 115459056910483) (lf 115459056910483)) (node (lf 134702591025317) (lf 9298276000423524368428) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 8707601877799440515098) (lf 16846119067) (lf 16846119067)) (lf 8389501021)) (node (node (lf 4093911069) (lf 136349911810076) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 8560009900915381501960) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 8707709967489032486944) (lf 123710025212065) (lf 123710025212065)) (lf 3277077)) (node (node (lf 10625756950164884652056) (lf 14362935382) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276696404162) (lf 6936696424625011425292) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1071984270166769830) (lf 127555966140476) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3293521))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 7084324435803647606824) (lf 128105521160329) (lf 128105521160329)) (node (lf 6107603027) (lf 7231970431693979353102) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 130855172161606) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1135012668542779456) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 9298122889031309770816) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 8560136011600552755226) (lf 139103053766869) (lf 139103053766869)) (lf 1139544861982818492)) (node (node (lf 121506840682637) (lf 13423149096) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 130851011411976) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 122056528871456) (lf 15504007331) (lf 15504007331)) (lf 3195173)) (node (node (lf 8265006124671624773784) (lf 138553498501216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466154191170060422) (lf 127552744914956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241449) (lf 1704016) (lf 15638241449) (lf 15638241449)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 7895918118056491204636) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 122055186694156) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 7305793462074738245692) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171595) (lf 837755301926486044) (lf 1171595) (lf 1171595)) (node (lf 129754989961380) (lf 1117002670025932840) (lf 129754989961380) (lf 129754989961380)) (node (lf 134155184283858) (lf 120955809267726) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549813) (lf 130857453863016) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1144052853146370172) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 8190984947447971807240) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 130852219371546) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8120967233)) (node (node (lf 88521357615255) (lf 98967723868206) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 8191291192222633558024) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 7305757420083579682852) (lf 130307766132901) (lf 130307766132901)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3309953) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 7084387479601361141788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 87970459942926) (lf 6376005711) (lf 6376005711)) (node (lf 16980484269) (lf 8781641074365243818044) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723245044522893318) (lf 1008913530189774888) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362461225) (lf 8264952087519248678956) (lf 4362461225) (lf 4362461225)) (node (lf 8255152219) (lf 7231844337501482516506) (lf 8255152219) (lf 8255152219)) (lf 17114833147)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 7231817306008113594376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 114359947362336) (lf 1843297) (lf 1843297)) (lf 3260685)) (node (node (lf 8191210140627843104910) (lf 136351925076026) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 6936615359831718608908) (lf 1614019) (lf 1614019)) (node (lf 13208364209916567371846) (lf 127554355527716) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3211591))) (node (node (node (lf 1543626759) (lf 13087752250) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 8486529180390187106332) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 8560027918612425900046) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8707854102468317904964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3557007385) (lf 1008913530995081268) (lf 3557007385) (lf 3557007385)) (node (lf 134153036562613) (lf 7084387492795500675124) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398294557) (lf 108861986488346) (lf 51133398294557) (lf 51133398294557)) (lf 139105067180253)) (node (node (lf 51131384602653) (lf 95668115193886) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665309) (lf 90169080578056) (lf 103916399665309) (lf 103916399665309)) (node (lf 1013431976714698912) (lf 107762877497376) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277083)) (node (node (lf 88521357631641) (lf 16644636792) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026937276495052932) (lf 8191075021639542636556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 114362363281476) (lf 57731273498665) (lf 57731273498665)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 16913031292) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962452104) (lf 6862972514117985091624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14698602707) (lf 8560136005003482988558) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8707908146763358076998) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 116561655914580) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 9298194946625347829824) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 107762474844186) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415)) (node (node (lf 990879889489084556) (lf 126455112319016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298010295745849426076) (lf 8560136001704948105224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731139264581) (lf 8191345248612301635616) (lf 57731139264581) (lf 57731139264581)) (lf 3178801)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 103363488743436) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016041) (lf 129756331606096) (lf 16712016041) (lf 16712016041)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p30746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0554fff8ec618b43d688129ffb027c1d482c9054a3adc0088fd101621bcc0f089d09eeb108420e8f749ff71b2c1924ff981623fde05a804d053d3fd60328f069fe7031400880b09fe3121c2774fef8d9a0c927f6c7ad0e853f5e2108fd68edb206c3b647e38f020b223bec8370fc50ab63c988310efa0ab23c9c79305c93fae03684b49fd3027c7e8801101893f9e4078ee709d93f8e2ab8fe29fcb110c6474fe382ee131c29c85070a121bfc34e86ee9fb302747ec4fe182be13b27efc3bf009e16941ed4fdd813e3f627edc0331f853f6603280c49faf056c0544fd585920a940644fd38a0227427e8c09f1f9f05dc0584fcd8ca219b27e5c033014d3f262378fc7859a3f167d187d69f87107c7d94fc1814a1ce439d8835106e1d6c3988123000a01f27dfc03300f91d7e40d875e987306b40d28c389f7b01ac1ff83f49f77161c6d34fb984ca3bea7dbc25b05693ed61468fb39f5e029a149c6dd0526059c7d8c62d1d7602a27d7cebb0c593eb6747854f1aed3eae2218ca09df300cc1358ef89f5317241fe83f49f4f097c1664fa58da618b27d1c7f10f093e863ec87e908d210742754f69807e3da27cfc3c11d660bcc1fa83f7049a10b422c802f090212ca7cec097007605540524f9b811e023418981169f33069c0d582f29f2f012c1ed4f95848e3aa27c9c54f08dd3e4601d80ab1d7618aa29dc7f1102114de29d84290a6d3e3e21584330a693cd636485230e05194632c86510871247e07f84b291cf0e74473491b862a09f2488c30905bd23ee05088c291ef246c48888f70e1a23ea488c7150e36247a47ac07b0e8b1d1441a872e837f23d40df8f351221070e17582e703853d567aa88789f1b155c28447cd8f9a10927c5c7b30fa13e2601f8f87814e3e162348f838e861eb43ec48c387360c8a457c82b0e65227e43c871910dd225618885fd0d65224e449889f067e2252449c34106a6230a443c435085a14e44438532911b20dc4054317862e3b42443c0a1013e0e5408181b88393221c47781c91125221e4578887111922be0e988ae9f030e5c1db4f7f82420c727bec2eb05ce06e247ac1bf11e93dee261819702453de617783b69eef07bc1da4f75819a048a7b9cf67014d1ece41b87b29ee33c7c1e64f6f82463db675f87389ed33da40524f6b88f212d27b4c3cb1ecf1d0c3d687ba91671f044158748910f073444341c98392074c4594f65873e0aca5efc0a1013e02745ef8bc9032e2eea7b1c5f11eb93d8615e88529ebf218443c871511013d7612985d49eb70e4c12782b28f170be43c54f4b862a1a4c2ff86ac905f1a6c4174f0f861a0e5c1d949179e1e3d2c48b478f82ca2f4a395c72b0f1d3d6635f87029eaf0d9c182883b8d3e0b7a3c8c2e50d521e4441d882c9eab21f438d88609ea71b2c1954f51813a0a8c04e8025002618f411f829c9e9f18fc379491791f61c7c48b4f4d8d361bc2457c1cb115d3d2e389871511dd3d060508f409e931afc3774913860a0b7a417c63b0ddd1e2e35482d30f1620ba0dfc1bf12261c6c47741bf8e321c7c47b41bb83760bbc0df4f47829a2f227a2c69f0de13d0e0a48c269e830e441914f3f8fbe1ffe41087fe9e7b1a6418586ac9e7715bc2ea478b90721e2a473c6cb0e0d1cb6396879105c91fe641d87f891a3096c32b85d6916b1a4c35648ab814222ac45a88d111ce048419e8cda9e731a8c170491d820e0bca48dc91b123a1c4447a4f378d720c6a79ac71d12350ae635f8704856f0adc17682b89e6703ac3db875790361d5a798c47909412a1e26681368def068c0cf82f28de71bdc33b86f29503289c5408339150d3cbe07d8f2d88f212ca795c6950d613ca633e85b08b6f1a7437a45b384ae15dc2e943b98cee19fc24f411d8b6619e42db4115823a0bac08a43b587720b9c1da4a93952a2a3c3898a929e4f05dc02780b09e4b0e5c3834f23862609f2402c04d1de11ca639488048167027414c804d01653c867758eef1e3f203478ec82b0f693c6e186827d1e330bb41d94f1786221aca78ac04f07b50fd61e083f49e27027402780b29e230c543594f0f923a244438b88f484ff09fc17787089e1b0c3418981fa894b194421c847f0a561b2425982ef0e0d127624e867b094909fe259867f0e0509ee13d82e904fd1ac618a86b09e170c5c3594f09862e1ac2783c09f018d3c162ac853a9e07096c780c56f0ba53bfe34a86aa9dfb040c29883a3096619fc3834efb807a0a1477cc0a71def0b1c77ac73b106e1e02779c09f018a031c047808d02060e7c1898eb29de302740594eef87761614776c03907991c9e053873d0e4e1ed41e64eeb8b0a18aa774c73f1dcf206c3f34ee58776163402283cc9dc7185421c4ee18f721dee3f8877a9dbf133c3414edd80c63b6e15580ba9db3134c21c4eb9807a3ae4053c097014d3b5e0228ed584c63b4e02e807c9da31a4c35740bb813202ea767c04504ca162410a4ecd862609e2765c30f076d1f6e25486750fb620e441147bd906a1ef2764c06301753b1e13a808e9d8b1ce4761c8350e893b0608782f29d7f20d43ad4ebd8eba20dc3a34ebb90221fc43a04eb9842a1cf43bcc82b0ef13ade22b80c69d6b11d42544eb384a60bca758c463019508be110822f005d3abe0f581169d5b094c2e94eab81f612ca754c5690b8108a610e8229005d) (ReplayFast.packedGroup 6 0xa2c224843b0842107c29c8d15188b31145dd4d15813e0ed414583a90546231c3284c2d8da61e160be85088e87400431641259bde111c2248125194d0a4e3b681d4824b37bc2238ea1087637bc1498125036a06cc0db8189088e107c1458743074e1e1436c862d1012202c41a88370eb61e046168065008e3fd415282c504be022c65cc11705d20ad2616cf751695303e3ad80eb106a1d423c2c3a72056347a3a1c4471af904962238449194e06240d98447089235f461281251a3d0a4e6f7844708921d0c1498ca7013a111c21d80c5019200441528ea11de20a043c2841f0c5a202c41b87811afa2fa61d382c88f0b1b7474a42938e8637bc22384490842107c3c28bc719720a4c65747859bde111c75087431bde111c3c2828b1ae230923c2c28b08763f7404f84470842107c36e8d8318562ec41d380a90e821fc440887850c560b24166857d054a097c13180cb203637223a1c0cf1bde111c224843b0e86329c591c09d098e155429c80c91fd60e8415c85048e8737bc22384490842107c3a18bc719720a3462247b5902234523a1c43b098e033c2aa85351bde111c210841b013e3f743da8d87185e2ee41d38289006602a43a087430fe21eb43c287a90f760b2416682a504be09ac13180cb1d4e3734008801f00da2c8c3698357059e08fc2be85a5079a39aa591cf6b0a091ed621d8fdd013e37bc223841f08360a2c36c862d1016203440788371056206c3c087b50f4e35c45f08b23074e0d5c16482cd059e0a9412f826b04c6032c6168be90022007c11f857d0b4a3bb46074d71883e327631688110fe21d0417f40cf9bde10f40678e2e983712d437f8532819f37bc224843d192e033c6f78445087a32741d48def087a306c04f843b01920a9420f82c90f0220dc4058dff1a2b1b6431647fd90621ff264ec1ad1bf51e1e3d68786993307e40fa830f0765311636c8fb0949300445244c1b851637fa3f9c4790d05033e6f780cf0fe52bde7f3862c904709ac76947f3887a38ba1aac8230ce9033e6f78355019e37bc57b87f297b3097c1624af782ae0a2c21e841f083a2bdc316880f10361f9c6fc8bc18aa213b257bc6dd15ed2bfe00f823c95ef10f47404a49803e08e2522c01d01891fce5ec8dee8ecf1fcc3b340cf819e15946f7843d1d0a37bc224843d192e37bc5ec81571bde033c5e083b517b20e9c263809d087619b460d852715ee2284522843907c6193c5244af7813a10ec28086d911f22bdc21c83e30c9e2bfa60dc3a7098e0ed404e8c1b114210e47e686530c3a14f4065806d096a19ec23c86ef0a15306e1d38c1a97b310f46b54bc1889210f41da8bd917823274622815b074e252c60dc6d91fa52f6629f843d08762f641d38c9918360a240ad8d151fad326621e853f19322f641d384c70876107c1458d71031206cc36c862d1016204441b87f10ed61d047eb901d028a2f3a6b8c3b5203e027c33682a3118e403264cc449088a10f421d8c171d1a32646b7828d02b60e9c8248d158e821cec3f888370f0a1dac16481d9054a062480f40cf9bde033c21e844918d52d0e283869d1e91033e82380cf06ab10f46ff40cf86aa10ec20f828b019e0e9c36c862d1012202c41a88370eb61dac3c08fd5031206cc21e8b428fc710e434e861d0ddd033e1458355088e10f421d841f1ae61b641d4862d1012202c4078835106e206c3ad87810f4e1f8c0c481b319820b34164814b019d1f8e04e84c70a720b241528389819600843284355889210f420f838906aa2f0464e8c45051a1b647d78fd68713111421e841f182e3a3414686d91f5e41221aac447089210f421d8bd9074e0d5460d82891fae1d043f8878505920a9480f81890366049468a4355874e10f420f828b0fc606240d986d90c5a2024405880f102220d441b881b0fe21d6c3c087a70e823f5c16682c9179e0514067c245088e1124210841d06aa0d5c17a83890246033c15647e385160e9c21d841f203e0a9436c862d101620dc3f14bd9883e35c45ec828b0db218b440887f10e82058417fc421015104960a283a7084210741448fd70e821ce439d87f1106a20dc3c2875b0ed60b241668123024a07541228389019e0bfc1564fd5813a3f525a1c157074e10ec16482a51fea07547ba810d16854126222843d182e3f5c6b75047888a10f47414727807e1614393502d8ab6131c8168504a08b03dc7cd504388e2270a820c4eb207f1df43e84753901620dc3e84083906e1d4a040c0830002020281ec10903f540ee17783b08e671ccc41587829ee33bac2c28f70a06b0efc81a8504a073126424b9020a06f108420f803f1dd63aec05550358932125c81250338a66040c25a475590561d52818c75b106a1ec23eec8310fb940be12782b49fd7027c7f5502d813e131c2aa81ad1fd714d406284791fd53fde04e81771fed40ae0868f7503aa1d6c41a87689fef3fdc7e84f8d898e3e32814c065008e023a813c7d90ee31eb43b85025a04210e2811cf6b0a65408630e861b0d05407e04f80c8a03b0e9c0ec501b8022007c151823ca0330ed480bc2a3131940560868035019a03a27a4c4c71e9214e2809c55b08e54046135807ca01f1c0429c500d8ca610e2805c6c5064940261e28682a00f011c05850058f021e9641b87a4a007150c2765001884210744048811106a1fc43ad87410246)) (q (ReplayFast.packedGroup 6 0x6a436c862d101220d43ad87a700fe3dd461c47a7813a131c0bb80b10a0e00647b586510a65039e21d85590cca11cc2248fe318de01fe20f828b08921b64316880f10361e9c3f383a906ae202c41b8731083a13bc0738409165e01fc65140e78922320a03fc0e301ce0174135807e963f131c2834ad3858a37bc2248ca51bde033c09282c508922f0c14585590876108420f86d90c5a3f6c40887f10e8202ac01f8b2f08e610246414a458d3a1bbc33f8c1a946f15642638b431f190b1609280cf1bde111421d82c5027e0bfc5e4816117e91d0e522813685ff027c2ac81ad019207e41c98c98858b033c0928def05fe2eec22284471d3610ec20f828b0e862f2436c862d101620dc3c082c500ca3f640238ff503be0a9404583a917b10b1621d8665013e0b147fe80c8938f1b2438342c5854a0ea41628e1504d62dc23a1c28b088a111c74d8743013e10ec56980651fba031c0d582a30de6196c36c89c703c628da58ac6dd0c592b4e2228ba5088a2b4a3a1c7431c2d2ad6019826b014e3bd416647438876404c7fb841f05161d0c7ee84090312068436c862d17ea20443f8874108424004055803f1a051d0e145855b1fee107c55a818903422b4c58f8b470db21d0a569c28b0db23f6c5fa4ab588763fdc04f80c9118e0ac432d82a3193213ec4e3c28b07521b645658adb15a60ecc389831115ad20be0198fc085ff033c092809f087615640d680c9018a01b417f8ac70cb61ed626784b51e091dbe55a8aad0e262ae217fc0cf024a10ec2ac82ff08e6027c0d680c500223bc4140815b1bde111c33484071d42107c20e86d90c5a203c40d87e71d2a13bc2488e5887c70b9c15a42ff8876033c09282ff0ab2027c0d680c9056232640ad8ac709a6061217fc09f087604940d680c9054a3f746f7844705fe30bc5dc8289075200cc05383899dea0b2217fc43b024a06b47ee8def088e0a2c36c8c251fb62eaa0adc09f035a03242ac84c7205a14e456383a1057104960928def088a3a646f78445024a056c1c48d7682b737bc222812505fe04fc5e483e302b6307a1f1cdef024a20ba17fc1251bde112422283e31942111422383b51d360bfc5e481710a0213d474c853f088a10ec4e388c703121ed43f8876f2039271e145809f087630ac1d486d9031223e480680c885ff111474c8445083e0a2c36c862d10221fc43a082ff183d0f8e0928def089211141f18ca08ec340ec08943e39bde111422381251d362c545e48171076a2f8474c8189088a10ec1458c2b074e0f8c7fa87b50ec21fc43b7810d03a90f8e2228189051630ac1d382b10cae06f408183e28ec31ed43f887611eea2d1a1f1c9cd07c6271a615c41f198e3dd436c8ffe97c310ec1da809f019203143298657004210e426484451a8a0e9c4b089c9139a072c1f1892f1d56271a193c39b064d1ed6145841f0f692c566f78125162a2eee2228e98962b37bc092882f074e0a2c80c482f888a35da092c0cf1bde111c224843b024a04fc4178555162a2eec5e4c09d1ff12eee09f8b231776028426981b3026e04e400e80d501a23ac425a82b10a7a1bfc192482f905e2c545e4815702ca31225ddcbbb02b6057c5e24bbb9892059c5dd4bc9827e027c5e48ff916472c8c0ad814502be2f4a5e4c4d30366027c09c8539201e3fea591cb2302ce054c5e44b2397ba053c6624b15827e2c545918be1189e057c6574be1813a06cc7f94b23964605140af8d209647360c0a98cc8962b2c546c1816717c12c560ad815f185520be09f84c70a12141c34e882f1e921bbc33f86ff206522d637f9022905f055c627816117c22c8c0d9814b19911f8e20f841d0dba2bda092c125076a1f8c41783a70de62744450c6db1c2120be09287e307131bcc1da83a7071106e604e81b88fc704943798d7b07520ed41c4c6d913a106e60648ac7018a196c267806d096a14da092cb15074e20bc0678555098e0e2404e81251bde10ec1da8c4511da14cc0dc81711142141c3f185088373040c06783a7076a19940dc82e71ed6141445a8bd491e719f430e85d50cbd23b629886510caa23b41f188f2988b027429c88630ca12c564178def089230fa417c0cf0aaa131c1c4809d024a10ec1da8ac7036a20bc6a483a7162a3adc01084390ca218742998f6b185b1414377869317ab274c4e48713139d2c563298863087120be145843b024a0e2404e84c7019e155456381b5083e0ea436c862d1016203c41b881b0f021e9c1ab82cf1ae63adc008801f00423bc421c8651053e18742998f6b0a0a20bc7d3823e958f032432d8538918f027c06280c9004240321c4c389118e2b1c1da83a7202d2b1e1c48d48918f0a245fc4389962a0e241da86f3074e0a2c36c8bd487130a2c6f78449083e30b41c480cf0aaa131c58a83a70516049421d809f03660ed43c282a3158e231c21c86510c3a2b3437786930e262b223c2c4c70f090e260678555098e0a2c0928def089210ec20f8539071230b636c862d10221fc43a082ff17850e2604f865b07112c5658a828b076a1bcc36c83a917ab0a8c5654b15851604940678def0892108420f8d15188a06242aa84c7051610ec20f809f036606d45ea8c2d0c5a2c5403280c71ae7196c32985331ae310e459bc3c309692c5658a9001166d30b62aa84c718592f5614586d91fb62f5268ac555098e) (ReplayFast.packedGroup 6 0x33ee02780b099f3015c76d4595840a165267bc3550ff50f763d783fd00220f7267ac45d00e20a940654cc9840600ba663c16301511d76316842309d906660cc875c998b12441e74cc1809601ac1ff808e824f13040668126993b16f41f34c4f80660292624c4c31041311602b80b898730a347e545c588b60fca2cac5950b8a15ea617c057017530b622e8071019530ae100877298371b2c1ce8324978b0aac5fa48c7832e1f1441fc0050171192e30482ab0c9520e62ab84c708be14e241bc5c907e920d603887ae9063117403880c49057015c39c8ec3017520a62308fea8cb3019477944a58cb21292413c0971ed1209604b8f90904300ec5e247e7887a1f9a40ac43d08d5201e14581248fef118c463472787761c9a3c5c6890f151fd622f900e8f8b026c7bd43cb87760f2a1e7c3bb079d0f261dd83c8879b0eec1e641278136049a1f3c3bd07cd048e04d8122817b026405e40bf813202fa05cc09901710f961de83e4814b025c05240a9812e02a2055c09701551d0e23087428f5f116c7d447258f5e1c923d1c7af0f451eb641887c48f2720c43c947ab8f5a1eaa3b1c7ad0ec51d663d687588e9f1eb43a74797906e1e5a007c837001d1dde41b87768403208410047f190421fda1aac83906a91fae41c87f48f3b20e43ce43038fe20c0a3e5c7f1107d1ea63f887a88f8320ac3e04775906a1dd2391c8350e451f2641a88148f8f20d43f54675905219d23e2c8250ce91e6e41386748c27201c30944258f9210923cbc7c708491e563e584248eeb1f1421243038f360c0a172c79705c91dce3ca82e484031dcc10047258eea0802007c725001d1c8e391800e980f028404f81ba980705a40584bf5889202647644beb80960f6a48fc481123d2a1e0508a868273028409c4135814204d209dc0a1027504f6050813c87f30f041fc43f187820fc2061c09f01852f8604f8eb08197027c0654137814204da242c3c3090902d604e80b4815f027405743f787820fda1f9c3c107e515ee1e2857a87af0efc1eb43df877e0f7a1eec3bf07b90f6e1df83da818b027c0624bd9813e3ada058c09d01612ee61df8bb8818f118c0634bc988ae3f722fdc5fb1e552f1e1df8f149037121c28347ef90361fba5e2c097029203347b780aa97771ecc3984bb980a212642d683de9703116c21c479989961e6240ec7f110392df62c985a10d052d0e1df841707b52bde37d864a95a7019c56947e7812e1f9a569c06905e52b1e04e8fce946f182432548ed88be131c2ab8534916b3c7c3154811813a05dc8034095807e02523f3c03301291cde3d68736812b025423547b5813a3c9a04ac7d102b60292049c09300220252157c6dd09d9090e02e8fbe8477090c00b823a818f027c03782af018d1e9e23d84d88f331324341427784ee0bca3aec2e50f5e1e6239dc8370eb90f661ec815302be33021eccd6d028a344217fc04904ea090a067c2a3048503261df83d880ff01fc6f7844918f601fc6f78447088a032409f80cf1c822f2460182ff0e76058c71d473b8876052467a81a1099a231a17fc44502aa354a067c0c9027e01fc0678def088e10ec17f8bc9027e1d0c39d87a70f091d0e04f84d303661d0a3d3c4c70aaa141c284869d118e1bbc0da88b48e7704fc6038d590e76050c26385550a0e33ec0d98fea8f0b1e145eb8bcb028e30023c2c7850286057467947859aa2054465e473b980e38fc0ae8d58824b0a345f540c980fe37bc0648124858b09ac04041b98e62056e41b873a824b111471940c9813e01fc0678def087604940ad8559035a03240628ac70cb601b43da415b819e0b1403f815b037238dc3d3853f076a1f9c3c2431386260bca405c22b04f51f9e1d59042837337bc03f82c502b6049421d8bc9037206cc0c047a785020a1c4028d888f0b107c20e87848eb70eac36b89d082b7033c162807f1bde10ec263855502b61e9c5e48665118e05c40c481b50fce14cc7b585050da62b4c3ad8d571702202c67c475b8eb60a041438805199a2d6c694880b875640aa3adc41f0c5a20244058835106e1d6c398881111da28da569c09f1fea194c6b84a45878610e251bcf75167923b613580351da520467ba8cf68fcf027c328865b00423ada3d3c07f024a37ba210c28d1bb10b1603f8beb00fe38dc6f780cf00fe0b1409287e708e2199421047859aa21e1457b4421851a108420f80a90e821cec3f8883710221cc4316862b11da1e9c2be858710460efc7cb83db00a22d6a3f3c43b08e619941468421083e02a43a0873b0fe220dc40887310c5a23b43d3882308121f9a3d3c7a7206e23b2479c3bf00a20f6a411c033104523b636b8e3c8fcf1b5c5be47a78dae388a3c2c6d71aa10b1603f8def024a1e141628e368f0b10ec263809f019e155456381b50cca056c1da807f1bde2f5c1d58d7311da3adc299806f1ed623cc61642c58876131c04f80cf0aaa37bc03f815b024a2b1c0d9841f051a1e143698c9c824b111c71c407f9bde0b1403f84450892328203fc07f027e2f2403f813f058a04940678def088e112421d87a70fce05940b08bc48fcf15642638a371f1a141c0d48a448f4f05845e3407f858a37bc224807f1949106e021841d0836124427783cb01cf1f9c40d87b680ff033c6f78449088e04941628ca715a610ec2ac866508e6107c14580e70312))) (q (q (ReplayFast.packedGroup 6 0x458e87e91618fa2457e3d98fa8a2bb12f421f8796a2b7018c1f35159873e0ad284ec1412139428e15590a2a27b056c761913d0149455e01f9110a2ab3b9c278515388ae11ca8a8c01501613ebe7d780aaa29f05b454343e580c60f928a6cad3011d03b609380ed067613ba8a5c6dd09dd3ac62608eb0a293039c2775147880611ca3d5c7ab0fd145163b187e8a2870f2c8a0c0e709d544fe0d080c49c7738ec09b513d800202e289dc03b02c6029289cc05d07c944de7c583caa0eb00fc0524751821a050406680eb0ea23b0c75f9074a26b118c7fa5133847208f42f98f3ca263195c12d85d2a25f134c09c46c3805e095417946c18d821b0c21c512d8022007c120512b856206ac80f4837880a01ac41b512982ee141a874c03d0b0e43a2344c6890d512c1e038845d1e0d2c161d0865b05712c0e32a8708953f19443824a9d96062a7c54e85dd15352c0e58285e30bc22c0a582cb070bbe2c12893c41f0fa611aa892c44308d6440c05d51238d7e1c1a801c4bd20054486263845f08712d0e0288b42a23f00f414880a6a23b11042354425877a109288dd11919391f0e2f287290f8544668798814a22f057487890fca22b0e8c38547fd8a9a119a3eec775101218b2339c7fd0fba170433984a89f1f10ac7c7853307461c12889c16d099a141a831c03520c544460ae80a4a21f43d42344ea79d4e1cba274cee709d144367ab823aa21711840d680c4a2131a0430f51078c32185c24c9105892e1a0a881c74f0fb144063ba87cea1ff063405c50fd8a9e11a2212cc9d0c12109287dc7cf08cd43e601b906d21ef205487ac7370fb1437e86f83e69fab00cc7ea4b438b562d0a879c7c10fa543c67c180a4a1df40fc27850ed8a761f5c23550eb806643a63158ebb014d439e40a90e59f06029a871c4c10f2d438601d80a6a1bf177c76950dd858e02f43bfcec30efd15ce1e085730ade00bc1fb83f508b2247a86dc4591e5d42f61e090bca1b311641fa50d78612045a7b8c3bb1ee1435676190c2a1a70f343dc87bb0ef61cdc10a800700f943461fe8fdea19f105c5e34795850e18243ca909aa19b1cdc03e41b5836a0312865c00500f1432626884cf214d1e5629d8794a18f095410350c5808a16341e750c380c6112405c44258f821092828c40b20a143067ec839f1fe942fe23081b71fb1147628e84a707e542f622d9024a1770aac05e465988ba01ac1fa865907e53b6e2278edaa17305c405850b789223ea40738f6aa16b0bc415a41b183622a1a858d0b101d542ce28485070d3a1b0434150b1800a01ea841c0cd210542be5dd8fa980863ea2856c46103663f62855c479093d42a626b84d5214f165c2d38682a14b017401a8c9d1de6418a851c18d089e02f4850c649213f20743a6507580ae41d284ec03500ae418c398872f0e763b0c83a5045a08a02322bbc2570aee081a84dc58d212d426608184b6a12f1824315427784de09da84ac69b0b61424e2258774a1230e64192508f836a06dc1794f6b8a8a3daa7f7c00501d506c60d884391fde04ea846c4c70a09422e398815b189d42262558484a10f1e2416947a38f4619d2842c2e70379420e0c884c302453f560aa8fd520c5420623180c4a0ff01b403782f2993b111c64e507da05a10e2746c4c1031a3a34091507b803e08fa82dc3c120b541e63b6874aa0ef01d41795071889a41c283ac18d1eea02e2839c0cd01d541c60ca80b8a0df18546b9c0a11ae541b61338ed2a0d70c2408d506980ae01ea833c03f0b0a419681d80a4a0c7043403d483788b620da830c0470161417e14c905d809a02ba82dc615170141667b38cc4a0af02943ab873ea0ab0a1405350078d32401a829c197104141462ce8beaa06f40dc5fa4eed80923bb2827c30d04f1413622681970179412e0d684611fb9412623180c71f323f72823c03f207b0a142c480a720773d9c1e650378e8e056c053502d8c32185c341502b8d460b8a811c0cd02921f1280cc7990d06186421c5017877e10e2807c6810965403667c874500f13f362268fcca00f0c2c3575001805208f27ffc5ab11e53f3e7e782429ffb0a141318ffb9f9606e47df4ff9800e3ae27fbc5970b4e0f443cc850b0c7318e421c4ff389aa1a0a7f5c569048e17043468fe78ff61fac2c74a458dca1b7c3cc8a450d053f8e1cc900a9fb706247ebc1491c813f560dc80a49fa70a1476b8fcf83723f2a413c1630922209a7e6c19701711eb62318fd88c271eb43094fc182b602aa764c04b1d913ec61ff85ab17d53ea624883ca9f4f1d1c0ad80a89f2f01442d583de873b0e74365870a8f37163c3f8879a8ee71ffc3b94f91818a01b41794f7b8ef21cf40554cf9889e33e27b7c26b00fa2eec1e54f6b897a13aa760c1111d813da625781069e931eec795cfed01493c9e2c483cc9e2b169c321869d07bd3c1634e86f09de71ef43974d879b0e3ac2776c275011534460218d109db311f406b4ec987fe3ade035808c9d6303340a68122864f1b3c193410181fa04040174ea79d8602e2746c75f0e9602e2720c0cd024538ee0d1813b064a402c33f86770942142a6ffc6d30c5d376636b86309b9b16046154d87a06233126c1c5c907e135ce22f8ed89ae303246abc6a10b613526020821b01da15f424383de9a431b5c3164d15874a40f23f0c7e109d534463158f1f1989) (ReplayFast.packedGroup 6 0xaac77d529f9ece331a7bac1411ee94a7622883f28ebf46cc3af9082a53703348b7c2ab22dd4a6614f8f12a38b011c03584510806471294bc45908714a5609b8429018946ce21f91b2a527015c8384727851a1c9a948c43920130f0c8044eef84d61eec77741b182e2133404e84570162005400c81b0a107050484150b18532190a3acc54f0072124408681591f421cdc3ac90b0a0e704340a09072a51f1a5c355528d8efa223427584230c554a2e03c800704291de63bc8782a04b0efc24b84f320494a2620392878b4a23ca411c033104606e48e75285880e16741ed5283897a13ba50dc4eb087e3b9c50d451d889a1472940c04b07fe0322193c267006e4812099c133064d49fe22190fca19b113405c47bba19a1eea93ec479096149ee0328bc9009610248a981e70119424e25e9092a4f30a14055522188a64882664c3c100ea332265ec0fb022d2c8e65e81971aa51e165918784a383144c8e052778d4a244293ac5ff1e210b76182869f05b949ce2808566987f027c61f52718d261aaa937c3a10e1149b61cc832aa4d7009400990071e2208fa074c09d01d22fc2934c3a12245499e0ca8d18a11700cc02b908b00f949963528f30a4c70c1c351822d05c149861448dd28393071460381c8a4b30c2c16f40e9813e31b492c8843086e03a41b7837306ca213c430828d050a0b047048d91109608b432140e9a4b203a404e80130036374c931828124c2022c4258b6d0066015c05587391d860a8c76d826b1c16198470352638512213a930c09d044e0a7292fc6a51225497692e8cc302a235d292ec14302ba345a92dc14902aa330a92cc0a124af05246715255915e01e282bd057188e06446505057832e06346bb42cf851a3822074c09d17e2028467182cf021200ec066814920ae03a2929c14d17a149461e083c3236d493e438886f005d1d8618781eb0ec122ce4598c9ca49b0bbc259524b9e163c44049524986d20ed205ec0bd0efe0b22923c15d0151491602482d504e208e2921c04723f5490616382fb059148fe1418be8a47b05ec912523b82e202ba91cc08d0c02022a82ac03d20a948de221805704d63efa374c6e90d0548c62638453246148d61318285059948ce2678532a463155429c522f85064782916ccf9055648aa8c7cec3231d469622691a4a4571dfc1635225809a4892914c04d052a3bc2913c4310cbd489614a80aea44743d4237520380ba480a910c55908e5480e9018814a43f11840d68fe8a43b0c2416d521b840e00ba90cc06b011d485e0318c9ca07f40fc27652158bea0472880d10108cd484e02f819301713a9e753807a95ff004457f5211803e16cc1fa506d806e41b2907c44723a548362288403241701ac1fa52098ade1742903c189021214fc0fd52058886015c2359203a1ea01f27dfc46b21ea3efa121c81521ea090a900c06517b13bce0238ef09da701747698ef3193947fe0b89060a3fb03440cf8136a3f705d405751f982be40728fbc26d040608e28fac5a90b321a0a8f9c461018947c62a0843f08d947be1848118a3db091c8f5c5690b8547a623180710b9a0fd286fc0390fa21f3c3e987b30f7a22bc86f83cca3cf110423643e588920f923cdc6090c221e6a8f2d17f1f81478e14d80b4a3c30e9c16651df80ca41145e451dd8982051c09142af82be151425e82aea3b700e41e551d9807e0f2a8ebc40b17d545a62b485850c1a33dc754451d897a1f1c761854520e2065402a851c87cb1ef4761806307ca02e42539168a3ab10cc31a850aa3a701741f351d18aaa11ca8e7c28d014d206e09f881aa39b0a347e151cb8f7214ec31451c9820612ca8e3c3fb0191471604683f31e5703ec7cd47e982ba13b479587e8a38706b44185165a2ca02a28e0c0f31d6941de0399076a37f00ec0528f831029443e07b85349fab015c7ea4b81809e0f7a521d10f00f5286e3ea8468941b290c50680e114352b967c280a49437037c5724a0d9436283250ec3c117011e462f182610f21286e50d80e5143946f60a19074a37743d404051b980e211741f94d8388b6360a8dbc0fb096941ee008907aa36b00a411f51b38a9211a28d8c60104f546be19889b2a35b012c1ef51ab88920f928d4c923128e038c4a74a43941a28e40718a42a34f110c23451a5832e31128d1c161014946862ee89dca33f115c062519d82ee02d286cc4fd0d3a1bb262fd0d918aa317c2c28c60a1b343642c4858d19694366645858719112b160bd80ae958712d486c84b28f270c040778792958301441ef4abd80ae3a9c03e4abb95762b2c560832f15892aee55d8ac306762af255dc335068e2aea8cdc0f901ea00ba8ccc03900f5465e01f80a6a32b110c05d48f580ae23d405d51938cae0fd28c8c2270d4d463e3e7846aa31b010c7e048c79d7e3b0c22688c68ebf1d7c3ea504d82b61f44235421b84ca0b4410d4fc18b0a0f32001d04d22de1d1c0018fc0a0cb00fc832518b80c644928c4c0ff005d461e2e683f887ab1a941704235846a0f5408e5185888602f28c1c063089202fa8c0c44308d545fe7c5846aa2fb010c1e5517b88d6010c89b517984d609945b15177807e3dcc1e5517580ae01f28b9c07307e93dbe01c8f6ea2e30b243bf8bf4a2df41343e2cebd0f8945b630484410ee945ae146862ca2d3062429a516782c644ec8b2cee909d5)) (q (ReplayFast.packedGroup 6 0x47ea9bac4c10fb94c1e22e83f51062172c0d581a704ef09dc98353738b7a17929afc54d08dd03c602e803900fa44e41f3919901e24d7a9b8d27705be1a7c286536f923e0fe2979c04902224bca9b6c24f04f14dae3a98630a6d30e4c1d9536787260ad20e9c1d31bed18be1e68f1f0c5d4d9630484470ee91f6e30484470f2d123e24784890fb533d614586dd0fb91c261cb870883a7074c67a8bf0a2ff45fc7724fa582e213340578fa50a1545568aa87b6a6c71b3419451d38b9e0fe27f5c05d087a00e43e887cf0fa64c043d987bd115e476c1e691d31fd601f29b0c4911ae933d667a8d40a6bf3ad479f8f949f4b0a047d24cf599ea38249aed1271b214d6e1318dc0a6b30a2c8f05357840a15ea67ace0916da33d43ac8e0299eb33d49aac55308dd33d69a6923d0fae1f647d18771021a374c6f783a717d2055c67a81d4a69b01749a6516d813645b29a9c6090c591d7614586dd02be1d729a8c6ff0da1036e06d87229fcf15a47f385c090671ffc419435586aa1fec7ca534d902a4d263e988af20c54cee08b808a83a7074c6fb4cb98c1222d20e9c1d317e232e4704516d898245b285ac189206132e665c8d40a08b0bbc85a4d358b1a161469a40d181a200ba65cc065208a4d249a9935126761f643b8810900ca32e49a65353a36611ac21e8e70a6a30bbc17880f70f5a0ad4061533b85ce045a65cc46320c24cec65c80c2a69f0ba408b533b827e06240de81d702e24cea9a6c7d90ee204247ec818926a14d261e39349008e019491c5045878e4d24023806508c242fc0da9045269a02249a7841f087a01fc9a98db1116b01142c6828711694d4e14a8117061217d411d534f88d61f443d98ee51b2211848228065008e42fc0da934d011211ac2fa8ff5054a1f5c7d18be9269d4d461d5855303b54d3e08b830904760a546e9534d84ee022a9a4c40f26914d2e02191e4a6934114231866aa68f12449775345808e4184778934382f60a7a7e2c46b1f8a0b1a9a0c8151f173e2c96b533f84e209b41794be985162fa299ec7bd19394ce60c893309977055c80e41d399762fc422e8ff5008e196420293391af60f1c08e8e9d1b820114132858912fa0f34044824f04f20c3478e893713961f4c0e9846ea673381c6c88585008a0a1c8f2841f1169449e77280450b1a0a1c78e912711694cde30488b499772fc465d8e089eeb420c83081711a3932ee99b845d215a3f640c483c1208a1014024809f1eea4ce43dc853b1a8e32ec8188d43098e3bc421c82810c0e3baa7bad33d0f623c7475f87d308d63dd4671533da31a381a99bc45d1fb206248228405266d4cee2a48faca66f4cdc6a05339a31a35e299bd3371e3a1f4c8d98e04a66f010c7d48fc11d223a5c91e85492366418471a87d9027e1dc480e533587320ad2999c2c919eb062467a5331828a4072158c1b7056230b258ac28b16294bd623081b325ea04f2997c91f005d39060a08e40a6531304994532d854a2c1a98fc3ab263e3762995c53b1bb11f7630487dca5171dec457928aa653051c275479587761e523f0c3ab0a9607622a2c4bd0a8a056424887e0a64f026c26090fd264b45b43e7532382e21334285532182de0a7a607c10d210605040668c0ea63f0b344468780a63b05642488f6aa637133409c52fd81364bf22d1c5a30d054c662c682870c554c5e8598438a2b320c48ac8b06a08b019402390451fb14c560b781bca6270eac16653118f922022987c06500e21052800c01520014c360868080a61714b41fc4ee99dd202aa0dac06d036947568ea86429aa3058c0b08d50a28312448a08fa8a61302ac7b383caa0633ea48188eb0a60f3b04049530582c2375294fd29f1f514c0e01f90e5a1ca11aa980c43d21bf017486f52ffa58e46ca97ec4c30ee94bee02e8c9ca5f3153c2a48e0ca5ef11840d980c4950f05b40d08a8725eb007406252f384e2022a7bdc03f050a3dec76752f186560e647834ff389ae3fca977c3cb25db3e2c23752eb8866190a974c41907e94b9e16a823aa5cb10ac32152e38cee19f42da4f99a5c60fe27c8cf991f214b8e08182f2a57f162495f4f8d8dd605e47c64af788962bda970c03f258e205296fc55d03f14b767c591f0a5b703dc08b421b8082086a746c1471d19361e0218d86905320c441452d9887a43f2829c4c320a543a614890e8a4d73bfc93551a38086468a3a8c0350ea14b5e0228f26a5ab00dc7934f6980e63da2413c3bb104d33160218cc4a3ef01248fb515b8892456a8f6c451228d461e2ef91ec8d13116c8c342f985f21a22895c4632255049e0a681269f2b177c7ca48b5916a0f3292fc36524bd0b761b382dca5a7013c06443d586120f522cac61b0b294b461e692cf9f164602966ca0913a61c6c50552cba58e11aa763c0491d8d4b262668a1ca58f3e2c1e652c5850215f432152c3899a05b428452c18e7e41d2955c6eb25554afe1e692bd9f16447295dc27501254ae63048648a3b3114420190128bd715bc2f58eaca0b300fc82c913a9037476440d9074a56f013c05752b5827e33ea959c3ff17d54ac62048beaa55f132c853519980ba4662956c43d23a5426e143909aa55713340b9850aa16f056485b52a982d60c7c0d18134a54f0694269816b026d4a9614d8ef09dbb12f48b348b380c611244598edca5472f248ac9200a543) (ReplayFast.packedGroup 6 0xd52a28c5ab256103e607b80f901892f2e600814d1795513e38689d0a89b4eec4fc544b8a86151c7404e839d06153474754498c2e15eaa23c0fd02523b62a22d0a72565510e1df9120a8833c1c1cf80c4a87f16ac028823c81a3012411e8307267e2b4c068543d8aa24e1207fc48101fe035a866c057219950ee34b86aea87300f49ce5119a2324ab2874c03d052243a420f90e4a86f01c422e83f4a86b1cec0915433888630baa18c6eb0f3550be88e910319f150b60ba91e29df7098c77d542b8c2a4482a14c2790115509e4de89b7067627daa12c16920c1508e2ce83fd07b50b0e3bf82c2a2c7153c0219163092210748a142ff852e167c17f5421887a458aa0fc047254950760bd8cfaa83704344935419806a505e1359202936726cc4dd833b13a150563bf8be8a82700cc872540d9d8a41d289ec7d1227a1f3a97acec32819435686a8738949b134c97a4a3f949a0cec51f5411853602ba9c9c0cd1d19486e038845d0782027c9c983f5123e172c90d511f8522447c75dcebb212d4cbe038845d0782027c997540f84ce0202997d39324224cba6ffc57d1bfe1412a02c15f28094e6e1fe9286a21312cc33f9108a67b3cb428545758aea174a8b6d16d0f9d4c6e9cd931b00024cf440453b1a12e14ec9d8540d8a9e43ea9b8c30926e1502e0d980ca96870f845a154098da613c2957c4c9255d1fb60c8908309861fb23e1c5890b7a099c3e15407806e501a212c4470849501e1338ed2a41f1b5c9d147c38f86483aa02c6dd09e1500e34f82e2a80302cc72b527ba05a4f3a8efd27b23bd4ffe0b78e26a7fb18fc2844f839f0644729fdc08b05d24b6a8efc04b0812477a9fcc03d21c94fde33f86ee957f2afc53d820f15a14fd607d84b6a7e746cc72947539b9e0a3c6c544dd8ea6425a1e4c4dd07914fc6760808a836b11840da52bf808a4afa95ed2bd1dc91fb639d87ed0a3d4fbe211851ea7db4b5c6104cf3829233ca9f5c28f1b214fa627d8642a3ab00fc0ad87b3014a0f341e5813f23a94a463729290a2af455c96c53e781ee06f29f2c13d026e05ac19253e3841e36fa374c6eb27211b8e37186e89d0f154474353e18cf2187a6a9cd531c5d4f7e0709176a3bb1244749481b87ca155439c87b1103520fe0c6883f23b94a760358403253947562be848723a94d3e178934ea7bb209c701529fa53e380a9edc43d08d14f66659883719250966361825905e54f5e07083ca87cb114c2aa83e4975b15342a38bac8def1bdc09b4d538aa6151c6a94ee98eee084a0b3c03f02ce3ba436d9002963f155458f53d5899e14f29e9c18d23b94f4620283f2a5db4bb41e653cf8dd6190a9e6cec3185d4f2e37591d48dab1b5431653c9832a430a8e0d15b2356430c5fa824b1d523cfc8e053c79f3a350290cc40324314f1693f91579f06455a9e1c83718ad4f06243908c9043063441053bfa00e08ea9dec03f0886479470352fd8fa2056c627803f0f660f2c97e87d2a7771be45ea87150e2e27d29dcd12b018e118c7c853b789b210e299bcd97266d4c069808814a76b1b649a953b3a57220749d8c7d7223918be2c6862ea75f151c2334f67998e3d9c66253ad889a1dd2488c6a312214eae77384ee87ef01ac1fb46ed8cfe1bb29d4c5bd1be14e9e83b84af07f14e962ad85089d4f015c7534d978b1a16146cb53a38c1218a2992d32522394e8636b8dd487cb131c1f24af38e221c34579539f807e4e7622190e4a737161499b4cf79fe604f235dc6bb19ed44de89b846aa73310345b65397880a48629cac15b0f66206a9c9c07107e52f060ae86d717814c2601f85050a12121c09f9308a72313340b98508a11b1554846538f829202929c6c44121c901fe03f8df683a70a141468dc080ff4e340e9803f1c120a348e790e522ee439c3a0815b087e47342438fa30fa211bc270853f0da601fc70281ad185a0a9438e82c880ff39bc3cd807ea09301949799048a71b074c704803f051a43948e686d322ee473c0ad87d108de138429f8487087e4e346ba908d1aed4e360e98e09007e473c9c5c15b0fa24d529c4ce9d0b12370298dc6091dd53f0601f8fc0a29705b498d500b892212f48a5435d87220d748054201849208027d7c1630dae3eba06dc0db00f54e1e1358ed2a70b0eac0ee537f878a0814017537d8a960eac0ed537b82fa14329bbc25b0bad4d7616a83189def3bdc8e752b988824ae297ec8af25f94d6e01f91e4a5fb03848cc479b82f21432307c60f0f354a5618282f2a3f716346c3c4c11b0d458602691faa28b01c422e83f522172c1c12d9158a16b4a5460141d383a637da818c44b25f93fae2ab84c70fe927569be91451d61074e0e98bf126f63fac4ea804d26b92756818937700ee3f4460183c7093a27548e18831216a34624eac3c7082212444ea50319fa2380a7f5cfeb0022013494a866d2216118c0628f0703120a948b090311a3945869bf935a9fd73fac60191610a8247c43e88d1d0efa4df28b0cfd11d253fae7e88feb1d263a848b0911c9fd73a648e186451fd639d29c1cfa901ce4df29c0c29f23394a560088015034205a494a535b9d3210fc23587d71f464d6c163537f85024674708537d898212440a684ea9fd700e4901881504c63faa9bdc1d317e22db49bd904b26ee38129bdc8111c054de63a98466a6ef45848f851fb852a)))) (q (q (q (ReplayFast.packedGroup 6 0xd94184836705da298452f94d094c307c41db4a5f85da0c241db88e506ce07c44b54a3184da0462517c50f27ea22a2472c3091e322392452c38b1efd228e45188a5005d288e5178a2314c128be52f8a2f0bba28c252fc5e10bc6297a533c427244d030e03280c294b732fc5358a5b0e26299a092c1251c6d42064ac895b0e1a255a757c2bb1281340618486990d5d32fe4a887190e1e29a2472c3091d5e2394529c1f1076929465298a5091cb0c2416f86991eae23944f7c95712a21c644ac48e5861223944f74aa3a5f235d2510caa3144235840a28d009547388c67781471a9928860af8153197d27be09f9295072a5354a69927706120b7c7ab93710cf625ac4f78135225e00540588eab115238cc0b08c2693df04fc9b8921d299a1e3a4b5c13f1442533a273caa309ce2ab24b2c1211a2d22a645489ef12d614444b24e839c66151c71749ef8a2614544f74cf38566420415a4a578612295a5e5d44b1d0527ae52c8a5b0e1a29724b3c07508b6474a472c1f1022d233e101823c8f1f1e3c467816319e5233e3c78bca915327e44f5851912cd16ce1fb83f308b616ca449ccc90ba50cf644988cf11ca0cf445454d5872e4a523c7c16102961e3a529ca290bc6294a531c23d04064a5252bc2df0cf6035a52ac54d1c61288e53185df1465288627384e513c9287e50f8a2114aa146452e4a218a2a144c52b4a1f9442287c2888a22a33f01bc8cf54d386120e4416f867706495346a67895109c2253aa67c95913ce138c4fb424d84a20932a66c04d016152c640a90f323555196a3294b0a327464c8a254cb8c3a10e28a1c4912285464e038845123262c1aa64cec520e1531e582908c9037131c40d503b807240ec7e554c58886063405c8ec30f9e49faa61c19521750c4e2318065018e0234047944101f20c4a234c4430f623c7476187bd0fa6430c8d5851308d10936126802ea9831b1c3814ee3813e118c77150ef8a9e43bc87e5267888606342359103218512de41880c500da12da82bd0571986499c61b4079806e01e2a54cfbb29522d827ddc26504c62eba794c58d0b0e39726b2cfbb1ca931066208d6495f719dc7944aeb95d60cbc57d45278a4e4262a5fc6810cfa13626c2d3ab101d34d61e38d35188236129dbc5510a963a3a317c0450c5d15e601682070d0219f42bc93b69acf0f04a604d37832a06346914c41a97e34dc2c48d6696472c8c62054c188a210e2a5fc5850b0e34aa1f7c91f005e0fbc08284b6823701dc08d54bd832e2af2777c0391ddd41f61df90c920f952ee221883f24fd4a4621e8095812e0252571d0c322064f6a56fc6df0c6a4a420d6c4530ab206b40da901f15be2b8c25a54b98c2a117c80b54b7827e4adaa5ac1a11fb952ce03194aea7430e541d95023a0463af48d244dd89ba479a521c05d1485447e2c6911e9e6f45d439887b325a92b8e33f84cf28f214e256fc5350a6e1344a3c4a7f860e0bca450c38b1e6d1b6636c93a11c6d1b6636c88a0867f0d3c19f8ade870b0e1c1c28a7e86630cc41a5834315c552c603583ff00963b240478f2f0bd60fda7ebc04b1fad52be838910323653b5601b8ed4a95b012c1ff806b0121529ea5394ab84c652a61358dbea94f2dfc5adc26516b510861448420a71f1c549c752c981424b22607c035181d192e227864aa253155c894548f8b32523aa2ac31128a93fae0d78fea840315b410051698b1645a27fbc3bf1fed3e7e83b8f9e905f026c41750b3886642caa52c6c70871495632a85329d73098c01990551d721cf40039254a947483402385f124315286350849ea5eb10f497a8bc4a253131c89451c19d861ef48e0549f8a2638ca7c8c0c722563e429b2c3bd26c952760ad87d108dd526e8248c7aa1cf00fc8734ec780d63b1a7efc40b1fbd5266059807e907f1f4441f87ce9f173e2c2355497808a16249765495854a0a041635493806e098c03e5491809e508aa47c2050b9a5122834c46b21ea41a2a46c2632405290e21e8a42a9170a1c10a54898b7a25faa43c63d178d45ae304916aa90b0aac7dc54838d0219e424f50bb889e42eaa40c40908e50a4e149874aa8ff13fc969547da2e63cb2543c457150d0f262c28609077622343d9879707924e8a8f2c44323ca0004892547b8b7a18242238648a8f3196c1d08704a8ef005400e808ea8eb0a141468dc6a8e7510415a53899b2e4e221cfc393073e07eaa38c6811d554e3e386871315f53d2601f8f49079d070e0e18f0ca45748ac05d500fa37201c422b83f510622f64081900f2261197632e825b0ae93f5e95983ff00d615cca2e4f6d80763f5c7b6938ea8df05c467d546d8afa2e02805c1652015036e01a80daa8d7429c5e345b180962fac06486a10ae315c42d8529789a602841e09296a8d30a6c562483f8e763b0c41f54679d863b6aa32c45900d60fd42f5808ea8c73e8c164546188124882a2fc01100ea3c041ed5335881240e297bc16f0e85491e97b81b3149a01bc99a901ea3a3182458a503988a64742690d03928851d762a790fd0fa21df4446875c97830a3492387410e7e14ec7738d2108462f02a2ed2b31aae4a02a2dc83122a6149c8dc4b378aaa131c0da809f2402196c3298533166e4482a2cc3b5131902ae01980aaa44b05bc9125457831a430a855c697215551562f986aca8a717cc77f43558ad2) (ReplayFast.packedGroup 6 0x4de62a693791bb1534601f91cea4f70a5c93d4f8788863e1a8e6d1cd1f09533e4fb89f50e3627222b9d281092e1264959806b07fe012c21a84cb0ae61a0aa5cc43f0a8e3e12a3fceff251e0f7a7c2cf85239d4c5e76186090eea002476d52af89764e922ebc5d711a209745ec52738df62612798c4970f324c5a762d2af25d53ae637586689a2f473c588cec51db52c3e1428eb895fb2c3c588871b15f92b6e3cc84972042405a56cc14902c6345a0e0c2eb05ce070256bc3d11e612b2e0f6927295932b5c565870d15912b5e38a871115ad2b3656d8acd0e362b62a3ac2650599432686494b8a8db0c14186823ea7971b8437390088c53108c31450d38072434a3dbc263006e1d123abc17b279503b606684c109223ea43d887b71d7e1d5c77380eca3930bb4173827c9d5315f497647a18a5a4722323c24b0c8e3aa218ec38b063a066c3b387a0a8cb0e540e0464d87520a0c164451b8df62bdc32684230b72146c25383f6a8bb150425e9100a12f134c09b4a1b8a8212f450d500f87f6403a7f6c28d212e20244098ec31fda3b6c00091cea8b701ac2028090a897012ca325207850e098c9164079a40e01e2a1ac52d10614fd6861910310294f8e1dc8b80a75b09ac90244c3a34a065c26180cd286a1d1a534c5bd13e5297622984cf0871293e23889f4949729645258a4f0e26291a52cca5d14d21c5c52c4a5d8e2a1c7c52e538784d648b2820d44103793bbe02b8eee80eb01d42e783f488cf4104233537188c64ba23a2c05722ea1d1476d44e9897a376436b854309d2203a9a1c2ab1012204c29d87c90f0e1f5c32582c90e2e479a8cdd19b022d4ba627f84f90a0640d2812c49920494b96958856f28b94a5620383daa4c710648dc525d9e5e0fe292cc0992759403ea2d900ea4a7079496d522786221ab28f7c397138d46261b98f4486171a6492c42e18d320c2c1704105820a46228d0d19b0109464e34b8f30958711e4561425184a208a2883d05f0b563e5c883850321614536243946c84ef3c4c9a18cfa84df05ec8f1406784de01a4033827684df0234047826f1d811f36304844f0f9943ae76191a4a1af07a4062507d80e2117497450698bbe4f8a415c82b1f953dce2be90ea95272a4c3b787110e361c745874f4780664e1a4d7c9a713561c4c4d74ebb9d763f2a3fdc2ab089e48aa3f5c063245516463fd87eb0b211f761de87dc9dbf0fec5e34eaf91061c5443d4ea7a65a3be26aec98112fe17744be4d01a0c25204204947e997f05d467d4c0d87f6464a5f3c175053d27064dc832f138128c63d7801107fa360c30e80c907b611e45be48e58b4e41f2351c54d0aa2357221bc52b138d021e4fa89f70e1a27e2042d1ef2342021c472836506ce0c2486b83ad1e72498c11b84370d4602148a646a38a1a08dc93186a3011e0f4425084c90a1110de043830921ae3ce411b926311ca10dc5188be700d2023a21bc8e523420d941b384371c052f9e1e8849c879f00fc7b983ce928b25147578942954f0f0c1df85090945030e06183b68ae318cc2b84a638da240224b1d05712c5074e0e98bf094c31c344c24a5f87260eda51acbf3050a364a129d25d04a62f4c0a08bdc945f1b2476f4a2b88c2297a1eacbcd029a3032043d1ef11ca0d8c04383d5061229844b2c049197d189e2218ea6810f0c24043811684a705647a3408791ca0d941b381f1086e23941298627145e021c5f9916112c9021e472808706c6263a129ca2f04a6239486b81f106ca0d9c21b8e1092cb0a1c6c9462791ca0d94313808702c62532061c3950726030a313ca2b03e228bc47283650c4e254c0aa8d428c4f23941b18087131e23941b389e10c4e2592515c08711ca0d8c4c788e506ca0d9c21b8d01010e23941b389d913c22594313871913f9259651782531c21021e44a808692bb266c913899489cf0a3470844e3888641a2043c3090232239486b83ad06c602240438a6311ca0d8c86b9243075a07940f88a2f04a60d941ac836706120b8433b895c89c3138c27384e509c228aa271caa7155a138c51a495d97ce4874383912f086e262c4a1896512b92f9e21b8be6a44f1c643878ad8a43b266c8e9c9990e1a26725f3d47517cd30a6238856697cf30a41438be689cf139c51651b7886a10bc0174a2f945e46860f890d6a0d7133426480d69eff011c5624a2fa3de23941b283670a1a0f541b18049145e32fe13688ce945f239451890d684a70c244728253145e298608b8a31875a3b02517c25311ca41ac1d6929492d710fc7c5443792d65342129d1ef04a623941b1843707aa080c024823c886f23941b38363086e172e30a8642886f23941b3836306120bb41b2825314c2172c79e811727960bb453592e503ca19bc3218473086e10cc30b861908062a7c29c85d1145e28c45118e9695a7494c60e4a6b8862190a2e5c8e506ca0c241b3836305da298412986670cc20edc0f285cb119e0f549e591ef15a6023c20282e10cf619dc8db870513de2f2c4548a3112a1297e03780c493df4b9497585388b970c242e580490231172e472836706c60c2417683b703ca19841b28a6104a60f5417093cb0cf619dc34c87050232021c30285cb236e14dc4f78a2f146325ac74742538612094c51883d484a723941b1836504a64f2c52f91ef04de022479e8e0f13be46844ed4a5f91ca)) (q (ReplayFast.packedGroup 6 0x1a4c43d42f98c8a07bc35f825f078a0f0c32a868310ee1a6c349869f0bc221d443d885b1f2a20cc17c41f1910607bc1e283bf03e21a6c31d85af0bea219a0f8c84910e2542c43d8199077e0f0443a88670bc611c40f888570602191c43b85ef081d0c060f888572a1621ec0cc88750bc607bc3fc882d05760c04428884106d6294a0f8c1ef07262f740f8950710b521260f7871310f6248433a4199909a06640f782b911063d2c43d88670e26180443884710cdd066642681ef078a0f047b18f4b29f621ec4248199201121264418a670e263d6c86b8870833307bc34f869b005a0064787819906da0dac9e5824103a6230407288968fb701fc62c47a19b7e370c2de8db083e307c4765479f855631aa3c9d22903011e4617582f104f91e2625a81030a711d5e03b84148e5710cc7c746b985361d5a35ac3c314b916ce03585b2867f0d2c19f468786ea1e22180c3010d0d1a6618792528d2b03d452b468b88ae44fa33ac693244d17ce2048acc89cb11fc3d0407588b601d215cc397057112e622b8b3688eb09a43c8442f8c1245a21c5c03b1f5d0d6e17593a6863b521c78942f582b2458a169c3bd0fb5086e141821a83df21fc17a81ef005a0064010802b10f61c6492741ef871607bc18e830f05a63e04441431d90ce11c41c581ef077e006401083c106b63004a8042f58716225443341ef87160c740f782f486b70b4c44141ef83de237c0f8900706b6222c44e80e111b90d6e44888a701c6221217ac31d05a610bc1e1842707820d6c1778397072a0e4417a83ad123223a445b85390d3212e4470890b0676527a1adc31d06220ecc2f9847529b606641b4831d154e00ac1ad842f027617cc01680190042538c2728895114513962728bd3112a22440f288ad0242238a2f9c42f02f2142223ac31d29e217cc535847503d60d9472681d31182222433a80e3119119d61df83c329f911d6169831d0be629ac23a900706fd11d6a78802b0bda39340e988d3116211d21c5c69510c50c7634a886310f61c64169802d00320084015924f0e3219d409f81c5085e00ac0f481f1026e21244418841063a11d442f431d81de0e5c35c83410716229418e879f0a1e1e4c3848b030cb621dc12588568ceb538c0f788448bdb0e441828359076511d61cb8f5285a70b4ca7b887e85eb10c4217839114c50b4e4758895121217cc38782d3121a542448242d391d6225416988df11fd0b4e4758f170bda17fc48388bb200e236c169890124a2038c44742d3841e0bd438789030d161ad423a86750e56038c169888f065a294a33ac5690ce923ae37c869511e2542447546958d2a21fa46fc3bf07864a9a45fc5fd251d1a56a81871d11f2245493a88df117e24342f9c6950be5237e2fe8902917f15f445f802d00323cf456c823f11be41a448745f38bf617cc89948f9aa16540a34ac63d0d292246a6f88dd01be2242478c91511fa23e438788f0979b495c5fe814b17994a9e34b84a089370efc1e1849a91634a9c47348ad915a03944584695878a0efc34a85f30b5d393601680191c9a0902a85c8672a130efc1e085fd08e2103a301c603047d53f634b849a954f10bc34b8aa695b30f141e094fc87ab2b641ea50d78042109c86b49218bfa219a48ad50912421c5c48a55098e3a1c4448c550781c62102a6ad4d518cd54161d483ab1a99540e38d887aaa03022c20854ff8efe0b2aa7ec6550ba13c661748f18a0131afc80454fb8862109ca7ccc01061a297c32f54f78e1a21ea2f0c5e1109944ce1e283bf005a006489986950b691d4e3a98bec9c9b17ec11c46a38d4639342a98d60a9eb0c3452f45e18bc221eaa79c7730b8123d601988f4a9e30064778475189221d42a77c6a505c5066600c8ef106d202c2078c26104d200e496783cb079a018c2218815223244943e787d31f2a0aa476187bd115e03c440081991889002e0058212a9db112401f9136812b112404a54eb84be042404554e9892245eaa73c26b0e89539614682ab206d538e0168019004200ac92754cb82ea02c2076c14b008603b2a50c461013e1344a654f3784ce3cda118c223046200ba7bcc2eb1ef14f4603593d0979f012c2678beb29420322520cbcf029a305251fca3f065e0d1c52053f78142133482d53af8cf64fda222c44500c6065405c907920393dbe02b8f6e95af10fc9d74a3795ae055c51b51558922455466254c9899e47d2a2ac4d123e94c4686483da9aa30dd46a84ef7851a1fec15580011ded450ea648f9c9b0700d48a14d5787fa360a6a8c5031e0930061868f8097bb0d9c182936897af0a5495b4ad79aa228dc0b28bdc95731c6c38a8ab8946f28dc0aa8159180128de6a88bd68d530e541c9901e8d0f1a1c35447f18d422b5a3c6d4831aad1e262808f4e8d1f0c341d945c3861a0ec22c7c69528a90bee17d8569048e083c34782d30f121e343fc87f11f2a170c2c782bf0c12111c1608a37262218b2a70c4c70a11413682680a8953f529454f4bd3a4ae2f4a569d25715a50c76090831ca0ff41fc06554df81ca038444545238a4647baa6ec045226d536e18283630765536623885f5081d0a3e01e828f014d20fe221883f08d9473636b854d23993ca672f8f291b51428667c82ab089e4282a6bc28517d94a8e900824f254553561558dea959b012c0644ac995922b32a69c42908e5) (ReplayFast.packedGroup 6 0x2e223bfd34516b9160e2c192bd1b21160e4488dc28327064c70443c1887a537440a888f23821f3a0c9c12711d235040c98e0b07821dfc027946910da2db482885831c6921b66df905116bd1dfe6d38b89008e51a4710858385562f143bf923e8783018c4368d40832723a443f8dc31a82154c03194af008a2b8c9ed83c103261f443e787b31d861ef41e583cd17ea46ac2c1824b1d6a3cfc2e048e991d23822447c43d111d23a646f88e905360ed46a0846516da24542b283ab13921524702491598da23fe023809d217e11840328ff5056a40bc17482551192022a474c8df1de62db246fd34d1a81237604e88a1898e118421c486da0c643d49aa47ffa446524a247c03911bd049e4748bf11c0e350446e8e031c12049c2478d908fb7181c456460da0c24c84779448f887a102c8eb92d3090e15f42a7846d050e1f440ac928c824f38246a08e0311ba049c6a08d91091e3782093c4bf050e449c093860d18ce153c21e846d0fb21dc43eb8fa30f9e1d7402387db02b2075c23193ff01611f6e25e850f0a9e11949b287a38abe21b2306cde5215a319a093c4bf224e049c0c88cdc824f449c143854f087a11b43ec87710fae3e8c3e8873b0efa1d741de81590fb6130475888db2652049c276860b0c1a122c24987a311411f6e6818c3508c2075e02380651fea3f641528189058e53ac0eb4191887a153c23687d90ee2051c0c887e08c2336ac03f8c5c897f11943ed8da6891f10f487e87cf1d86484c5fa87bd00c652bc04c854f077a23fc02283c125de46ac2c1824b1d6a123c3ef84bf0ffe1844880490fa84236b20eec3a7245e53ac0ee490d8816011c03289d90abe06d47cd490599f64c8478948dd9a82241446e8b6c9217187c21c49098dba3f8246ec8dd1b21241e5e282ab282924166dd8ba3120743dc76a46118c221702480d1db079a3b548e0872e85f700e417d48e1827e121c47048ffa5b2011496348f9806e237a474c8e91c0623e46f088fda0a2381a47ccd4111e2350446e8b6c91e310f487e87d3115e23645af48eb9b9221fc62d48e99a82238ea108e0291c31b4c87748df821a290a2bbc577005d237696c90f51da91ade14182d10db60d5a1ecc3d919190c4e02383128c271df40a384c111b613b435b861291b7026c871460f8c1e1e5a46cc05d20c508c636084d88033006411848d78032528231cc0190c71235600c8a9e84a3006412841018032040212cc01904b1234e00c91a0820b006408248c98032466a126c0190499230600c8ee287df00641f748bb803241ba068c01901a122e600c942a916f006480c46c180321b02458c01922411b0e00c86c2915b00646b9465180321942252c019094908be00c822e8873006421c4229803208a2017c019005d229e1d188a58a5e10c2451c4c9099647d4975489d8dd6226e44d828121cd226e8ea87d11029095e12b85d48f8b1f147e64897a2da447243fc44310fd225640a858726d5224e1559124912310f48bf488f808a4b2a445c2870789222624884ea90c70b444314885918e1f3a441c6db0a9a40fc8d344ef887a11ac3e887cf0efa223427784ed238218c243fd18f178921ee00c8ee30cc2132426587ada14e433a0dec01923fe118c8608065008e1eb4063809d016650ac0de82eb01f21984a14487780321eb4771812b20c121d6367832890e30a94435c4611fe9219e04187771a91218e132911d22361f440038ee890bf120c8fa485b80322ee4231809f07b603242cd9371204a3cc2105c0370fa21f3c3e987b3115e0f341e5807d0416036a42bd08f20fd211601c884490a30ea4166484da59644dc3468fe690932e0424392b70c8604fca044845887a21062489136906710fca5e482d8cf613623fcd35f07523f1a3f9cfff082f198420b478d9ae22faa240c47f0902416c44947078d421fca35fd29d241a4ac42f985eb1e5e52b2323c7110e2a281a2f0c4ff09fa0e022d7c6092141138e408875f1a4d128e39d90828937440ca614351a1e24d521a6c351069a266a12ec33b0672256212bc01904ae097401744318032271ca528706877f10f41df8814884f09948bc858516b9103e0a1840e88234ac43c685f2881f3e9ca2b43f188a20fec1f9945f07e10f9e1458d9c87b353545fa43c58c124d0c31543c380fe32921e0c43d27b60efe87983e6872700e42714301821a35ea17dc0f124050be66dd882717c907c67178f8917fd07be1ec8e2e833305bca08402d8516374a015c2ab004f00fc81b4021a18a3c7c98c4019804e542c43383bf0782009c238840f0c0207c4015884d057e07bc804869f160a1be40138471077e0f0420780190042104491c8acb0bde18042ed94d903e21b4c46a88d911ae22e444d834505f500ae75781f0804f009c431802d00320084015924f03de066438f830085730dd47a741f1804e218a0ccc02710c607bc38b90091105049633386f2804f07bc7ab82b903de0664435869d03e2211400c80b108620f1401680270042109c015885b093613f492782f90722291442f82a30672049442842f9857207bc0cc886b0d3a0ecc188900910f61c4c44142b983de0664435869d003207c405883c5077e00b4196836706d6216c428849b0dd6074c1048e4d048221ec2d785db0f1507c60f78199077e0f0c435869d0a06128a0ccc19903de07c417c82b88603))) (q (q (ReplayFast.packedGroup 6 0xf840c88d4105f643f486f83c708150bee980846500fe0f1c598887f05f62ec2365c039259e2402312cb351daa318230ec07f18d9168e594807f16cd12fe22f84be8b2b134421c45918f6e319a2b4c0392232480c131890c891f0ed41d589c286af1184a0541d799da42745bb4191832606440eb8bf0855f350415781930322075c1ab8063091e2464590448f832606440eb8b1d1a820abc96c87cf06ae064c0c881d7091e153c2b4448f891e508458d448f80c624621abc1930322075c5fb8d41055e4b646a081930322075c1ab848f162e35040c98191055e153c3e785698f7a4ab42d283c70c8a0824232856713b227c42fe86010ad227d44bd86850b223e52247c7d3115e123c46c8b12891f18845218bec86af064c0c881d70cc2308a157c193032230740ebce031a820abc0eb835700c6531421e8ce9244a1d746eb435786ae018ca62854f087a1d7423687cf1d861ef4861818900c652bc13a8fdf0b2a46ac253942119ba37946e7845f09a60a540b7853d027204dc36580d50b4640021abc063298a153c21e83570b4a33ec5c0813f090e43bc7d086dd0e6e123a1abd2d900c61f4c457906306ae2d9a0ebcd411c060abc0eb843d0c3a3f7c3ae8dd7052a3bca30ec43d21fa1f4c457861d11b22dca30ec43d21fa1f4c45787d10efa153c2d28b81090e4ca4a02848f88ce489446c8b6488cf4d3459d41d79c063504157848f087a43f4a1087d10efa153c310843d077a1d7423381470982236c276862518ce1f643b887d71f46118c0eb446788ca33fc9128466891f380c6a0942115b1119e6e7807f18c90bee3228de305f62dba222c03924090abe21e8d41091e0abc22284671d3911161578d41091e02cca108e66855f3504157848f087a19842228fdf21fa1f4c4578acc888b350424786610889123e247886c897f134430e843888cf185482f85ab1f2e238485842af855e298c63942af9a820abc2a7843d154e12fc74e88c120be3e5c25d813f090e119a25fc6611fbe24245d442af855e32b43308caa855f0abc25f8fdf10d912fe1578465091e1fcc752448f8cc23a4a157c465055e0a647798661175e39742a9848e855f01fc72f4191832635040c882af097e350452b87a314d6018c748854f298a2c0c8f387d10efa223467492250c52375a581c43d1a4a48943ae8e4294d710f41de8cb719564c9c2a790fd18761f44912877d111a31fc314c629229a50123d1cc731c1e4bd43d14a57887a350452b85a51582121c5818063160a153ca6290fd0fa21f4c3be88af280a4bd47ef906314d52c167ef934d16dd2c0e2d28ac1090e10f46a08c9f0a9e43f43e8877d280a48a46e94a5794ae50846f04ad9a69a2d9a52bca5710fe3a5252bcc9f2842319a157c19303220abc6a084bf983a2f0c97a8bfa855f350425f82af14ae386c97a8ca294af10f47ef80b321fa1f4c4578a57159b018c8318b7494af3f7c46c8b34897f12fc15747a3a84239a225fcd4101661116a108e56881750845c842af81663a4a0c8c19308162fc421e83bd1a82380c2a784bf03222424222932723ce1f443be87a3055e2b347ef8a56959b1884565c4650cd51e8e3ae8e33052a48947798b46888b350470184bf0322242421e8acb0eba48a472141918c42153c1de8465032218248f3807f0fa237943d1915c832311945668621087a119403f844503220a54684816f20b92b36a4c8e649487119403f44bf9c062a9c52184bf1fbe2ea42d28ac1090e3f7c82f813f14362e92565cfdf1755290e5218d40954f119454fc0b314cf01fc72b490d807210f490182471099242602e891890db02cc752440b83262fc42058d4110da4d34748886d087a24343ae843d077a2edc5bf9327244a2d22314c6dd0c522422436c86d1fbe299a535cb4b244a2e0a533c43d077a290c5d18bab0eba4c9c52bcb7b244a2d12521c05d1c0624669a492d890db1194310807f269a3944436890da0c242b43c9486d887a0ef45c993270eba2cfc9128b78888b1d74713440b8816111425fc0b31d3911166a08553088a1194a00890d16d911166a0805d269211ba205c46529310d5ea108b6e83272fc4093c12703260c4e1ab83131b222454310890310d90c4e25f83571a820c4c20580631a82111474c93c90e8e1d2439d88af20c63dd45d44445809e350433094691d2e38d42a481570889102e0318e531cae15240ca93c90e921d2c457876d20c62e24023946919763882189cd4106ae12fc48c88f908ca0c4c6518e9d037a21ea189c8f914ae19846528ba908160c4a47cce570cc23952448d34d16b112fe1ab84bf013a22e413b8903013a22e443644bf813a22e413b8da689474d145c843579a820d5c2518063295e3812251c4a311223642251c09d117238221abc357224e18841e384be86af350448c8a4314ce23e42328357094523e647c85491d2d299e2328a5d14c719846524a5d8cc201fa52bc8f90a92198474c4a43813a22e4490c465078524666df86611b811e962a4846d204e4ce2251c07f19690d5e022809d1172128c0239469037a32c463f91b305060e9c16881570fa21cec3d287b321060d5c1e58c3b0da6121c99144a396662ecc46091b3099a1f442518b48911f15ec3cc45839b3222e46ca4193824e064c2c1888f122b188413b48e99a824d345b6488f9a824d34310886da68a) (ReplayFast.packedGroup 6 0x91666e810b087a11ac3eb8fa301e235045f49359048a1f443d9804322fa12542468c37087a11ac3e887b3079a0a2c3e787bd111a21fc8ad842f0daa0d52213c43d08d61f3c76180f11a82515c093846518da52646f0412781e235049a680f107c2028c093810b040210f49a5846b0fae1ca47d186210efe0a1c2c38265112a179c38d82cc83bb176c08e841304f6109a085c0f111be042a0dec40b219d042e08584a708d2042c68e80f107c2028c093804f1a820804a3484a909c630dc0329061037a23fc09f8d190a92077466d44e381e23504100809d00c622cca578d191172347a254c5db08ca433c59c8b3d0afa099410d8779245d11a6234810b094f02cc6754469821603c4051843d07c2049c23484a71a0e3e2c66b44a7808e03c41f080a3024e3504100809d087a51a425484e300ca41840de813f0b0607742a488ff094d077623787d70fb23e8c3b881dc8b0733bc7c58ccc83bb077466544e3986a3e2c61844a9887a018c45994af094e22e46848f8b19b1129e6818f8b19a9042e085824981663822085c10b01e23504100926704ee03c41008c6d07c2350405181270ebe09240de84a391fe3812124c3e108ca176c86785a716e215c446e420b8c2a4fa4460410b840203c4085820b08ca2a7c10080f10216082c0598ca484170f84051812708ca082c124807f094509261f080a3024e176c6a0843d0952011c77981bd28d20a041248d8b1b9e37ac020886284933bcc140846b1f161f5c6c48fa3074e138c16488711b29082e628934118cd042e07892671a8103c610087b5087a082c23587d3115e0804408810b04920174253804d1fa200d403e8cdd1866017407844a780ba10f423587d3115e18842328a6b00fe00e4566807d01e3224c078410b84160924481810a8493082c31082011022129a105c20b0f6a0802105c2491a3a092410081771022027421e905f041611a402e930104d600d4769807d1a1222bc45c87d315ae340a234cb3f1f162ce2105c469040205dc82f82490416332c76a88af0fa6119466e8ce9223a2974676420b88d208040bb905f049200d4105948d1861082e04c805d077a3374665887f04161b2a234c2010492204459d424984021ed41248201102211a42c193011bd1160e2d18b9088d3119410088110492176c1f0841302ee417c13d8469049208040bb84651022176c1f084130bb6417c13d942d129a25dc0a58b5a898b2c9c9a08b2c895324645b3446984d625da124c2010f6a08040bb82490783417c704424988ca09245338249013608044088de90086168c6cc826307821d1463a43c180ba0ef410586cb18e9092610082491fa200c44088d91291a2db2124c201102209246288903165109261248201102202741e0887f1b350f061e08deb0b222d9a124c201102202743228249165215a46334249917209245ac8d8b08d2160a124c041087a0f046f2824916cd0f06031809b077a189c1e0424984c652f2085c03500ba033404d843d077a042a100c48b1c05042e40a94170fa21f3c3e99119001e1ef4457913900f6042c2b6824901360ef410087250fbe20042e0860905a640c426284a88ad7298c6f0448b891616ec2b5448b8166122a2b5c48b14c6028c1f0819119c602cc2b58de11fbe381a2b5c8970ad523f60ba8bd6912f10f40a684c1197e382423587d10efa381c2d28dd315821b747f8456b8412033404d843d077a2d9c6f4805d006a205444b87d12406446446d800f04c215ac309c72510021702245c8fd091616ee2ed849388ca19c2245c8fd14c6124c6f0848b19a6011c40a87d10eee020c132800b0ce6011c56c8cda8917364440a87d1029a0ef421e80cd008e18843eb87290eee020c3be82651606122c0238ad91ba5124ea0c8ae309262cea005c04102ca0a0c168800b1605124ea0c8b59102a1f440a683bd087a0334027862128321f5c394877701061df41328b03160a122e6a0854f2652121c2458493170215f49b985e50b76184a582cad916c92c0e14182d11a912b8e2ed827b28322d7423285db07c2104c132897695b305d4a084acd9862240c59248fd99c6028c1f0819114c623f44428de0954f240c59648fd81460f840c88a631bc223f46c8804f197e3bc4140814d019a2db46e982631daa0b44433873089df059436e8b15084613ba305c60b29e529ae59f8903199d221665f92988ecb22148f84673808e4a941c6c1810161066e8618bf522b646ac1c6824b01e6066c33987648c4f082c40a4469819a00e43e28469032e476c07086268f8b018c3e24a639c0610f4a744a578a8e1ffa521c8dd16e123b67d185490fae11ba2d1c3c7094f11942d18b3b00c621fc5bb88150f9e3b0c3de90c31f9a46ac0c48b71094e23b248ccb7326822d621e0cb2916b22cec43f8b7711722dc41e0819715c5211648c884516ce00d4a468d8a908b028c1f08191108a42d4a168b3b01da2d9248cc91919062cbc8578ed718b1246648c8d8b16ce1edc3308dea923310f44228b5909225372365c6cb27b52436132890d23c23752486cfa30fae2052314c54f0c51240614382831c6d109e4ed897704d6109a470c7d71f4609949178dce91b3350446c8d9d16ba0e9c13583b5151923668368265245e2de2436cc5521f22cb23f9cfa3245d1e8e87c8b6e8e6f0994917440b8c7a3c4a17dc43d0146)) (q (ReplayFast.packedGroup 6 0x1656232866e8b230c4c2c8904918cd16462c880b9104e31ba2c8d0490625160e6f0856d8172055494845698172455c70944ef804a03a411c44e3852e4f3a262cbb900a20f7c9ab91048963125c7cb44a9802a46d2253d15f0f7d128e30c8594892b185c9ab448b88fe12c2244c4890c1d11a6265843888cf3b0448e442f819a1f12213cca720963a542a08e9a87cf10f440a87cf1d861ef45fa915b054e2132189c0b91b220a1421e93f885f71a9424f42af850a4fe20eec285007a066e2a68f86817302e45f84193851a43920c8c4cd1c7503c61458dce817302e40788171299a06440cd80f1014611941f081dd0326176c33741dda16a31b20c8c0b901e205c4a6680b901e247fc0c880b901e2133423283e1055e42d446081dd06250abe0c8819b055e0bec262930119050bee310864511f215a459742af833632942348c588403181c7d2419b817203c40b884cd27ea062409b80152171064605c946f01e102e6701819101720bd46a0419183360644a0082008337064410080b91a82122c17a843d0eba48946e740b98172509424540b9833602e40c8820101660bec6f4419b81720644100843d091605a482f94e91bd102e60c880a307c202e40cd82ae8173064405c819b887a4d2c0cd400f81b2003a0cdd41916cd02e60c8848b216a02e421e846b0fa21ecc7d48c66817342d421e8063224a02e4a7494d48173018c892811f038a19140318099087a0ef415482a708d61f443e787d30f663b0c3de88af1f5202e48ad91ab16ce03cc01a819b22ea119ca2e4191832209241004191832208047ef8621092506460c888150fa21df46a0888d0c520804245922512122d920c8c20111fa064424590b502d24adc1409419165220543e787bd0fa2223490b8b6502ca1b741aa862d16ee1f6c5b843c1850e0f9a1aac4bd0a8240fc8f8419181e2028c1f08191216a31b41aa820101e2028c1f0819102d20f021aac0f101460f840c88169256e0a0410088fd06a90f6660d813886ab0d546e9420184020f6463784951de60a04078906102de42d46a0842f084e0f64486449587b2109c3d1842f840203c405183e1032242d41ec8c6e884f36ec1ecc3d9040203c421e8427092a128ca128d4121fa10bc3e887b325ae011c72b819911c1128e24a85db01e210f423283e1082609ec25190b51a8243f43e887d70fa61ecc7d188af25ae23640b7815904ca28a2251c495087a3e2c436449581e210f424a94251a8243f43e887b31f52362a24ac0f1092a42d46a0890928422d7224acc5526022c9a213c0f101460f840c89425084e03c405183e1032242d41ec820108d212544228c8916663ea45dd8ed4892b322c857862488d3449c553442781e2028c1f08191216a0f64100843d29d231521ecc469084e03c421e83d9284a350487e87d71f463bcc140848d84ca4c4a1ecc46907b2109c078843d091a350487e87d70fa63e8c457906d16ea013c0cc8265245e2d92246c469084e080407890b521f22ca2234c43d01e2080421384691a8243f43e8877d0a9e013c232848d092a31448568ef320c204fc25185db07c2157c31e83df090e520c7b585d114d2372a251c5db1595125662c8ef320c221dc990448d81e211a44788d4088d342d4a129419164d0f6621383d9085f161c40a87d1111a0a1c6ec43d98c4203c430680f107b222446a0442781e2028c1f0819107b305a467d420181460f842138d41032210bc234820107b202dc4759341116639821ecc0a307c2109c0c8842f08d2350410083d900c603c49a08e5f117652bc72d43d987c2109c6a080a3032210bc234820101e2371c24688bb1b89080621e90fd0f9e3b0c3e887b300c6446c05b8201092a4b5c1ec4495a84236ba100c43d21fa1f443d98063295e03c424a92d7040222ec6f24495887a43f43e887b300c652bc078890f11763ea46d5446987c2109c6a080a3032210bc23484a31c221254031911b283220541328bb10fae507c7d1922f1c7d128e234842f01e2123470888bb1c191256234842f01460f84213819101e2371c2468dc5117622cc6e4448d884e52cc6a04469885e109c6a0806301e210f487e94af07c2350405181910fae11a47d1848d00c6446c0278265245e38740cc8dda891b0f8405181910fae11a47d1804f1a820994917890511760664719446980c6446c6cd8d9911763652217c0a307c2109c0c886210b75109e217842688cf09a4305442f92063642213c0f1284a2db21aac43d08d61f444468063112613ba0cdcec30f7a066a100c8150fa21ecc6cc92d71bd1049e3da8d40821715b430940f184020d54217923d19e2049c078810b087a11ac6a0934d06aa109c23385db0fae3e8c310846517d20a942348c37226a19aa234c10b087a11ac3eb8fa301e2350414593590402049c3e8888d269a0d5421387cf0f7a027403188b3295e456c68c85df0c56181ca218cec88cf119c6a0442f8402042c48a8126884f0f840518193168a3f7c68d4355821603c46a08127087a11ac3e78ec30fae3e8c3e8873b111a0804841945706aa245491e8dd31a824d342138be9054a31b489a84a2884f48f42ed846507c2433c2be8b65051618ac3038a4316510d561f08d410146064c91e88e91fbe38d45f482a5194621ac74b424582f64182093c201024e48f42138cdb024e1194122949919b9) (q (ReplayFast.packedGroup 6 0x31646518f1d1e4d1f6e02287da902b1f7c400c62919051ff63ef8bc28fcf1f7c0418c468fbf1e8c41b87df0fce380c9e2927f0fa21ecc9f68be48fcf1f7c3148e510886302c3f38da68f77398c3dd8d228fcf00f488b46298f4620dc31447df810635023bcc83700d64a041ff85c500ea11e43bc47dba5ba3c9a3ddc4c5256516562a785948e4b011c0cc456d9b1a15a61418dd08107020c0238ef10502418409f8ad91022509404e86150f4620dc50e8725097615b47178db71d0215a46fe456d8ada36ec6d0888318b115b62b687bb193e1b5474847bb8f7631ec0768c368f77110c7c58e068adb15b46f146d1990e16ec63b456d9c4215a472a42f98ada136423f896683bb3314073888882cf3a240b38e8a810737dc04187a3106e1b440ee8ca31906411c62c41dd9786020e3d181dd106e1b443dd808305f21f2e30a86eb007e110c9cf92c525950be67c68da71ca60a1417c40838106302a3ddc7a3106e1b446f0808324c24e7a041cc21088611ac3e887b301050be601e85471f0d07763688bf103ba327c4138c8283bb2fc43d187bb106e077474886d51b75077617c81dd1b7d1f16221803f0b124b2a17cc4431f160be23ddc6d11bc11eae2218547118e43ea3d1c5911bdd1b562218f8a8da3414436a87a307fe01ac22d92811f7a15cc2e2807527ee125c82d87791f1a511436f86150caa1b4447d8323107249323d1c6d50b2237b460887ab1f1a1e8c6c647ab80964144a3f8c110f56315c6cf803b05124e723d5c03d050a029c3a08fa30f4622e42ab829d1196233438f94751ce51e8e01e82850c4a029c0ad87d108da151c73846d58e4a1b523bfc0750ef33cbca56827905d612ca392d2b325020ffc03585c50b2e1c8e1dc87068dab1b54390c5911cd91b562c88d8d18223f9415746cb8b222fba314c3ff1d92330403a8ecc8c4f06143c788428c4b10fc2218c928c27150c307c4bd22810e7e1cf82b28b4f0b8c35285a7235906460b681908c1b1b6c81f87fc849b093413c460b852e4b9a2f3c6c11e89170626688c08b7705941d486db20061eac35b421b9dc2086a2d2c5a51bf516d643387808b4b414c68745a3835e1fd20ecc3ab0aa207621e1c6151e2a0f0c3214595832a47e22c8c00f1bed160e13d896c8ad74b8c2b5457f9bf637e46ef90b71a7d15e686391b680d30bc4174806901ae1b0a2b6c4d90af2120c017456ba97e136433d85b481074b5c5f2400b81061ddc005456984ca059442883a9200a1ada26fc6c1105a1bc2262c0a1215210e2258c3a91c5d124e20989768913169c32082e307cf0f9c4c1443d84f636fc7448ba104c61b6c4c143e792e20cec4b943bf8af200bc189c48301ad090ea558b6a83ff162404a410b98b20a0c63d40d98506363a05cc8c111ae532204ac0390f760f3202ed4d717c5003e02e83bf001e0c4a02ec0d915960efc04a810b0625003e2d280b907ce00cc02e8313077e014404b843d077a090c3f3846b21ca097c3e887d3050208f445781ff001d042e2328b4281b3191405c83e70fce02e41f38033282e017404b8313041210f41de824308d6446413087cf0fa622bc03d80d902161c8a007c00f00f50efe6f083bf092612242588063112602e401f8313041210f440a913725c21f3c3468ec30f7a2fd48ad824b03263f9a258c4b10b75122605c8095087a12c401f846503261222258c56b0172025444e929102c22d9224aca2f0a6d124e04a8b88891301fc59a43e7812a2db21dfc0b9087a4bf423540958172025421e803b0325025604a8e0881cb137c244409581ca414404a86450b2903960728de1017200ec21e889d24c24392181d02d0871039607280b905ff058c70140e5817200ec052815b0fa2447404ac0951c120bfc70580e507ce185405c830302c2374a181c31300c616ac05c843d06061b7c18984c50b720efa1f3c0e506263e5c1dc83e70172058c98243e78c2a0c4c7cb85ab017210f4782830281cb185418985ab00920a5c2718f15102a1f3c76190c303120c4c7cb80b9093e11ec23e80e5027e04dc92b42ff887a0c4c05c82ff0b56124c24a83e70076439224ac4b1177216ac93d4493862618542718493209202e4072816118f5124e2328d41076a0eac43088b90aca154c4e442ff85fe41442ca4427a8e63c1a1e1c6c10de10c0e321828120990bfe18980b9102a1f440ad93c7209202e440a87d102b644ec64f40e5a37e02e206eca59148d02566f08e0901ba025405c889d0cc20f9c87340dd9bc2025406e84650786025407280dd8bb60372072c09501ca02e421e82ff0ad2350418183e78512376a181c4271f110bfe189859f04ea02e421e829705fe2bfc2b68d410b4609d42328eed2096043c0428bcb0aba3e244bd82c11391039618988e31a82412463640959bc20254072849301ba02e444d86e50da6018c189843d102a4c0c8c592e1077e1f443eb82bd0afa16e42ee87cb092a1c843cc853f2729039604a892101722274189843d26064a4414480e51a82526c6ed40e582aa02e204ac095017220543e8815b2276378a04ac583012a037605c803f062608241f340958172025401f8063012e0c4c104843d077a53b440a93032962462c97083bf0fae1f3c15d82bd0552092c2bf85dd1d86430c07980e101ba039439183031855160e2c18d410b2216522d1c827195d) (ReplayFast.packedGroup 6 0x9ec26984bb05021d9436585890ed23eec751854714591eee9028caa8f5705947d492cf18fd1dfe0ac854d1aaa2a0c1a28a8e8ef30a0c63e420f936e25ec10789f08ed315348a04765825620c2365d4ab21a517061d191228b2b3fcc82d432f9312262c197898c8af74fdc687451f955a1c445574329865e0cd44b894031305048e20c8976802f37dc2c880171b62005c5f28661002e01145af80171b7e048c22d80450c2a09ec194851f0af616543bc88b92956212a2cac2811b7e10fc23587d102b6313c09f82890ed24f3ca559237109625dc7fb8c548af700cc9ce8c588a3f00cc9fb809f118222e42ca82810a3e1bac7628d8a86530114091801704f636fc9fb83290af60a042e086eb0f96475440087d10ffa2b5c7c68c5c8b830a243b4457b80661d94872843f2956317442588b8865300cc30a809f11720ca42ca8281279e15f42bd92ca8b2b00cc872857b887e3652194c8b900664fdc194851f8a3e10fc2a3925715c9147e1448e32865300cc7e590e50e8210fc7d194ab10a238ca02ec591008a2e5200bc0450b22005c02e8b9484170ea42a38fc880bb017400b851e80bb198400b804500ba2cbc142943880bb048c9fb8017008a027c46088b909760abc5a38bb31f720a9461681891ed9005e10586cb0cc2005c194820b006e2fdc1338ad70fa622bc2ca40178b82082c3bf812311821324265809f08b61854140805d214e3b1452284f70b9a0f7c00b857a8eff0ca4a558ad70e6f1f5c7d1932d058d1706194843f0416048ca558f8b006e18542e08281050630149e785471d51170621f80370a8e2b5c89b87ff0fa21f4c0038777115e084c07180808653082c091804504f652ac42588b9183d082e33082af0416048c022859104f60ca42e08267109622e491b8c928b831cdc64a43298b22027c46085c1117212ec6868e7d20aa3ee47fe8739054a015475f8fdb17c1082e157866102460114105827b0efe099c42588b9050a3eac194477f8efe098c425477f91723a5a3bdc41910c9082e10582af887e0aba194c03721c9082e14281230cc2027c45c94ab008a09ec9fb80371f961dfc7fd874102b615f40038fa30ef61f44109846f0a7e082c9aa8d771a3250c40bc82cd02924a3c38f8a328417048c022866104f6027c45c93f71c662304265829d065229d4105833914491e9607182128eff3fe47fd4485898e1a0c25585c5090a125c20c4779a46e3172091c1231b211da691b8c528ecb00cc9ce41239c062fc42a681228e6f098c14280571ff51c9629883f88c53195c1fc460d8a9a1ffa2cad1751779147e0228b1c843716447384123a93a4152022c04502461e8a0a1d0410189048e41b806508c6027c7ee8f0720b61394344913107f101160228df68107086c66240458f4620dc0418143013a011c091851f0b2a4fdca3488b90c1a31cc0228c5d1862314c21f87a4808b01142c48f2704ca4bfc3dc87f31c65183661e8c4d12d6312a2cac51f0f4620dc65180830246147c6238577292e31622bbc54f193d147e3d18143013a011c41b80830a3e4fdca3488b9037615dc3068d370b2a027445c88371d2d165645c854907560ed42ca460d8aee020c3d1851f27ee050c04e88b90376011ca34844302463e2c1d583b50aa616540c6819519a916562b28a708a3f1e8c41b85770a3e165474894bb1a3516563d188370a3e1654707451f8aee110c091851f1f1636ec2218f8b2976334a28fc5770886048c3d186150286027450e804708b601ac041872511763e2c23587cf1d861f1c2ca8dc50a92147a2cac5770886050c3d18615013a287425d8725117611ac3e7854f0b2a38cc0af860c8b2b15dc2a787c71d86050c45d87250f46185404e8a1d008e116c03580830a3f157c28f45778f4620dc0418d790886048c0418f8b1a5d048e3d1814302461d9464141238f4618540a1809d143a011c41b80830aee4fdca3488b90ae634ec0918d051c4a398c69b81450a92231c3b493308247185404e8a1d0ae622e4023946927ee110c25d8595031a4fcc3e887cf0e763b0c87f8005024605146e745959a0623b42ca457782861e8c41b80830eca18a42bb8e5d0a9e1cdc41f8d048e6f153c41b845b0c2a047c39288bb0f7638940ca815f203a1db43ea927e8aef020c3d181430c521d942bb87250e6d15de04187a3028618a43b285770e6f33fca5d8e508b2b333c39b8cee8aef050c45d80830f4618a43b287790fb21dc42bb8da91b5616546ce45778286020c3d186290c2a027450e804708b601ac2bb4779a4fe46cc72d45779176157c97c846f0fae1f3c7d18ec30f8e147c39b8e328a3f110c25d809d0c2a06548c2851f054a1be432f83ab076a29c409885768ecb027402387c50efd18a604e80470fbe011c3b29411027e18a466187790f56358a3b2c09d008e1d943efcd5f0f8b0ffc98847658c52330c3bf8d6114421d946b1477f8c2a027450e883700d64a041ff847b0efe1712314c615013a287469d90a92565050e3d1883701061f7c9fb81430f8a18a43fe8ca3100320048238c3090034e2c8de47fd807e30f481e8c4c8f8b050c40046299786050e3d187df27ee20dc041862917e2381c22187c50ffa050c66947fd8f8a349a0a1c18d028644f42a991a68c5318a46f047e7850a3e1a3efc7a3106e1f7c40a87e70ffa31bc01f91110e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f443be88e51091085e10b8e7b1c8e525c2a982f6842f0bdc10b8f930fa622bc086940e842f1d64725419d8dce1a0a03ec19d008a2e8c022801700ba1984108819d254a00c403e8329171101f603e8b8e833b01741088661033908461088016833b067474882171bc600dc79b8c9e842f005c02e829b02a606740228fbb1d22185404e845f0872133c25f942d20fa16e42e686830dce4bac2be85e510061ca43d987d725aa1a8c237419d806e005c30a809d02a6117c21c84bb1176017414d819d05f2099c9028385186a15343ff935f029a001c3e887d30efa1ddc45784eb09da503c36980e325d615f410b4385806e0ca62c4876485f30be464480570c190be67d482139e3a1f4c9af419d808a005c0a98615013a117c1a4843882a7011400b805d02a62eb4330819d175e525c1088b8a833b011400b805d02a60674108c04f254906763308bad0422084ca16819c842747c43e8877d04264c745c742138fb62d9a108cbb3292e2e320a9c01700ba16440a982111cf2084c56b87d3115e503c08682f7a85a3502108c66102a6005c02e85910422013c56c81991a8237cc3af8cde8423054c00b805d008a104c13d8263285a158c2a68a9882a7005c02e829b1e26005c02e8661008a054c7dd942d04221a8c6b082b108dd0846108843f1f1611ac1588d8084233a8c6bf8553292d054e00b805d285a005c02e8661008a158c2a6809d20b6185413d8153295608442b5816f1a7605645164211853629ec3218aa904222a0c16e8a8f075634ea172d355056304348dd4153806e01f62a6934680bb01f402e807d0b2237c4330859100fa054c01b82b104c60a0c3fc42b198f24eb471642138cc239ea0a9c59100fa01145b4801702a6013c109807d013a011420b9310842701f4022859116d2084c00b807d008a164415888c10cc23744231826310ea027413d8cfb1e2625cc2448329170225d423d925f09b21b041f342b18426164403e80170ada42d46a0826305620e9c1728e790a923f22172d0b51a820e9c2a78fc88563005c85a8d4108c6164430a8e2b1c6613145c0848702b2286a109c59100fa01145b4815380fa0114330827b04c6124a03ec01705ca01f402281530cc2027422d90c916de027402783c305022dec17b8ba682a7011400b82e50426198403e82b11176027482d84bb16de0a0c0a982f784ca1fe20a9cb331692054c4414213808a005c04e905b05ca22ec038866104f6470c26784bf08b6185417b804f21924c445c082f90d06084c34b86a5022a0fe41da83190b9d0be604e905b00e21b4217bc045002e0b9404e905b0cc21064a1a91b885cb0114330827b00fa2dcc1328bad0aba25ea158cb2b16f21b545bf420d80e2027482d845b2772031c17583be833b2d4c5a78b570fb62d5203ec017013a416c10682b105f2133c22d80450c2a1da4027949121924c441c6827b17020f0c24f94830d2e084c4b382072956259c31f8281038a027482d8875099e00dc22d8615033a147c159807d0a6e197c08083ed01ae46da03ec28108b619541fc805500fa1cd47d182cd13061c6c4c0421388b60fac1f4852b01fe15e432f419d8a1e00dc04e905b08b614fc292852108de1f443e98777115e01f40409175000e015402c805b04260fe417b86571f920e141728767033a29bc38d8a6c8ed30114330827b2956048a28fc1af0e0214da270c3b5130625d438e897a85f3011400b82f9292252ac106809d08b6416c26f827b10ea15745e58aad1516138426c867727c60b8c31e8a8314f60d3c6e944e18cf60b8c541833b1ba5106e28f8a8e85f30ac41068017013a416c22d866109be15ac97594ab050200dc20d90d3240a162463942b1808a005c04e905b041a01c4330827b08b61854270804f05f2470c15890c9099e2e0424f81150d4a1a5c1da83190b9e0fe41ad852b01fe096432f45cf8562116c2e7865710ad1b46a1a868885f3005c270804f00e2083404e905b05f2102c9f142f988b60be2365cfad0a822a8a270c0450cc22c1c32b907c869341f432b8c2d0a5a498a193c07108b62c1c418865726150836022866104f6005c04e905b09aa134c1068f13041f18f45c08bcb0aba127c352820e841b198400b809d20b6134c022820d069213841938c851cb6015c52b44e1806e13843658fbb240a1de2365c0370eca16243d544e1806e1b2c2c484e1006e098c90287f918fd0d2613d84d3069252ac3e581690836289419382831c450c9e3b483270da11da671285bb1cc5106e1408de71bc60c9c3fc8c768693134c01b834908363eec9028cab12d632a220dc0370eca15f497586d30922106c8bd47658a9a4bb21a4c27b006e0a0431f86cb0b120d24270cfbb0f750d2601b82631306481436d8c7e841b0114330827b002e027482d84d709a600dc30a90b50f961d943b48563076a09ec01b84e10c7e3d141068fbb0faa1f142c48a9115520d246a9420d8a9a4bb455f8589041a1dfa270c13f076a190c14086cb0b12098c3ea877f29de13823eace3d02ae36023e5c563076a52ac3519505151d1d9600b90b5013a416c26980370eca1da62be92ed2596154c2a6843f1afd1d9600b809d20b6134c85a8563076a0114330827b09ae12ec3b292eb1e8a1da47dd87c50f9616245488a8515520d0c6a947cb850638f23e2c563157e29cc1688d528ecb) (ReplayFast.packedGroup 6 0x5e00b8abb067e2ba419b8aee808b151c2a68c2720ca396a00bc3a506622aea005c05d0e42198400b800b013a416c26586152592011414d817b0dd64f3c041832b01060b9c1c88f390701020e1bf837d060a3ce2022c05d008a2dac0058615259201747178121010602bc02e80170016027445c80ad0af502be00b805d1c5e0114005824304f6027482d84c90996185496487b5214e21d45c084b1076a4dc424c82e31501020e02e8045002e002c30a92c9013a22e482d808310ea363c06c80ae8243052c67040d9848609ec20c803719c22a240908c6b1bf6113455e40af99c202b663584c31bf5020e00b809d20b6185400592c910ea01747178045048609ec04180d914ea02b41998339068229dc53982dd14f902b6512817709620ed453b4083802e027482d861500164b2443a805d1c5e0114121827b0106005c005861525920174022824304f61064038809d00ea47a48dc8a29040e03fc056802e8107106422d809d0c2a47a45448a4506822a82005c661001501f62c480828017011402e8b9b001601f402e80171b72027482d84bb285a34b40ac85511b0608446d2407d802e002c02e80af254a013c03e40af8016084400b805d001650b42bf8017013a0c9c82d407d806e31ac6ef8f371bf9002e02e8d8f015e01f402e80450486005c027803700ba38bc63591750e62002c6fc40af808a01f402e82431bbe31ac02b81ff1bf901f603e81bd00ba0114121827b015e470c0cc40af802e013c106805d0abe02ba0dec017013a416c03e805d1c5e0114121827b08b606f48e1856b12fa377c2c484df087906f602e807d008a090c13d8199830207bc25883b5144d01f6022827b00fa005c789809d20b61354269820e80fb017403e80450486377c01b8c6b22ea1cc43d98fa91bf101f600b809d20b6135426b84d300ba0114121827b216a01f4a358c29015f12c41da8bcb151d01f685a84d30afd0176330859100fa363403e801700ba1644057861505364f3c2be8ac5009e00c4a168d410aa64bb46ee40af80fa01142c88b690b2201f400b809d00ba22e40578625008a37d41338f8b1be606f42c88e1f0506082a057c0450b22005c02e807d015e10fc0cc8f8b10f637720ccc59100fa37d2057c01700ba01f404e88b9043501f6330801700ba1854964809d117201f4057829b158a4f3c018804f0afa50b40cc843f2596333c3af8d2a833336ac699855325d902be022807d16b2005c04e861500ba4b2402280af00fa09ec45c94ab033207dc21f8213199e31548c791a4842752ac1df41f79b56111462e40af80fa01145ac807d002e027402e88b92956365421f8615259201c422d846b0fae1f647d18771015e3c1ca4a919c815f36246658d270a8e4ce203ec045002e017403e81f70c2a0a6c562804f013a4b2445c942d042602bc6f28b3f0ebe2d3a109cbb316921d7c5ab41f7802e027402e804500fa09ec45c8b6516e609940cc8265050602bc1058b8c815f3e2c21f8b7080fb005c02e826f008a09ec03e80af04ce005c04e861500ba4b2401b88b90332084c10b8dcf03ee45d43978cdd21d637920fbc20b190d066600b809d20b6185402e845b0992132c45c804f214e0f7c24c92e9204a13dc3cc84e10b9a512400f86891d56139425984a503ee0bac9b4865e815f005c04e861500ba4b2403e80371172098c6398ce91066385203ec017013a416c02e8071008a09ec26484cb117206643da804f214e0f7c2b29371093213dc94783b5015e1e641408689094a01f41338a9280fb098c03e42178506373a109c267006e162486992cb087e0a0c7194199808a09ec131812280fb38546a3854905f1017600b859100ba01f41098db30a9a0a6c04e861526be1f443be873b0f663ea46d1804f10922b640cc90c91a8233448418db48427198400b807d00ba0114172821316c22c9c22192a5009e53a45ae421385ca01746df801700fa01149528031009e084ca54920518b5084e1098fa9042d0b9602e804516be005c03e942d00ba01141c294a905ca34c21c2c01700ba01f46df809d20b60a6c02286150a9a11bc1c287d7097e0844267872920fa16e42e694ab0bca1a0c2be838d8dce190a1c2c01700fa50b42b1804504f652ac2a6897a80fb164402e807d1b190ca6367832480fb198402e804516b201746c9805d1b7e0ca400b807d071a52ac04e905b099e12fc22d8385042e0efe01c920518a10e3614094ab0ff236221a4c03927590ca602e804516b201f400b809d20b6470c26784bf08b601741948349070b027402790a707850d2603e8017013a416c02283488653364c14094ab06521fe469443298a9e0be61d58fc880fb01f402e804516b101f633082f9002e3c4c02e8d93002e0ca4022827b05020be402e94ab00fa0a0404e905b215218fc5c0928f179615747e48aad0e362aaa03ec07d23e236f203ec7d70f9e3e8c7618d9500fa4694665432980ba005c17c804f041a0e14a558328870b15042a78d32841b42d4106432985021cdc23742f980ba364c02e8d8b00724d1c2a08dbc85ef1cdc235421798aa054e01a93ac80fb314ca55885080bb005c04e80450b2218540a9845f117612fc21c84cf0cc201f402e8b97168215343d693831709017603e801700ba0a6c0a9866108be164430a8217009e2b646a08df10a9e027421c84cf1f26)) (q (ReplayFast.packedGroup 6 0x4dc1c281f30672157209ac00b291e16a409981850c7618f422d83b5026a24440df8137811204dc90541bf8016012411c8025042104d61da806b0092022c1168567026a06fa111cf0900d617ec045421380d60124017885f20b506fe0df81e705f108460f383a2841f002c05785a9291e18f431d8133030a1e3c107858f1e3625144ac89570cb60d02107c78f015e18ec31e894b12860b0419f85fb128107de427884b0576214a0f2c4ad020d059e42e8859067621f209ac135069a26e41a98988826b251c4a1834f12b104ce050859482630ecc0f9412d81123aac2d940f588b60314a20820e815f02bc035800b0092131409a830b026620ec07a812d030a04c410f802f01a204a40b383a31eee27bc1e1416788b61954380936e8263002c0578049026a131407a812d030e01ac099883b06163ec404581eb03be07b420b412d80d604cc16f867b10760c2c262804908b604b410f802f0262035c07f82ef07f20ecc09bc655074504c610f806b026620ec975830b098a034409883a30bda0e5409c413186660f62096c06b026620ec9758965061601240459001025a1e3c275833e825b1bdc96d813681eb002c03581330092185411382230032416c04588d30d2a03d4098812d115a4b7c08b4135898a02bc005861502ce08ec7888135027e06142e586d320b622b4097855d17960d544ca89bd066e26da09ac00b00920904014823b04e213142e581e703ca0ecc1ae8395026a1e3c4a1894712920cdc6e941e583ee22ec0f241f78aba2f2ca264167898a02bc035800b1f62523c31f905b02ce061c0c292f31fe6127435986a682cf02bc26281e720b618fc035800b1f62523c0b3822909063c441d1868f05de127410880d683cf01ac22d8655094a0fe20b3c63f001602bc024806b1f62523c045823f004a1274785905b04261a9c3c7887508de28bc2ae825c826701241388309011502be0b384c508b61b047a2905b0c7e1b4c0578f1b0c2a04cc09f8185025e22b41978354826702bc8e484c502ce416c31f800b08b61b047a2912d057a3c4478d813303cb1e3c0ccc94b12ae1c544ad4133815e3c6c0b3863f098a116c3608f452392416c005912d057a1bc433d8f110c2a22b4099819903e63c8c7558966833328dc2b18a4a826704cc1978e2f0aba07da0b3c167030a02bc78891c91e36131422d8615115a06620b3c0af1e223c6c26283a31836059c3c7833e82cf3c448e48f1b08b6059c897819988620e8a0b3c00b0c2a190c8e48f1b08b6416c09888a504a2246c1d140af898a116c0058493015e3c2c25881670ec207945298c9905de0e5c1c8808508de12a409a4167815e3c2c30a864302ce0614050905b025e1854456800b050202bc22d849303be20c40f6813f033249dc7cb82dd077e079c38f871913a1079e4de89c9066a27da0ccc45b20f60834109865524b9059e057800b08b6124c0b392eb04764004185833f0f1e04dc09d81e7183608320b3c0af02ce1e3c785833e82cf002c22d84930c2a22b496f80a120b6002c057845b0926068c0998131114a059c18490770031059e005845b092602bc0f38f0b09bd02be0058199015e18fc88640af83320e94005845b09261854244813f030a07847bb80a1106213dc14084e120b622b418592270d2e04bc7cb82dd284e0fac0b380af156a2e7c2a18b9c85bb3a0c16e44f7a5d608ec80085ed027913860cc8489030a02847bb861520b622b48f783c289130664005845b092613840fa84890c4e416c2918f1708dd13ae185830507660e5c23744898912134c2ae44e18016116c249839503d20ecc1828311047641ec7a8905b02660af426fc46f034a130c5e5942689873a0c043425d92a225244a3825d1d0511be3c790808333002c22d8493098606640fd81850c2a11ba16ec2dd1c5d06660cc8184898b028431344c38016116c24981fd03e6130c3c781a50ab9130e421905b0a4a1572249c3b5146e061c4a5894110860eac24984b112b20d1c4a3830b0e36255a258c63f0bce08ea249cb4d04d63552244c137027217b4254446f915a1572197c207065d0d567178e3306aa375221ec013004a08f221bc46f1c5d105e24e81850016084c09692eb200204f460d89ef08272f2c10d412d8142185400c812d1439084e050948f04250fb607f802e87d715342a38c2719524e7c72d43e79e363d7a1e1cbcb010d0efe4df8a07066a273a1d1d2cd0c8e513c4e7438583ea4e840fe437d83e60c9c2f682e50d050d2650489690a3227b21a1c98314c226021a0c70d12b50cfe4ab89590e36252a199c06b06650ce646181af03520b9417986830956259a199c45b0caa3bf41fc4331874610c2193c45b0956133c1fc86550a790be67178a5504350b96268935085bb11bc3e8815b0152301458c8bfd06922efa15ec45b0caa10dc1fc426788b61954392421b95fa4e3c586871115f1084e82d82118d4e3fca107c45b160e031c32b8f98841b4eec966420b9392269c15e899483df07bc7174207840e0cdc8d7420793620d0c4dd41ff83fe2bac57841ff83fe0d1c19d8aec83ff2b8419a8ae683ef38cc2a3944c83df38cc2a389d882cf30640b38e4e837b26cc4e08335068e26c20ccc0a10256416a090c2f3083201d206cca3f147628e438d8a3c815f30542a18c16815b3fcc09b4083861e022a02ec0250471) (ReplayFast.packedGroup 6 0x188432280ad267e034406ec3f90cae082a068c06b0092082407d8103011a0fa467989f313ea27c44d3824b0bba1a147f340ad8172002c0578083005208842b1804500920a5c4b2845b00d6523c305823b20020bcc16c941f011603dc07d83f902660dcc05682508173002c0578297010601ca014c00b008a01240578297010625940358fb1291e185405c849d00e60b7406e81391d820bcc06881a91ed200a41208f5706ca0df209cc45b0e0206bc096868309564f52096c6150dc20c8417240d180920a5c4b2948f0c2a3b0417981a91ed200a406982410d0607cc370830a8173002c05780450106012414b8965291e02e406883ad1d824cfc2ae8139048204b4014816b033e47f405686e725d504e6024821f06ca03a408081f4825b034405c800b008a020c05782971f62259413883ad093a3c5c7609243065a04b41b68ad3235104b60058049048200a422d896517961574035812d07f2119c32a81e115a627aa096c06b001625940248ec1011a2f2c2ae820907d206fa068c55d01a1037616c86e70d4d0346005948f015e011404180b901a22f2c06e40d1852e02840b5812d05b2087c7f980d1063e068c09c412d82d6012414b824107020ddc01486e7063e02b40cf933e81bb037405c800b015e0114096821b011207ec0fe83730425086e10f806b0092116c90585c501fe00bc32a8916825b02e400580450092116c03580af052e020ca478241004a086c044920b0b8a1204096421b8016011404180af052e41244b2839f0415084e199821a8267195410d40dd9e2202e60058045009201ac05782970106259405c83ad27e102e60058045010602bc0248bcb0aba0a5c11e802504763cf416c9243291e1854321813303ce0dcc56980dc8107116c022800b009202bc18c80830ace0cec116827104da02e41db8397072a0acc29c40b980160a5c30a80b9056618ec1338379069a0972041c319001601142d485630426489c110808304e2088c1db408380160c6411085a90426489c2b1808304470e5c19f42218d960af47438d6e8107002c022804904260c640358083076d084e00580af052e0c642b1804500d60124197822d044217ec11183350426008c92788610e3e21e219ac6e106420de2111c563179618ec0058297044209b41168379066e027c477822311950cbe057804506323bfc31d800b052e2f2c2b1832e8633002c02285a9015e0a5c18c86ad066a0d041d683390c2a0214159933f143a06a40118f6886730eb419c434180163ec41a0434d864247d21a0c61505662874011849d211247d437086ff11ed0cee14b8615056613bc50e4335801602bc2d4804506321ab419a855d00160124035833b04422f2c1a081e70046493a1a0cbcb067f18ec043433b875a002c19cc04900d60a5c042808a866b157400580af052e01145e585a906321ab431d8335045a0de4473821a866f416c3678212866b18ec00580af052e01145e585a906321ab4197c32f03ce086a197c8cb11de0b0445e43199dfe0b7613882d5075e044418c410f895e443a042c10f010a47dc7604121a6c2357a022c00b015e0a5ca478615008a048416e80730c861b9c3708335041e0cba19ac6830956133c4b38a1d04fa10f2197c61500160a5c32186e10dce523c16a8683225a133c1938a1d0a523d7a185c35f05c90b76022800b0b56106443282b320b50486022800b015e0a5ca4786150242190c37386e10d06099e22d84ab099e14d450e85330036099a090c00b015e011409082dd06160edc1ca82b30fe90c2e00580af008a048418582dd817222ec14b845b0c2a0ebc1868f7d056614e450e865b03ed0486022800b015e0a5c16e800b017216ac30a82b3143a0484427886105da1fd47b28f608617002c2d582b30b46048216ec00b0c2a0ba417380b904ba0ace267945484bb2874427886104470acc7b0420f861a182a090c45b20ee048429a82670a650486257812080e73cf4788823a808b157400580af05ba01cc00580af052e116c30a80450c861b841b38f25061608ea022c63b015e0974039845b008a01c41078f790285083e22d83af1f21011600580730b52489c12e8045041e088c82d91ef04a6296a185c30d026d09461298950841f011412e817e808b002c05780730b52489c12e845b075a0114111843114b6083c043422390de083c421404580e602bc1d783ad001616a491385ab0afa097422d8615027e0c2c2188087026e01141a1822304d60942185c89f10f901ce2ae807285f3272c4fe871513fd01ce12e807285bb0134952425d801602bc14b948f0c2a028482d84d509ae3fcc8fa838c80e7002c05782970c2a097432186e70dc2084416e905b09b211fc23d8f97083201ca16fcbd52776513438f8a0880e71714008912d00e62bfc16a91c91f3d0b760098025122e08f48e4912284bb18ec12e42bd8a96150c6b6425d801616ac20c89e113b21c744e14251970e2e7c3098b9c84473a2c6898c9b1742408c60c42119e7a1ac411d420f841e495c520420f8a9a151c7a18bd2837f27c44db89f513e617743c54137a3921e4413e8eb3049e197a057c00b016602ba09acce71c1a03b46f240af8016523c05785a9041e012403582230c7604cc0c2878f026a4bcc09b83b3072e420209bc00b0b5201ac09a92f305be523c09981850c7618f422d8615037e))) (q (q (ReplayFast.packedGroup 6 0x113c7f68ef71db6192c5e290bb24821924123918700be0e3c3b9419f8dea16dc2d683de833b4acc0449280832f00e49654167807e0d420a7c03f0fd104eea6087030d9210e2069c7d70f9e20743e380d28273003c6ee4137851e3bd4326412d851204b2099c00b1c1504b61c49196821f00f43f340258d260094108410786520c8c050843882074a3c7cb40f5898e2f3a06ec36b0769036604e865108c6196c453901e81a7112c28d40d181324c5a061c68508e902e604f9370815b002c337408987a2512a042c0990f99020e972920c80e734d4620405d9b2e3592022d1c3035900a60f68092804b401c76882730475006631f884e801716440058dee80270bec254400b8cc200a400c88b90016004c36f86e50046131ca4786150d06422427e8266802700a400c88b90016004c43e805d24d6218438d8878802700a40058019002601ac9798feb1f1a0ecc044401988b6004c00580490052523c30a8019008a1b943758a45004a18ec31f89130481011600c804500bb004c0058029291e18541da829709c616a4a29879920b60094922887d10f23e043868880808b002c009804900d600a440880191f624fdc30a804520b6008c0398f4125e63c5c1d982ef072e0e540418a531eee022c99e80850502089c02e4085867a22ac71983490e1a21f2041c06b25e60ecc1cb8f171e82142428284c324be059a039c049052e138c0bc83ad0a16142404281e9011602343f88107267d011600c801300d6002c0248029291e185426584c90f3247d427186431e2e011452984f32322022a022c00b0052004c00c806b099613248fa8f170c2a138c97983b305de12cc1ca8643050247bc82488111f6222a404380731bf500660098083001600640128045009218ec31f8241047a0c1c41d40838032011400586150106190c14080ad044e002c935809d00263ec401493f711ee306c02ec16700b902be9328504815b006400580130106009402480e9047d020e00c800b0b521aac7aa4019808a116c009806b001600a49fb948f0c2a291450e81e70032020c0a182eb01e9020e04183a2803300a430a845b002601ac005948f148a287426584c923ea190c3cc804500924fdc82492f30d6602b411380190d2a022a056c02927ee002c30a864310ea0a0485880131f621a9c05684f3015d02b635384f909e603640ff807324ae304a041c4cb099247d43218875050242c47d88f0b251e3cf402e83a9010601cc0ff84f51419020e60985a5192d01ce2a38c1f19424e7c729405d9c5e38cc7418437087e1f440f8815b17fa2f340544045801600a4a47861509c61bac2d494530f323d5482d4013808a00a403988b90036009400980230016523c30a808300ba3d0417284850b5251b41da8feb0765017622d86151f1a0172022c02900e622e4005804517721dea022c045005201cc45c800b0106006c012802327ee523c30a848505ca0c8c8e4877b015a50fa044c8b90aae21bc430871d10f9020e01480731172006c011800b291e1b9436f848480e7002c01480730106116c30a805d811218541da84e30b520a5ca47879900ba416c52f81f681133de48e4830d1d6653e2041c07300524fdc005948f08b618540418a45180e211c43083ab187e330c0cb8d448107002c01493f7008a01cca478615010642c4044879910ea2ee42b2841903de06f4352937a81134fdc82d88c1180e218442383ab19862f7c591814f02fa210a041c00b27ee523c2d4879920b62304603884710fa21841d58b23068e0d2c42c8233109d0116014800b291e185427185ab0b520112039c08300e618fc01480891e2e002c05c867717723c9420c89e313c21c344ef40b981061854014800b09c6022478d8073291e1e644898f5120b5022604180730052022437280ac81130224173802901061acc0058073015a2ee420c80b8815f3a0ca6740898016020c039802927ee1854a47845b015e089c3c88f11011210d42648799138e29142598bb90d4e04dc20c84f32372070a057c00b010601cc014845b015a1b945dc8419015e1acc05cc9c313c21c6c4ef40af8cf60bac16b84b320f60fca056c00b0052523c3cc86ab0113416c43c88610e3618fc43e4073801600a430a84e3291e116c3218073148a004c012823d2392448c1f3405da91e0c143cc905b00260172041c00b0b5216ac014948f008b185420c88650f322872014c00b291e02bc14b804500d6020c01480ad0ace022410783b7072e0e5409689ef064e0672044c00b0ace116ca4780890e0204b405c8683095648ca05cc29705b21b9c1bc839b13dd02260058567017209c414b896508b601aca4782f3095e0d6c1f9808901861b9c3708683099e034c0f283330a65030e97592548173002c024829708b601aca47860b04760b64045811725b612bc24a810e815b00a400580af01060114196845b0c2a19142b18221015a083c06180b929ea3de41db946507060e441cb89bd0cbe27e435e831b0f3a20f437e88a907d2276205cc20f052e185411d90011e7a3d5c1ac836521624bac09d8f8104a627aa056c00b015e020c01482210ac60114024829708b601ac19680b9015a034406e820907d2247c927821f037d034601482210ac62762056c0ad05ce0bbc014804500d6002c024933a815b02e400580af010600a41108563008a0a5c4b2845b00d6) (ReplayFast.packedGroup 6 0x39613580e4815b3824056846500160cbc0598352865f04cc19e8465015a002c15b8133067e52ac13d832f12dd0cfe232800b056e0ff4636833f13450d4e7058c6d0f6e36421a8cc730556386a197c32f18d90cf6232800b273619ba197c44300ae3efc19742b380e2117404f93b9160e3c4c17582b30c5108060e982a12956160a056ce09040202b2162c92712f2038c4b842bb95be1412100c13307fa11940059144815b11940564197812e39620c9d22d18cd04ce04b8de081df48ec07f40e5806a1d12061c2832459025e5b68197012e0e4c0868d40812f065c04b813301860b140728227088611ac3e78ec3088a1f444468263259e476c2438e0b1c12364402680ef1c0a469467140ef84024b22072c19717e2110c01c80e521c9030e0cb92cf23b6121c01c83cd275a015c221800f02660aec0c991250b0211141c9846b054e0aa413487cf1d86311407782c52252086c612832301861dcc2df42c5867a065a15dc097001e0aec73a40c38b9227742fe80c2857700e40cb93ad012e3a7404b81330072065c75092cf23b60f3434693ad00ae110c2e48445072611ac13182610f9e3f9c76189dd232a31142fe82a901de030e0618a008513153c2a48ca8832f025c232861c8267025c32284650cd9018615591e50132003c22083bb223a224c99293b30fae0004030881d259644dc325858b0b0247ac23b86ba812f2db4113809701c1042e04e8459098e10e430b84a302ee155c1a8872a812f0a2404b8039088250bc0cb91370afa121c099810b0d722ef2085c2bb016604cca17810b223a1f4c45787d10eee00e42209137285e314413194930102001c3d242bb826650bc15d41338072110489b8487032e15f4144809702661ae45f84133851204cc05982c485ef4ccc0ea42c5a23a0b14140919d0fa622bc6c88263050602040868d38858b11046c8826305ed0aee04b8bbc851303841a98e0282672fc404bc0e1012e00e488e938d0fa20a0414491d50dd6374a072c443230211143e782bb2799025e04b80e188ca04ca04bc039088244749c68197226e1f443e9828502b622bc627809701c20b1204bc0971c061a341dd80e486b743b47754359813a118425181b325ee2934848901e864711941914355a08a050a1a9c0390882210219ec33d1c050d4625590b2869f013ca11939b04ed0d363d783fd0022006c0648d2103c90d2e0868d5e869310fc65043479d8a1422083c399020d0ace027891f096600bc23c82b286831394193d10b07f1051e3668146820f0c94366810683bb0ff45e3859325a602746ab81e5097e1c1a0e5c169034a454484b41478d9e10e2066c0cd008613040a381dd198a361c0e58f3285bb474415588130f0e2fa215ed14921890abe856867284cf0ffc03583f715864a02069c83704d902263d180d307fe2fac94082dd011104de141826505a216d4163405f80be099a069cdf701a60c8c09ac1ef044d034e09a8811055e2fb415787a301a62c1c15e82a51b163ee46f340d3855e319c15787a3026a0c9c1a094d508860d1c1a484051bd6362c06981371bca3e346e743499bd6362ca428de6868f1e8c15783270cda0d0600588371cae362c8748de6864f377c157c7a3026a0c9c157833590222fc2193c2bd06450bce23c8504855f36446368df720aa1d047d1832705e604d470582ab055e3e343268dd2864f19b4179c7a305bb20dc19142afa0aa056c3e882dd055e479c2a38ca085bb0a149cf42af855e32ca13fc28d079d04d609a8de083d73ac467f4135866a07ac0238df700fe002c9529061027e0bcc16e90b5209604d20f5c3350f460c9c005804720c23bc431f806b064610149cb92390be217fc0f581ed24160fdc22c827f08250cfe1558e0a864f31b46f083350f46011c19f81ef064d0cfe6fb8443067e010c9658e910b0a3a4a19fcdf7067b110ca74433b8922269219cc1c31b610cde0078e4681a3110c8f884bd01a21f3a19ac3351bc1034e2a380d2866b380c199c82717e10cbe1558bfa8653201c2108bf885e70bcc5834327a0c22f9c7784323815a19c202fc74100be1ce2190c1631fdd04b61d4812c81a7034c236431fa396331218dc1630dae331c1c5873f08464eaa18cc00f191d0c2e146939c85f70fcc90883ec83f337fc1ef416b82d607e2179c06b056e20c48ac81df049e022a172c4c119cd0b760078e6e826b04d4719854119b64e0c6e741359bc204d42a0860e85b3003c6fa42d7a4121744a4183de807b00f493c42bd80ca1014983414b819a052c8b740a9a1aa02a2159c225170109ce26e8a1b050252da136d2b307fe012c7eb878d085a15bc7de405f9f462074761805e84cf0a3487042478a92091a12ed12718ad094641b8ca6849709d4a2d40218c120082123c49b23cd039e80580e71f51090639c873f24b23b9c3119282847b01c422e915922164dbc6644233874e076a113c00f1bdd088e143922c844352ac5b9826516b1087e13285872915086e0078c108427426425b421180964b4ca41878c841f1b4c961420b821a2c3a0ffc53f1db907dea4e8c3883e3012c03583ff1d923cac2e241ef880a3b1a0f3cb151c6507961fe85c908b651f46ab41c3850e16341e241bf85564ae20d7c047080a19620d6c45d07fa01c41fa85c72736013c90d41a9850e13720d1c00f1ce1017e14686090556)) (q (ReplayFast.packedGroup 6 0x6548d987cf1d86461400780b70335068e00d8d9b106e36320cdc0790036535441b8ddc832f163410c8215218a0afc07181da82bf13340d64139805a010c00d8139032e20dc0af4197805a068a0afce9b038636f2021c0fb005a03c40218e0723661f443d9918c808738542c2846500fe010c9688c7080c3119400d808900f235040078e4923661f4439d815f00c204cc70f829520ba420c0b78cfc82bf119400d80891a8246cc3ec87710a92003c03c923d1c3e4ce48ff8cfc82a71ddc10f413980f2394a099c54f02bd048e2c681a8805b03c407d82f5005903ee23281230035033624880cc805b00b4701406180f20cda016c01b08ca01845f880f100fe00b47bf923d050203ec09c88370266328a09cc00f04b903ee04e88b100363dfc140860708860d6c07d8226805b1194078807f005a31b2099c09d1162181c0218f70805b03c404e88b10c0e006c2218227106e00b41ad8e06824f01e464140f180f23782030c133024e382c23280f100fe018463640f180f2006c47f8c8302a604e422c8079055603c40cd819681e348f4078415382a6091400d419b888201e400d819b0b72482c20293b11f8a177c6f3415388ca054c03f81a508b206fc63682ab23ca4af4304801b008e36fc202920b0b72066c8518281051648ec66641bf988e070c69741ad82e214220d2c00f034a4af462b41a5801e0ce20a9c0790036054c09c8459035e101490585b90782065c641819b88820aac0df881f103a1e1c3a787d7059242ec0e6846c832f01e46af4153803623fc03c83c102a6320c155844100f244749d88fc527661f5c2ef8fa317d238920a9c07900e60f146214127984a1194093807f00c22ef209cc079027104ce19a801a824f302c03cc22700f2119400d808903e1048e0448d4081ff119400d80891a8903ee41b8e06815b4a0495994ad0b36016a040c06523e611840db8f07205e4fec15a405b87fe012c040805b197a03ec17485d304cd016e03583f707e63c04216805a812f027c22e8197265d020690890db0b6501e60078def033a006a02dc2e91191016607f8cc880372db40568097001e006c091807900b23024725828d04d6504c91b8ef91ff610ec0cd8c8080b302b4099828d006630e439e815b115e1f44093826b156a48dc77c9011223a020417e838700b2016c1564127812e02b4099815300f2006c6448033061501e60078079034a049c0d6923718d106b603c81ac834b01e405681ad04d6049c14694131df23fec21d819b854a0154783412780f2048c10d4079824e054c03c80ad02660a34a0992370691049e091815300f209ac0568621024e01440cd81a5098e2ee4099828d006630e4a09923703ee1d0439e841f1f8614fc29d88af03f21b4c040849729c2043462381790546213c85e41a582a601e413580ad02660a3461c8ab5282648dc0fb873d074a107429f88af010204240ee81fb03fa06240d2813f105e30da0eec577188d054e03c80ad02660a34753413382462fc2093c123003602b431082008247089c03c815318da049c09181dd009a3f44111412783ca01e413581270fae3e8c0994127812e049c0cd8123003611948d98de5013a22c4327907c83bb006c0ee41e58036048c91e81dd84f6049c03c826b015a11940ee4123824e01e404b826b015a048c07881e523862c1c15282c71f8a1e0420f843f111a079c72d4123824e01e4135801b08ca07948b0827b024507960f28223824e025c6af41e580f209ac1588127012e3e4c6f141dd8c42047420c805d1535049e0f2812703b9079603c826b044650740eec0ad0c4207940ee888483cb07946a0422382661e0c457930c83cb01e4701826b021a07920afc28b02bd07968dd8f9283bb066c8e182b2835b006c16c419b88ca02b4310801b0cd5065ea1b82fb1e060d5a0c9d4ab1b7e088c6514133815a4d646e940799c0e006e00d8bf10266089c8688079122a02b203cc3fd25a601e40f2807903260ff48688197178e15f40568e0b0336327c4458dba83374b4c2438bc70afa02b42a08272832f02b470c8d95050e098c9168c70832704cc03c81ad044d01e603c801b17e101e60998227069e089c03c90d1026501e6113807903ba04ca03cc079067e025c056819703360a1c1318192867f089c0568621009e0ff41ed85a10b26032404e8459059b0ee424f861f08f610e20afc75d02be1f8a03cc0790265066e04b8da680f3089c0388459009e0ff41ed85e907e9006e11380ad02660cfc00d819b273630e439e88af0e723b0c3a08fa30a760a34019846500f207941ee834d0afa18ac20f8bcb1f0901e674d8dc3194e4a4c03c8d7c8337006c19f80ad18721ce47618cf9006652e4650401b867e02b4099835327360ff422c8c390e7a22bc39c8ec30e823e8c146803306ba17246ab84ab06be0a9400d837d0702110c7c38c451462197c37f8b7d07ba42ac302825f059a07340cd8d7480371ebc00d801107fa22c41ed86071ee50e0661c873d115e1ce476187411f460a34019837d00f2066c6dd407984c648d41d2807886fb473464f435fa8663bec62c435d8066329c6e184431f0e31141319235039a0e9403c8d7c86a702b461c87391d8633e4636433f826620d40568e0b1f0630e203cc0370886015c62280791f0d02b60568226867b134c21c432f8cba10e2056c0ad16d9) (q (ReplayFast.packedGroup 6 0x3bcc05980bd0502000473981571c6900066f088b3000239d2082c293217502b691e8645015a048c0998105055604dc67c874d1f46052c71a910702af241c74e414ba47a38b48838be91cfd04de91e8b7f1732441c4838bb48267065c67d81710335048e056923d0c8a048c0828137220e04ca09bc2ab19f209ac3a687491f461f0416592fb074e38a2099cba9039a2e52091c0b30cd503be15b895e815b19140e280ad247a03bc0d48133120e441c0d240efa3fe03ba007cc6d0246003c09b87b716d904de5af8da7295600e43a241359b822d7c7778da6824702743228047268a048c77980bd0502381c227814b055609943f58dee8247003c0af804728d206a4227812302ce0aac1328283247e48ac3c080070eee3b3a007c645009e04dc09a9469001e04140ab8dbf174e38d4155826319f20e9c14182c282af51a40a582ab02ae4e1ca03856882af2dec5ca83a7050645c20a5c8b31b61003e13d8645001e0adc0d6896e826b04dc322814b020a04d474e8193174d04d60ab813504ca2ea473a80371da5055e3228b5f1b821e842d7414b8c8a19aa09bc27701c2013c13b94690296113c0d4815f05560994141922b02ae001409b414b82960384091414b9b7e09b4091906123fe4cd40bd814b039a37020a5ccd11b3e052c6da419ba13a066a0edc45107f623cc02883f1238e166c23c84b305e2174c8b941cd85562f1484f947a800318247b88eeb0002519c404413584ca0a1c09a80010ff504d613282ab050e04d20e1c55529c106fea388eac817b114494e920d0806484481c83ee8037380c00d8d4080f34ac42f4920c803701e400d8bf1037e199c3da8177299a02f462c8ca50c1222d464140bda33a0a040bb80b10062156c22782ab0386015c67c8749115e01ec08481f503fa06241d280bc838705dc8ce82810f6a53345af8b891752113c04c860907763b9431787b10da64abc3ba41bf821604e40bb94cd0f6e048a0d7c4510802404a0c8d2c322261b94250847d0321003e0078242835b003c3cf41a9801e38ba0d2c00f1d09068e0078e888337003c6894197801e2e820b3c00f1bbd057e0078dfc82a7003c7004133801e39b2091c00f1b1d042e0078c968037204400d8bc323b220446088099081a199c81c88111846307c155860915ee205c40c881f05a61f043a791ab0a2e460a03cc0791aea01e40858e91193e03945d1410b80f23a44078810b0c8a048c03c8e6f00f222cc637410b983a01e603c8d40820b114404e8edf009e0fc41fd91c72422125c08284b3026618cc33440ef88124cd40dd896280b7483494092b30bd615bc02d94ac80f303c45f88177299a204413d919d05022b1c01887b5013a156c32280ef1b7e054c03c8451266e057c085863f0276143415b8351251e26ba0afcbb50f6e32d203cc177299a1ed44088079082a04744bb89db2956365c5da415399121edc5c740ef82ee5334408827b233a0a04563803100221ed404e855b0c8a03bc99b815308a2404c0af810b04de18fc09d93a50a1a1324250928f0cf2083478c85d307f23aac27281f482bf00c41409337046a45e44be8c5f0b121d145b1415382ee53343da881100f210548bc897681df20448ce82810f6a2d9c9c38c82815b01ac023809d25660ffc056859b045608bc75680ef07ed04e60078b6a826b1fec163800702a61e02099c459098e10e2093d4610d7d048e04e8451008e01ac201942505f5043e0ba80b481ff3b7c1f8804f238e03eea41872281e3003c6fb40e188120c7203cc7b500f103460078e8080f320448ce81770ab61054a6993fc80c3003c6b5402d8812084200dc00f182620446b5400f801e03ec078815502cd003e00d800f06462fc40d78226801f31b400d800f026a0c8a007c00f01f600b46c8810f20aa0a143a087391f463b0c030402d81f600b41238e04805b364407880fb038a006c0168bf1008e089c0358459080a4f44021c4af1f35003e070800e805b4afc703400f9c12006c232802d008603c403f8079001e20dc0f78ca7223e3162007c0f108ca003c03f8043191d01e601680f10e4e119403f8ca3008700b4221804301e24d6c00d822703de381a030c2ab2176073416440438036089c01680f1277a20dc6c8911f1c1500b600d804317e2034401681af18d900b65f8807901a200b4232806100fe0c62068c01b008601e40168bf10246034411388371c15034606882471c1a04cca5d8e33244a339a068c01b08ca022407f80d11ae9048e03c802d00362fc40238043247a048c07d81270a9206548d987d90ee204e441b824b1bb6042411941398a9206540078cbb1ba1049e007801b1be620dc70c412397e201e491e8443005a0aac07d82471c660a2c1d38be9017a1e047d1818d111a1f5c9a9846d0da614fc0af8ce680f3119400d808917e2010c09c8d41024e01fc03c91b30fa22234091825100862fc409c8197024e006c23280891a82003c03f807923661f44446812303361634143843f26f23242091c46500fe426c6284079805a010c5f884650036022409c81971a82049c03f8289001e01e4308812327b1049e007801b00f2049c0d78ddc83374f0c631419797e24d1400d4139808604e407d8549032a52bc8d9800700021f443e787d90eee1ecc7618771230a091c0cd81a3050e065a0d1c00f0345066e09c804301f6) (ReplayFast.packedGroup 6 0x1184923402d8c421b62014c621007e00a4051802d01e202840218b6d03360802050c02901e200b405186211a8202845b6866504010286014802d1b22415439c8ec3007e03c4051862103a607dc2048def00c6103c8388ce31c0a02840f286650b6100b6014803f01ea07240168029007e022495885f328c215f42438e0304ee38120e4c02d007e00a407a808908aa092a016c02d1a8200a45e08e02805b00a4016803f01eb03c49448e0703722db2016cd41007e03c42f98497256215f45dc8455005240841468155045e20946718423104100a6310803f005200b44428bf080871154332825c805b00a4310803f01e22fc46a08d910086380c0168b6d050e098c3328e070b0e4c7a016c6650059010e48a803e8053188401f8051008603c422a928917e200a4a658f130502381c5b68dd304d600d4428873322e9010e02180f117e2350401f862101ea15445b68115021a06fa07ac09d08aa072495884090be6520483084bf245243647bb945301ea19441d1421188120862021c04317e204e47014043807e188402180f1044e2fc4701809d2512117c02884c71a4240d410883de844f03c402185551c05010e078804317e2089c701803f00a24a2470290b9016e415c2268e0704d600d455e4227807e10245b64043807e115402883db0192166c5f8809d039208d41138e8f008635d211ac1571745089e04e8156825f04bc0de421f82de41820ddc00b1c1100fe005803f1bc103ce1358f6f2116121c8899256807f382401f819b01e50536260814d0dae0af2079ceef1c0d036e7778d78804f00e48e7873d115e1ce43de8ec3051a015c04c8027218646ac15482a701e60eec1468fd31f9e40ec8bb80db04d237320cdc66501e104e60bb94cc808704340ca929320f24df201fcb6d1bc2066c09c8043037637bc01f8e08834b495c2178d1c807f00fc40d94d1051a1cf478e8fc10cca3a44248831a807f00fca6882ff0e7a3c747e0803f07761994748821f1d2d00fe22a803f034a04fc92b84cd045e350430393a504471b4c7da421f8922416425e8240837704e40cd8e0902aa069683386651c0d066e02187a2827338240788bf102723bcc8308e030922127415c86d713cd04e609c8bf11022350209cc0b7038a2fc48308ef323fe08d40dd9057038a492409c415f8b1a033209cc3ab12c101d62c4905880872db46f08e0900860a2c078840300ea483441b813923b2365c08e815f05223d9c748826512fa413c13c8655062a0be20afcdbb092209fa09cc8370086365c14580f1023a057c09c94d1051a09fc82c874126c23a447d1848c82bf350441b8d9702aa21cc906840308b611cc4a984f5044504e682c8dba80872db40218de0800f001c8a1404382720a2c02191d9093a38248ec828d1c061244024921910d2264410e82268087382422d806b02724a7420180490516057c0218d41033638120afcd4102be055494e84ab241a173441b80a31c06381c10f85850dc64f047a4415fa9a21cfc3b68d411c0a06540aa87e082730a2c09c8167106e0694393815e851703c45b68bf1051307b48e2419b8a3a151209bc13703350a0e375829702f2228c9d24277851a13a2139c58904ca2a92115d0070c0500a63da84111e2633ec9588409290208ac0144225a51e3bfc5c0413189ca11fc2598eab05d60bbc09841ed808e418411281ed23d909b69b188750871099e33d86ec84bb092c208425188aa156c123424b8812404a123c0a122260916117861b02ad089e201822500ea089c760855929a6168a121ca4f161106e60198c3904d606e48ba42358aaa027445c84c708be41848e2817b0467194410a8533275e11e48464231910e245a117c0a1099a10e2116c2310871089e94e83ef241908962018eb68447193c6b3418383061e144a5421f86520a8c1d59458843711542b0847283f7199420a903883eb0a8c194898c8393115468081fa81a710242f9849725621a8402580d3253a01ac2b984b31e5e02440fa8f79045a08ac0e485e106520eac4624219a452123a108c69b013a22c430d84bf098e084437742158aaa131c8199230842305ec91e90950a1507ee22a856129010596360816483f322c4327920c83ef20dc04141f587fe01ac22d83f3250211e485e41c19fbe07020f8c2ab05162fa43c0888d2769079e027928501fd07062f992b10d4210248308ef3009e027401694830772127c14a8225045611f416681810126114c46482e703820c9467b41e588a60cf20eec2b7143103ee1fd91c701f60f6a0edd02b05c61a945c041bf926211c449a41ad8b1a483a0cfc8db0e8e43fa082d289020a076a0cbc2ab032d066e02481ef080601ac94e920d243206fc0464197a95625ba0c9d1d10dba36120b8c2ab0c12192c316871105910596028819e82970ea40a5400b8cc6002a0abc49915b5052e0b286b6828b014442d401388fa004a09bc08908a615648a34133a51e3bfc5604105a51201441fd83f1238e23cc25585ad093d02f68ec8088806f006c5f88037017a3642077d2071c1102f65b6800f821a003a01bc001038a1914078840d23fe40e482b81bb055603ba007c03700ae098c8064001801e31b40008e06815b0e9c0c681450209000600080ad247a02f45b681238072539a05ecb891c4233e413582ab074e53fa000c0ad247a013404e864501e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c054802b1bc102a62de83e11a8203c4006804f0c8a176c26d80b729960b5c78982b705020aac9c3863d0c7e4ac456e86db16f501f6322800d01e2136c054807d03ce37ba03ec5db001a03c4055812300fa35a41448b5080fb048c00680f1016650b405d807d16f607b471440bb96be07b46d840ab801a03c46af8e45016607b4a168da704422e240618e20815319142ed800d01e2136c73a8d7b03da2ea407f81231cad02962ed800d016e48a413d82b7032d02161dd83bd1ab500360018bf080130214004844f001a02162608609089e067c04280050ec64f4a048cec3089e026425e909309da002428a80be81073af485d400d801a3a3203cc10d0922286203ac3c90f7d01ae0338e088047008c06a8ff30605017e01f8e5880b735ec0148d7c80af0064705400380062db47ea8056802b176c135827b124d001e0bf8a5080070054078806b000600fc41b800b0105000e70580f10006199c02f4003800603c400a84032072016c02b815500d6029474f8dc31d36001c7bd405b802a03c435f8e59002a03c435f805700d6113c72a8e531b4e0654155828504ca4372001c01501e2000c9ee80791bc1000e705806b0006016c70380751b21016e0358dbb290a3a42001c0f1002a382c03580030122521402d8e548123016c6d3406b802a024441b806a8123012400a80f108a2483494e8003014602440358029007e17346bd92b10be603ec06985ad0e0e055c2aa86ab0dfe08c2035c06b1c15024603580f1002a100c7ff819a80d70054078800300be028c02b8155014a483420184510cce02dc32282b7009201ac048929705f603a4155889902fe05f414b84e323ee3c02048c6170aea3ab49a78090814b015c7ce87391d86530c7024015802a015e0018d4080773a748528e74802b005400cc029037500567058f9d0e723b0c5e28dee800703c400a800300ae00ec68b8089002b0054701800322761ce476180191c11009e25e82e48033002c67c8e0a802b0064001855b004e029405480bd002a062405d874702b602ac0728d1c8157000c0528019004e02a405e8015031202ec3a3815b0ab603cc374811f1ffe374c0b093eb0155047e2ad80f30dd20642079c55b2226121c00180a5004e02a405e8015031202ec3a387b3007603cc1e58e5681e702940548e99089a006401380bd1d4200542ad8003031202ec3a487c108e6114473a92fb1d3a4a1c6e082ab050a098c86e40bd8ab6115401f800b048e347200ac0a9014a009c2ad80190006015c05e80151a3a2c44072d25701560a04072907519e233fc0bc86eb068d03968d1828f19fe3ffc66940158ab64b0c0b691132296453c34e839d0d8a005406a891f09420f6c07290a71d3103963628a1f02c203943748e0881cb429c71b40bd9a3e3a8474d86e902da452c8a78e39073a247c0f240a9814a156c00c8003005202a496191130d3a30e439c8ec3017606248a780d50942453c00a83db0afa00a47f68e0a81773114866844f1d3502a601480a50006015c01d8d170175029600c9220804f00ec0a480a50006047c00c87391d8633e40138029244202ea013c0030032408c39c8ec319f2047c9108e99001602ea00cc0190152101c7034019804e006400181b901ca02f401f8e6a817b000c01d826b22ea1cc40ad913b0e5e03940dc801907f63a4c73a8ea107ca09440d28e9881773a6c8118d1e81533784013c019000602ec2ad802701e6000a013c3c7007e02a405e84011d42009c73b40bd878e00fc74f40bb904e0f1c01f8e950153113c15580ba8033019c00180a9080e006205dc03b185e23d43a3815b0f664f5c83a40a980063784413844f05561edc701882b1b220a0c930401981ca381a001c01901e22db405d80f116da000c91080a90cc60064333924b017a394c15586fb13c61c249378f59134226b438d89aa817b199c92592210cc6067495894510c7a18ec9589209055602f43d08285130e49bc90e40bd93522804501926f0e1a2812054c00300cf03c43318e0a800703c4033802900be00645d58e59081251842f981271d36121c93e8e7700063a541468163097a275c8b285130151019e02f80191752395c204806680bf017c70440bb88123782044c0291c15019e0018ea11d26395c22a94610be611cc74c848703fd000e01d80bd2072404c22a8067000639c4a728e98800740e4809845500ce382405e803b0c12022492b82ab051a345c00180631a1502262ad803b04464b0a033c55b00763a8474d8e59239e0a34958874120a615f429d8d1f041e18c2015c4a7193900665b681c90076022400c8137081a0aac113812d1c6e00ac6e0804904ea07bc03394771cea4aa410c402b811204dc00c803b081a089c155844f050a4154950802b0e721cf412f8e751d861d5404980bd0176042474991dd0641089e15591cf0c120a343a08fb31f46207416487110c9504de00c823501120f1c01f9485044e370409b88b31ce908d602f8e9c844f16147f6401980320aac0fbc3c7093a00fc05b82b70676380a00cc089078e02f42ad866703ee00640c882268033114c26392612612006456f4227a4ae0864738929b1a15086692b940d178907de2ad83c7007e1bac7c68179272250c42849257251e10a421a813b14b507960b08a1e83930f1c0cdc03f1c1503d678c936681430d84526817e8087) (ReplayFast.packedGroup 6 0xe8480f403781e20004952801117b200dc8f1816f24da0004952801117b218542159441285a0a6c0598433013a109c174863511aa297c1bc82e1074500de0788001013a115c21c80370d6a135401f8dd2809701c4193403f8002115ca1692a50022050c17884570016109a01bc09d0002115c21c800b007e00dc718403f8cce027400084570872002c006803f000200dc22b8dd100e20d04418400d8002115c7ec906100ca3fd400682af02560d5201fc09d0002115c21c800b006e02cc13d94a7007e01041da804b1ab235346948b4d0f863552025c3ab0aa22a3a020c001216a011426c403f8002027422b8439001600dc01f90b50ab2136201fc09d0002115c21c8f350166529c13d85610a4a031480f8a2b00220ad40588ef105ce1a1c3598342806f000422b941f23c64a940b7801109b20314292852d22a6199c20a800108ae0c9a00cc15909224c743f288af0eaa006201ac667295500660208263021a432c00c4029813e2282000c00118d9008637d844b0a961fb200dc0010215006601a8020801b2f240329061008e077c951808a800b2e8c00d800501e2003403280190092188432284572402510482282b5013e019422b944124020ba436192a30116045ca5a80690cfe1a04241890a8033000463780d10052006403286210c8a115c9009441056a096c8ef920d023a37c498d85bd1e5227ea014c0650c8a03c420692a3005240a46c9860917e641543a0853b2632378a014c40d00964ac42fb808e8033000465580191b7e32e472e401b9746001400d8e1101e20034032864508ae4804a2082b504b6483401489972752383a014c63d0c8a4804032845728820ad412d920d05d24a8c7078df10b7a25fc4fd85e30d66280200dc0f10cce384200cd1df034500262009144800b00145b7800905020b040068ef3146a191402480d12546480433392191c1e4ddca448df0801b0004637400580022e8c63780050013139c1408ef317e5001606880650c8a199c5e49201000a0024024808b24324ddc7078df10b7a1a644e6400985023bcc51a40058c8a4a8a001c019087100060028e0301e202dc002800300ae006c0068037247a000402d803f0c4200a48ff840d2576002481c8109015a38ca014c0b7000a000c02b801b038a04540068037247a0aac01f8029056e07c45bd810d1255016e0028003016e015c02d801a80bf013485c403f80be00fc1048005000602dc01b806a80bf0014701405ba9860aac02d403f807e09240064001800a000c05b80010035016e3a587ef0e9a207422786fb0a9606549f78af6807f37040058005000602dc6dd80371b85008608680ea80331cac02e8532801f18840e284db0de60ed43ad4005800a00a4704800b000b382c01080050982063485d87470e763902002cce3001e001400c80ef1b2100660078645001a016c10f8b6c801f0aac3228005001a136c05b8019001e338c15b8b6d043e374c0fb82d11bc2169c4cf400f8032003c0104019800a3642004ccf103e23472002c0190042071400684db000a1e4c83040058012136c24e803f003200840e280b7022a017c0028cff168a124408682ab03b9001602f8021031a01d4002808327a501d6010805f089e4e4a02fc009007e0064010805f17561d4468f4009803200340788021038a02cc00480291a3a42741088ba88013136c078800d0042071400c80b3251202dc08281c1005601d40048d1b039a342a03ac1d70041018e33f84d100ba1e24299405d89a21b1c21c403b8d02187c35a402b9d4200ec5d44019805600349128de1003203c49448e070042136c02d8e0b020a51446f790a516d900ae0069225078e00fc015805b8042382470582dd1ba500ae1e384db093a00fc0068021038a02dc14c8ef31c160adc5b68115055601e2010c02b0042382433380f080430084703402b811200346a0805b00ba00aca65802d808e2db2015cd410056016c02e844f001a03c426d809916f63bcc0f682811c5200b43ee405d855618242278029013202dc67c87470f2e0adc42a405b805600340788d410042130425e805b240e33e43a3874d111a3e8c40e8171050202d440281751b4100ae00680f11a8200848e888091d8633e402e802b00c6130425e805b80b650940e58ba480c747444048ec319f2113c00680f109b602643ca936500c6121c24e92b50325018e0318b89172a013c8e3406383da17cc722405da3a220243e4864b1d8633e44078ee70dba0aac304800d01e235040108099009a5334601813f0122016c260936516da381ca518dee80b7346c5a28d19081a4882015c0f1001a026405d8b5f26ca50942608cd2804300ac310807d0042073402d4021811201d40068063005232743df888d00ba1b746e98cbf014a008202ec6090bb64e8c31682811e26201402e407580ea00340788063013250940448425098212f467f94611a3101d60068063089200a404c807501524184a1281751a3e03b471c40a980523bbc5d5407580ea327203ec02b0052003403e80a9015639dc72286090b0a0c7c68886dd0502043c71440ab801a03c40f680211dde017c9c39207050220146d34021805218840068bab171218242c284911a2200841408805026902a603e802b0bb600340788d691abe471406d8b5080fb00ac00680290bb603c426d80ff1bdd00ae035807d1c12)) (q (ReplayFast.packedGroup 6 0x4005845701b219940a484cd045e05cc3288653076a0a8c1948bd900220f7ca3f85031591052604f8001000e115c0098665001603640a48ac107be0044a2080c517b20a840e98431023e194c35980db09f625720a4c0b9000103660008b8119f602e40008cfb00263c4c0a4924917022f1c45f80d9057208320a4c09f000233ec5c08bc7002622fc06c8037000e115c44281690f6a32fc0b293e30f4e1fdc0f0820c827304346b440bf821a2f6a009c001000e11c41ed83d700222f6432980db09e60ee42b0868b0f4d001e05f804525622db4332800715822e0413d8115002605fc12981388027027c05f8045163e423445c817d06ea0dcc0e98e0704d6283c53980e314f1001e04f8d21000e0f4c1fd8665017e4ac4009413d800223445ec4013a51e011404c948315a605fc703813900263d744aa89570bba254a009c09f1446004c12b41399c0e2db413d826b1281001e04f8665017e01149588bc711e60f5c13d928f1a42381c5698006826f284c50b870f142904d630294411f6d04be07f8d7c825b2db470381151a82374c135941b021a0e9c8e485c3125d01ee000828d189206247ee80c5203e2db402a82a500f501ae7a3882300d504a6000809f08ba46e4a1b8b071062139419740038002027c22b8555098e000a093c2430e2a2bd2091c09f0002115c36084fb0dde039406d411f85d64212089c09f0e161b1c234410f924624d40e8892e8217150c6bb40cd8b56167413d40998216043c7018099008a03340838cfb1e2619945b6811503020dd413d94ab124e260c36b8300819b043c7018099008a03346618d2f1af6357c090814c819b042c0878e03013201146f081131a3a033433293888227047c0af8d90821700040878e0308c20114089818102462db408a81271e263bc400891f32882109c0c482e90215049e0228123022a2db41ba83690252049c6a04129927a24bc1d586d71af5049e3ad83008247000402288fe822700040da8461008a02c48308cfb00222db48f99441084e062417481130217043c04c8045076e042c08bc3ab021a24ba087c09f000202642308045001a043c1968181076a09b405881bd0022045a04cd4cd0002011404c8792823f1b5c6618cff19a615440ac858d22a9042e6ba8d7b1a5e35f46af8121021606b208bc00b00820b6a021c0bf0085043e000804506b2003419681810c7e02d2085c809101a3afc78e90c503d63942084c0990001041e8ef80008087010c0004105836a12d205fc001017e134c078865301b502fe00081b308c2407a05ec001013e06d481c855508c2131c2008003017a12d201dc09f0cfe00ea052c09f017d01860828e050002027c030810711620f1c0524061808a0182083c001013e07e425c41059d1e01146ba409f813e000207fc28d1d7503ee2018b6c8147028c03b8200812f025c23940f38aaa131c229823281df41ac28340ed823a18cc2b5843881d751043618bd881d306840b540e58cee4f8205fc555017d03860a3832a81b7027c22b843881ab22ec92340d38dd6115c04f80450ab605e409d866728624a3c52d4059a2b2016402540d1917e296a061c0451a81030601c9149079501160228000817f114c263800300c600ec25a821505de1c1205ed3af05e5011602280f080f700cc7e587410e7a3e8c45782c91a2a01ea05dc04d013e08f205bc43308561a2c0d0801d203e04f41cc93e4815b0ee43d340ab88ae027c15d40a988ae404a052c653160e07ea04ec2f100da109a04cc4570366293497b8107203d00fe38281b7007d025e078809188ae000200dc46108a6006a044c01f28da0ecc13e8aff06c641ea041c3fb00e2014404b88f2810304e49c0407d83fa0dac286407980ee0452020c2e9084d00de078804f00020034196809d016602c47898037216a076c31f8457065a18dc80b83b5025d00de2058b8100023c4c02780b108ae0034196809d0c6e405c27c847b077201040c0400d801a013c952800d0352038401b4069a08a03040a18427025209540174037806e002c71c4047874210c201bc001035202cc006804f250a529c13d80371c6601141da804f250a0004112809d08ae128c78986370c7e18f480b8bc708e22a4ca3c852f203d00de000800d0c8a06a4059804f250a529c13d8c0d1e26115c04e850f1bae1bec09d863d0bae2e045588ab3251e177455b400d8002027401b86770cfa1864023805b00f206a4719845701661b0421c86c900d2002c333800d04f6529c6eb8ddb0df62ac403e80f51e32489c58385d9156e1774559407d952a2ae43558ab680d300dc03c8069035101e630c829b0dc2190c07880698166199c971405b88c2128a023c0370cfa19dc33f8001013a22dc22b826f035100de0788001006e09bc0d8805b008e01940058811010201d202dc037000209bc22b80b300b601a47e88fe9233a404c2ad81770022002c33391b1222a18fc5ec8427294e143407a82e928762a4a034c66700160004059803704de529c13d8457076a016c71981b1013a015c034843900ea004405884fb09ea106c2a58d3880eb115c1aa8bd880d3529c13d83b500d211c469c83ab151901a6219863515264a3c282405b800209bc0598457013a22e446e921f0aaa131c81c86670c6a46c42828003076a529c8c988290a622a4a01bc0371ba5015e88a870b007f) (ReplayFast.packedGroup 6 0x135c06d4007800e00ac5f8400780c6041c5b68033295609ec00a81c5000e3c4c67d803d07a225e4020836f022a038c4b8404180663c4c01b829e807b013c0318041019100ce0158bf100c600540e2810701d500ae031810716da02fc0318e070112001c04880f300660f443508497007a00540838b6d00c6001c2be820b1b820514041802a807b165c0b64033802a041c0448b6d000e15f402885ab00d64aac08681c524b636440198285007901ae0838007019a00540e2811516da04340e283ab076a2842028c0f3002a041c003857d036601448e3810716da01ac73a41b396da082c6e040ad898e122a044c0890366001c2d58015020e2db42be80ac8367041c5b68015020700cc888873f0eda0574086943c811338240838b6d051a040c41180891bdd040e0318e0681e7041c5b68c390e7a22bc986801481db30e477a9312807b040c01e4063802a041c5b68063000e15f410592891b21027e04f80f280d3027c07640018002027c034407580ea000202bc0570001012e0258000828f027c0a340e1813e038201fc03f0001034e06980008013002400041b1884e000202cc09f00b2000206dc0db000102a60548000835b4bc400040b7816e0002014c0290001020e0418000817702ec000405b813e016c00040ab8156000206ac0d50001017604f805c8357084c00040a1814200020d4c09f1161069e17b8000834b027c126413b813e04ea0d1d10b000106869dc80008287050c0004145828a00020cfc09f0c71067604f88d483371aa40004101813e04020cbc09f04b106563458000832723040004191813e2b7a0c6c09f1acd06168cf800083072a1c00040f981f200020bfd441000101fe03f800082fb45640004171a61e00020b6c09f116d05ae0d8800082d342d40004165960e00020b1c09f0d8105864188000818f031c000415f8fee00020adc743000105667f4800082af3c1c00040cb81960002037c06f000101b6036800082ab027c21c414d813e08a2032c065000100be04f802e8293407c00040c5818a000209ccbd9000104d60d9800082670684000412f834e0002096c1ab0001041622e800080e301c4000406380c62fc2081c74125161cf207fc155270902b60868b0f1b75018e000809f19f6101c003845722a616842ce92d309fe19942c982cc802b350400a80ad2512018a056c0011a82381c056804508ae001c08380151e26202c3da8cbf006e2db411280470de611c436c826b0edd02b60008d41002a1ed485a8cfb006e01148a992d303c602b43fb8668802b041c5b6801517e103ae914812c814f00040828212808300048a980070d4215c406d84f308f600dc57d804101321362020ccfb1e2600dc99040158002027c00380151c0e167494484070afa115c33285f700820114054813b014e37047508e9904c649ca053c28d187203fc3a0932b1d2901060978d7a802b005441181bb0002027c00a88231e8e09ac2ed8077000e115c6be8ea1008a16ac0668dc31dfe04ec07586410685005602080151c0d010600080070b3a101c2be86650bd250dc73b80ff1ce9005600085db002a01048078e76808301046a0408980020fec8dc8033000e15f405387411df214ec152862b185a181c27280da808300042ed8033000e15f422b8045018e403c0238f3b001639d414680a70e823be429d82a50c56181c32f40158002176c03b80070afa09ac07f900f1cea16ac0668db10c7a03aa003c00108ae005420383d7252a00445ec800700820004a20902f0269010600080412875005600a808908e223ca074c3b50756060a044c001256209ec003900f0112005423883d7251e2a7470340898bae0002031c037110900560009153080e381c0008457000e03a49589153080e0fec0318133013a040c02885d716da09ac6ae91c90026005453f8089225a18fc10641338002175c5b6827b2956381c6ae8f3d251e3c2c16240e381c6249a031c09f000204ec031803e817302e400040eb850a25b2074c001000e454c203866881b3000404f845701d5033e00082e905aa41ec21340b9919e2bfc213409d813a000200ac0010026001c22b842680270004037824f17b1001e04f80012562115c00380130cca005489580c70862033c13d8f110f223c8c53f827d15823c3418681a103fa02e41dc87a70872194c783912d1aa20832067c001013e004c00a800b01b2115c09c805115824ee407480cf24ee0a8c80d830520021a2c9bf81fd02ae0612074c001013e04e40288015002619940998ac1001644ac003845727720b541d7823f20f603a49ae8205018a2f6407081df02ae194c1bd8267045904e633280d92562002c1008b6c826f0ba417683b6817f09ac7034047813e00041988047203d005604f8001000e115c0098665201e002c06c92b116da045405f801502661acc93882e708620a840e98136802b00049588b6d0cca0364005900f017e045409c80c7002a520c2ea8e07127624dc2ee8938802b2db456080151c0d04e600080130cca403c00580d925622db408a814902722b0415081d302b104e600092b116da199406c800b201e02fc0a68149000e121c0ad40bf860202fc70388230271056e5b6815b17b62f446078c1e82b7045492d892282b324a41808e07027226544a18823039e2f6a0a6c09f000205240098457099a09142834149813e))) (q (q (ReplayFast.packedGroup 6 0x24404280c5032a06244ea8d1d1a3212f42dd9167001a2fc2042c05500223ea47fe93830f722fc43d481692996052c678407d800e127402c80451b8236ec6de84910a8601f402680650bb605c41358107152d01f604880c5032a06244ea8cd280bf382402cc62100022fc4146929e800b001474a404d8cce381a018c9b501be24ca015c0130221009e01e8091008a00642ad80a9005600c40268669027603a42fe802700b10136018803d0152156c0488045001e0064151804d0bfa04ec02cc999132a1c4c4ce404d801e0a8c01e8091008a05c409c817f036240bc101804d0eae01240458115122208e2026c139012206c412d80c5013a012c884805c807740bc11d4031807a01ac33280a90eae007a015c00f17e1007e0d08049003d009e0bc80a90ab6024400c81011f96180433285f50e82033c04e8fa300ee07f41d28363059241ec0a040218cb6044a00fc0f301d5003e0788001806219940004009800e3782000c03100b2009c04880010022013409c817f024e40bc004803f076e003c1318d2e801f26144ba87150e2226047688982801300c402c80270002024404e80110272049c08d817f076e045a000ce0901623bc4000800f001205ec0b780631c2638340108ce4801338240188001004e02440588ef1001e00fc00483b50756007c0528e02803f274c70286fb1c15003e007836906ea1d6a000c091000205240c480b1004e3824003801f005648a40b78cc31a4e34ec8fd8d42805700ac00f8027000e00c400480851c1200ec04d8d391a86352c260844719e900ee00f8027012200040a48e09017e353c0038d3b1a8a039c6a1402b804e00c40048d3c803f02440008027006200240528ef1016205ec14f8047076a048c0ab801f00be009c0488001029242e40188009014a047c02380b102f60ed409180970a7e00aa000cef10162049c000806f26ce0ad41d0803b012e14fc343807d005713d406d80e50d5e00aa03ec07d016204fc0138007011e330c0848d431a8a184c69d408f804e001c0188009010a382400c8d4b1a7a111c6a1809b0dae4dd203ec031000201bc9b381270122027402c80270236045a01dc00100de0ad41d09367003e3bc40588031007605ec091829f00bf0354238820c807700c4000806f056a0e849b38ef1016200ec14f837508e217f4106403b8062000403782b507424d9c91484710bfa04941064001824e02c4048809d004e031400081090076035c06c40598122019408c802d273205fc332902f011d00c601380910062017c0328119005a03140588ef1217203dc0bd814300fa00a402c80738ca6029202fc031004e001c0488073299a48a402f8059013e1d5c04b853f0a0213d47bb8669008e057c08f86b30055016602f804d00d60162039c02700f2350408394ab283500c60138007017601f403180312956041c060810d093a047409080731549030603c89268177009c06080bb00c6001c10d806b0ead02ee0609229299a01340138e09000e024400c806301761d5c0c08e0704d6031c0938001030a04444bb40c780f2001c3ab8091029204ac06d86071e420d2c49840c1a99a0134013809100ca046406280c100c60002060c027018e48a4a668181012201940628119025604f203ec019053e3bc40a2802c80630244032802d018a05fc0588ef101ee4c52013ce09000e00640188de1004e380c0228e051b2212442c684e8804f05a40228007299a01f409f8de11c061b5c0138491018101f6a66804d0122019408c80e9018a05fc03e808082830a9409c4081a05e077c045407d818e2014a66804d02d202440328119018a04bc0ef808b029a0c4c09e403182d2001c0488019010205ec563855b02b202a40a0919d002200c4016812f0eae04e433282a5024e01f403b848703fa0e940038147079637820a3d4630f710516a55810712d903ae075808a8203001c05481410ead01f609c8b1f0122027409380770286156c03e401985020404078880500320a1c6c8401982020a04778802d016a20140038d991bd224040ba817b1af6384403180191c2d05060d7806b0cd104061678bf081fb051c0d640f785d603f407b8101011608740d2413d81b601043298668826b004c0d8406b80d6059200bc3b1064a005a098c09100ca031409980bda69e11c4049409fa072001c04f87570cce02f2093c2e907c503a602480e92732023a08cc09100ca055a08ad02f0171020e07d812880a30244022855b00160144041407780ee0462029c07700a5044603b827c820f01dc13d408d811a2db2047c08f16d9022e0458b6c8127024c5b640f382222db2075c27116d903a613a8b6c809301245b6406580ca2db2071c1c501d1027e005809e80b3041402c40a18142061a06ac5f9045503460228130807f00fc09d40cd82824052064c5ef0279012e082804a80131994004408d80ca0232047c065011d022e032808a817f011409a8cc28133054c0038e5881130c341db405d80e2024402e406b8ca601aa028c05102c1020e048800b0156012c04e8f2c80d705940b080710122195c02ec3f909ca063201fc05d007d018e084809880af001c078405189ca012a027c17901a21e6a020c091032606c200dc01b01a900f603f81668067071401e81c7139200cc49a403d92c22494019c19b1d9500ae4f18af3024d005604880570d8e) (ReplayFast.packedGroup 6 0x1c3c4e440298052282c38e89f880531c4438b89f6803f000c00a815b04a6256c4a5871112b1006e00280f1012249240cd83b5009e536c1b58311061e005c00d801e801f0a6c007401f800603c4003849d0ac2296c04393b7024200c200dc00301e2001400b8091009e0c441da836b2492056c840806304a50016078801f133a00144c6871700362652002c01f133a00140788091009e0c444c789990e2611c44ca401f81e2005e0488047012200fc380819d0cb614bc0a4400581e202440228005008e2672002c00301e2000402280070df2007c4ca8005002e396c33286fb1cc1007e078801b88e2263a00bc00301e2000402280070a86394a00ac003008a0282004c36d076900164ca899d0e261c5c3878999131a19d44cd40038012007c0028015027e006c0bd8bf120ea1cfc3b6873d0eaa22bc3a08fa302e60cb41d58003051a03b4131826904c2043401c919903aa069c685818b031e033439690730d22421a001c01f075600240028015027e006c0bd8bf120ea1cfc3b6873d0eaa22bc0b9803901e2024400b8003060200a468e919903aa152c8398e7503123a6424380710196531c918401b8006006c00b83b5003e0eac0fa402981fe35ea010c0fd06fd005600b800500f20054014801f81e2001c00b80551abd005600f80f10122000c0168163002a24b41b8869f0ddd00560168923003e005c00a834501ba24ba00ac02d0042007c00b8d4f002a0dac4978931006617f449d403381e21c7c0df4015802e353c0788007000a24c400a8eb8805b007c078893d038603c40488017008e24fc388892f006e0ed2010c01f01e2024400b802d006624d42aa8047127e008401bc04f06220dac49d870d127900ce00b802d1246007c07880910a7e0744087803301ba013ca709391023d00b61da8021875624ba00fc0b50042007c4a180f1002e2fc4014800727be357a014c10d00090086494801f8006006200dc003001d005e00180571bc2007c03f401580d619943ab40058006015c01e80050122007c72b855b030600b40228bf119fe01ec729400581e20014032809102fe04649cc8665036240bc9a78092800b0194048800501f2005404b8051269e06c2002c005002b1554032809102fe031408c800308e201f43348653045d001608c8065012205fc0628003001e025c04180050356008400a82a1009203dc0458051205d005600c8995132626742888e04800b000c0398028800700540788667000600145f880671c0e3d1c6f7401581e2199c03080070006001400580530095000e001804501e2001c0268de500060194078809102fe046400580150cce4ddc0228113018a01340c18007000a006c5e680171c41006e00180f10016060c0028bf124ae034a00bc0071c0e391404c86fb075216f458081e114c9000e00180f1002b199c041400380ca002c00a80f1012204640bf81b1000640bc05e86e8802b005c07883b500361334032800b00be005406d80410c6a004c098820c802f01940788003801602440014005801603c4048866704de05ac00b8065000a020c001c0c500ea01a4001401781e209bc33380b3001a00dc08394ab01020ed400b875707522a3200bc0f104de05ac04880b3001a002c038816502c2012c0d1817f00ea049c272805d00b60b6c0c88637002d0206078826f0cce00dc005919d02ee02a431f93a501a2012c3ab407da7ce047c046809300924db2034c0910a4e02b405384790155014e082807102fe05840b2800b09ca05540c880af0c6618dc0be902f0a12141411d8255288e014c017406188e204a202fc66700be0462004c00901e1017e09386b280b301bc032912d15fe0c1c0884055803e3502028c06b000e02443ab81710232194c0d4822f0285013e0cd83b6804f066c044401f809e01340138119003200040e284db00c200b40488045015203ec0d5806502fe00849cc855b000e007c90a82a127122b44567851115a900b60168ac6809f013400080a9004e4e64334404d8122009c032817f0232002c81780010ab6002c048802700ca03140978119030606c412a804d0092022c01781df1db203ba026c0010152009c03280fb0192156c00580910362046412a80512732049c359817f008a0084027804d0419013e00080a9004e019407d80c90ab6002c04881b102320954028800502fe01140108183053a013c92b8bf080a3024437286350c76223c0c8404d812201940bf818301c204640058127018a078407a93a506fe3ce497540278002009c33380a9000e01443ab40279c1200040548045000e02440078019004e2fc481d8fcb01460a842c687410cca17f429d8dc3008e474c8b5400180be00042be805900d20654026805504d60252034c045000201f45f880b30cce001c048806880fb380c000857d20ca054467140598002199c0228065032a02440038059009201a202cc065032a0244005811902fe049c062812f032e0c4c31980da800b024403280c502fe0464016808101610006701800500020cca002c00501660cca002c059008a02440428065018a06540c4808f00160014042804500b201940ca8091018a062404786671c0e01f42c48047000e12742488d871616346400586fb1a3d023e74c8e931a3a150c4ea408580fa001c24e80591c06011424880850a863a643338e07020e09ca042c491008a)) (q (ReplayFast.packedGroup 5 0x2400280f1012200640058017024e013c1d14025801a001414080f10122006400586670172004c00d4023801a00141409275277d008600480f1041a11c40f1894c803b000c0788091018a00240038001032a07a40f083d514b50036002828101e200240488019001616a42cf8017004600340088237027203140d88127003a04dc78c81e1032a008200ec6ad0039008e07880050032005c004800b0122004c35881b100ca00ac18683a2801b000c0788091000a0a0400c800b0b3e2014003800d0362292479e802303360c149b383b3009e05241b2800102660f544a2402381e2005c00ec009074500360788091000a0064005809d0b3216a40378203005e008c189863302a90026002800d050200244028bf08037002c02c81b0801b006c0068d4102060072006c00501e2002400d86d3000e024403280c5031200346a080250aa205740ec876b0efa13b425d809100ca05fc0248119050200640cf8193022900960018de2801b003400ec0031c05003600d8d410da615440ae92c102ba3b9c24884f08013006c6a08003001203c40028a35000e007c00c86d30122154431a81550976053c5f84009800603c404880050032058c00d82811de202d400680110012462419681391fc6081a00dc003000a03c400380010036007400fd4d71b15007607880050036007c0488025032a04cc00e806f02920064954800b0569009600280190c76000c07880050502006c00f8019005a04e4048817f006600040228031000e002c012902f04760f547ab8a4b08e22532019c373001618ec01d402d81e2001400d801f00321b84048804500620a04019802d06e618ec896403380ca0d9c1d7912d1492167c015402d800603c4003800107aa00141408091005a04b41958377200e0662016c06500da05240f9926d00ee0c241bb401f80060004140800701221bcc3a981631e8a3d34005823b225a04d200dc00300020a040038805016a05d400ac2171b4d003e188804e800b000c0788007000a00046f04005800a006c00a800301e2018c00180f1001e02442b08047006e00a200ac0030036005400f8561006600b44e4403780063d3a019c003276e042c00193b71ae900b61d583a91a9d007e021800301c6030a00ac01b000a03c400f8091005a0054023402d803e03c404880470006056c129802c806349a42e08148805b000c0788007093a252c4a783ab0241007e00180f1000e127400f837506e200b42b0815b04a646a44a5895b062e1c544ab402d800603c4003802d02420eac16f894b13920c5c0e7892e805b000c0788007093a27a44e2871713c9007e001801f0ac200a601489d313a2) (q (ReplayFast.packedGroup 2 0x6400b8009001a0004048800301e20014004800d000235041d58017208600a2001c027001e00d41a140018006001c0008019003e50b400a400d80060024002828101e2001c0488805001a004400080190c86199c00b8619016e016400d80c5002608ec79e83d5003a0082008c0f10046009400881390057) (ReplayFast.packedGroup 0 0x3c400280190016000c02f80f1000a0034000800300560462001c0f1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30746 : (runProg 6 (evenMask 217) (s30746,get4 s30746 0) p30746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h74 h85 h88 h102 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have u24 := (R (R (R (R (R Z7571 u21 21) u44 44) u85 85) u88 88) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s30746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z852 u21 21) u25 25),(R (R Z4895 u8 8) u72 72),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1850,Z6986,Z1850,Z1850⟩,⟨(R u120 Z2692 120),(R (R Z7610 u21 21) u85 85),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4046 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z7128,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z7797 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4560 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5746,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z7356,Z2371,Z2371⟩,Z3257⟩,⟨⟨(R Z720 u74 74),(R (R Z4796 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1552,Z6836,Z1552,Z1552⟩,⟨Z2547,Z7475,Z2547,Z2547⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z5066,Z913,Z913⟩,⟨(R u37 Z1881 37),(R (R Z7018 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2753,(R (R Z7690 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4148,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5380 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7153 u44 44) u108 108),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7830 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4732,Z621,Z621⟩,⟨Z1477,Z6727,Z1477,Z1477⟩,⟨Z2409,Z7386,Z2409,Z2409⟩,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z752,(R (R Z4815 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1597 91),Z6859,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R (R Z7515 u44 44) u108 108),Z2581,Z2581⟩,Z3595⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z3976 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z934,Z5136,Z934,Z934⟩,⟨(R u37 Z1961 37),Z7071,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,Z7725,Z2797,Z2797⟩⟩,⟨⟨Z343,Z4320,Z343,Z343⟩,⟨(R u24 Z1212 24),Z5441,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2285 37),Z7299,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z672 10),(R (R Z4752 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1510,Z6770,Z1510,Z1510⟩,⟨Z2437,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z2437,Z2437⟩,Z3378⟩,⟨⟨Z775,(R (R Z4847 u8 8) u72 72),Z775,Z775⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6893,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2616 u59 59),(R (R Z7549 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4006 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z5180,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1999 101),Z7092,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2886 120),Z7757,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u10 Z472 10),Z4468,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5591,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2341,(R (R Z7324 u21 21) u85 85),Z2341,Z2341⟩,Z3193⟩,⟨⟨(R u10 Z688 10),(R (R Z4773 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1534,Z6800,Z1534,Z1534⟩,⟨(R (R Z2484 u108 108) u128 128),Z7447,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3447⟩,⟨⟨Z806,(R (R (R Z4866 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1765,Z6944,Z1765,Z1765⟩,⟨Z2656,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2656,Z2656⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,(R (R Z4902 u8 8) u72 72),Z883,Z883⟩,⟨Z1857,Z6992,Z1857,Z1857⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,⟨(R u24 Z1109 24),(R Z5353 u36 36),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2122,Z7133,Z2122,Z2122⟩,⟨(R u57 Z2950 57),Z7804,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,(R Z4584 u36 36),Z565,Z565⟩,⟨(R u91 Z1423 91),(R Z5786 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u102 102),Z7360,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z724,(R (R Z4800 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1564 27),(R (R Z6841 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2557,(R (R Z7490 u21 21) u85 85),Z2557,Z2557⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z5078 u36 36),Z921,Z921⟩,⟨(R u101 Z1895 101),Z7024,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7698 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4182,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1156 24),Z5397,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7158,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z645,(R (R Z4736 u8 8) u72 72),Z645,Z645⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6735 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2418,Z7400,Z2418,Z2418⟩,Z3326⟩,⟨⟨Z757,(R (R Z4821 u8 8) u72 72),Z757,Z757⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z6866 u44 44) u108 108),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2585,Z7525,Z2585,Z2585⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3984 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z951 27),Z5143,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1971 37),Z7076,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2829 u56 56),Z7736,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z4336,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5461,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u101 Z2307 101),Z7305,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z676 10),(R (R Z4756 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1514,Z6775,Z1514,Z1514⟩,⟨Z2444,(R (R Z7420 u21 21) u85 85),Z2444,Z2444⟩,Z3385⟩,⟨⟨Z783,(R (R Z4852 u8 8) u72 72),Z783,Z783⟩,⟨(R (R Z1733 u36 36) u38 38),Z6917,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2626,Z7555,Z2626,Z2626⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4014 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1006 24),Z5191,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7098 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z7764,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u10 Z480 10),Z4512,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1380 91),Z5606,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),(R (R Z7328 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3203⟩,⟨⟨Z699,(R (R Z4781 u8 8) u72 72),Z699,Z699⟩,⟨Z1540,(R (R Z6809 u21 21) u85 85),Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R (R Z7454 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3469⟩,⟨⟨Z813,(R (R Z4875 u8 8) u72 72),Z813,Z813⟩,⟨Z1799,Z6957,Z1799,Z1799⟩,⟨(R u120 Z2674 120),(R (R Z7594 u21 21) u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,Z4941,Z901,Z901⟩,⟨(R Z1866 u108 108),(R (R Z7002 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u37 Z2714 37),(R (R Z7620 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨Z1114,Z5367,Z1114,Z1114⟩,⟨(R u10 Z2135 10),Z7139,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2956 57),(R (R Z7819 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z608,Z4662,Z608,Z608⟩,⟨(R u91 Z1427 91),Z5852,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,Z7371,Z2388,Z2388⟩,(R u64 Z3268 64)⟩,⟨⟨Z728,(R (R Z4804 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1580 91),Z6845,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2565,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2565,Z2565⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z926,Z5083,Z926,Z926⟩,⟨(R u101 Z1899 101),Z7054,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7712 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4220,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1194,Z5407,Z1194,Z1194⟩,⟨(R (R Z2217 u108 108) u123 123),Z7163,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z657,(R (R (R Z4741 u8 8) u36 36) u72 72),Z657,Z657⟩,⟨Z1502,Z6742,Z1502,Z1502⟩,⟨Z2427,Z7405,Z2427,Z2427⟩,Z3352⟩,⟨⟨Z764,(R (R Z4826 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1653 u88 88),Z6872,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2589,(R (R Z7532 u44 44) u108 108),Z2589,Z2589⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3992 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),(R Z5151 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1985 101),(R (R Z7082 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2834 120),(R (R Z7748 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4366,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1324 10),Z5488,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2316 101),Z7311,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3155⟩,⟨⟨Z680,(R (R Z4761 u8 8) u72 72),Z680,Z680⟩,⟨Z1519,(R (R Z6786 u44 44) u108 108),Z1519,Z1519⟩,⟨(R u64 Z2451 64),Z7438,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3412⟩,⟨⟨Z793,(R (R Z4857 u8 8) u72 72),Z793,Z793⟩,⟨Z1752,(R (R Z6925 u44 44) u108 108),Z1752,Z1752⟩,⟨(R Z2641 u123 123),(R (R Z7579 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4024 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z5261,Z1029,Z1029⟩,⟨(R u120 Z2054 120),(R (R Z7102 u21 21) u85 85),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R Z7777 u44 44) u108 108),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4528,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5691,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R (R Z7346 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3207 u128 128)⟩,⟨⟨Z706,(R (R Z4786 u8 8) u72 72),Z706,Z706⟩,⟨Z1544,(R (R Z6813 u21 21) u85 85),Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z7465,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3475⟩,⟨⟨Z822,(R (R Z4883 u8 8) u72 72),Z822,Z822⟩,⟨Z1812,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z1812,Z1812⟩,⟨(R u120 Z2680 120),(R (R Z7599 u21 21) u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4970,Z908,Z908⟩,⟨(R Z1870 u108 108),Z7012,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7625 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4134,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1140,(R Z5375 u36 36),Z1140,Z1140⟩,⟨Z2160,Z7147,Z2160,Z2160⟩,⟨(R u121 Z2976 121),(R (R Z7824 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4672,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1446,Z6720,Z1446,Z1446⟩,⟨Z2401,(R (R Z7378 u44 44) u108 108),Z2401,Z2401⟩,(R u64 Z3276 64)⟩,⟨⟨Z742,(R (R Z4810 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1590 91),Z6852,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R (R Z7498 u21 21) u85 85),Z2574,Z2574⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5116,Z930,Z930⟩,⟨(R (R u101 Z1904 101) u102 102),Z7062,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2784,(R (R Z7716 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z322 u8 8),Z4260,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5417,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2222 u123 123),Z7170,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3112 57)⟩,⟨⟨Z668,(R (R Z4746 u8 8) u72 72),Z668,Z668⟩,⟨Z1506,Z6765,Z1506,Z1506⟩,⟨Z2432,(R (R Z7412 u21 21) u85 85),Z2432,Z2432⟩,Z3372⟩,⟨⟨Z771,(R (R Z4836 u8 8) u72 72),Z771,Z771⟩,⟨(R (R Z1658 u88 88) u128 128),Z6881,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2594,Z7540,Z2594,Z2594⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3998 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z5175,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R (R Z7088 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2840 120),(R (R Z7752 u44 44) u108 108),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u10 Z460 10),Z4404,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1351,Z5507,Z1351,Z1351⟩,⟨Z2325,Z7318,Z2325,Z2325⟩,(R u64 Z3173 64)⟩,⟨⟨(R u10 Z684 10),(R (R Z4766 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1527,(R (R Z6793 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2470,Z7442,Z2470,Z2470⟩,Z3420⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1760 u102 102),Z6938,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2646 u123 123),(R (R Z7585 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4038 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1037 u88 88),Z5318,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2093 121),Z7119,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z7782,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4548,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z5735,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,Z7350,Z2362,Z2362⟩,Z3211⟩,⟨⟨Z713,(R (R Z4790 u8 8) u72 72),Z713,Z713⟩,⟨Z1548,Z6829,Z1548,Z1548⟩,⟨(R u121 Z2532 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3491⟩,⟨⟨(R Z827 u72 72),(R (R Z4888 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1817,(R (R Z6968 u21 21) u85 85),Z1817,Z1817⟩,⟨Z2687,(R (R Z7606 u21 21) u85 85),Z2687,Z2687⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R (R Z4896 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1851,Z6987,Z1851,Z1851⟩,⟨Z2693,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4048 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1106 24),Z5345,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2109 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7798 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4564 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1420,(R Z5774 u36 36),Z1420,Z1420⟩,⟨Z2374,Z7357,Z2374,Z2374⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z721,(R (R Z4797 u8 8) u72 72),Z721,Z721⟩,⟨Z1553,Z6837,Z1553,Z1553⟩,⟨Z2551,Z7477,Z2551,Z2551⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,Z5072,Z914,Z914⟩,⟨(R u37 Z1885 37),(R (R Z7019 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7691,Z2758,Z2758⟩⟩,⟨⟨Z247,(R Z4150 u36 36),Z247,Z247⟩,⟨(R (R Z1145 u85 85) u88 88),Z5383,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),(R (R Z7154 u44 44) u108 108),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2981 121),Z7833,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,(R (R Z4733 u8 8) u72 72),Z640,Z640⟩,⟨(R (R Z1494 u85 85) u89 89),Z6729,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2411,Z7388,Z2411,Z2411⟩,Z3317⟩,⟨⟨Z753,(R (R (R Z4816 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z6863 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z7522,Z2582,Z2582⟩,Z3596⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z3978 u8 8) u72 72),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z935,Z5139,Z935,Z935⟩,⟨(R u37 Z1962 37),Z7072,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2804 u102 102),Z7728,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z347 u72 72),Z4322,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5443,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u37 Z2291 37),(R (R Z7300 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z673,(R (R Z4753 u8 8) u72 72),Z673,Z673⟩,⟨Z1511,Z6771,Z1511,Z1511⟩,⟨(R u64 Z2438 64),(R (R Z7417 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3380⟩,⟨⟨Z776,(R (R (R Z4849 u8 8) u36 36) u72 72),Z776,Z776⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u59 59),(R (R Z7550 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4008 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1001 24),Z5184,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z2000 101),Z7093,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2888 120),Z7759,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4476 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5596,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2342,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2342,Z2342⟩,Z3194⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1537,Z6803,Z1537,Z1537⟩,⟨(R Z2485 u128 128),Z7448,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3449⟩,⟨⟨Z807,(R (R (R Z4867 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨Z1782,Z6949,Z1782,Z1782⟩,⟨Z2662,(R (R Z7591 u21 21) u85 85),Z2662,Z2662⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R (R Z4903 u8 8) u72 72),Z887,Z887⟩,⟨Z1860,(R (R Z6994 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u37 Z2706 37),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z188 u72 72),Z4072,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1110 24),Z5356,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u10 Z2124 10),Z7134,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2951 57),Z7808,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4648,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1424 91),Z5806,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),(R (R Z7363 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3263 u123 123)⟩,⟨⟨Z725,(R (R Z4801 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1565 27),Z6842,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2558,(R (R Z7491 u21 21) u85 85),Z2558,Z2558⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z5079,Z922,Z922⟩,⟨(R u101 Z1896 101),Z7025,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7699,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z4186,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1158 24),Z5400,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2207,Z7159,Z2207,Z2207⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z648,(R (R Z4737 u8 8) u72 72),Z648,Z648⟩,⟨(R (R Z1499 u85 85) u89 89),Z6737,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2420,Z7401,Z2420,Z2420⟩,Z3339⟩,⟨⟨Z758,(R (R Z4823 u8 8) u72 72),Z758,Z758⟩,⟨(R u64 (R u24 Z1626 24) 64),(R (R Z6867 u44 44) u108 108),(R u64 (R u24 Z1626 24) 64),(R u64 (R u24 Z1626 24) 64)⟩,⟨Z2586,Z7526,Z2586,Z2586⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3986 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),Z5145,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),Z7077,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2830 u56 56),Z7737,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z352,Z4342,Z352,Z352⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5462,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u101 Z2310 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z677 10),(R (R Z4757 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1515,Z6777,Z1515,Z1515⟩,⟨(R u64 Z2445 64),(R (R Z7421 u21 21) u85 85),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3386⟩,⟨⟨Z784,(R (R Z4853 u8 8) u72 72),Z784,Z784⟩,⟨(R (R Z1734 u36 36) u38 38),Z6921,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2630,Z7559,Z2630,Z2630⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4016 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1008 24),Z5192,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7099 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7766,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4516 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1381 91),Z5636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),(R (R Z7329 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3204⟩,⟨⟨Z700,(R (R Z4783 u8 8) u72 72),Z700,Z700⟩,⟨Z1541,(R (R Z6810 u21 21) u85 85),Z1541,Z1541⟩,⟨(R u57 Z2499 57),(R (R Z7461 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3470⟩,⟨⟨Z815,(R (R Z4876 u8 8) u72 72),Z815,Z815⟩,⟨Z1800,(R (R Z6960 u21 21) u85 85),Z1800,Z1800⟩,⟨Z2677,(R (R Z7595 u21 21) u85 85),Z2677,Z2677⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,Z4959,Z904,Z904⟩,⟨Z1867,(R (R Z7009 u44 44) u108 108),Z1867,Z1867⟩,⟨(R Z2722 u21 21),(R (R Z7621 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z192 u72 72),Z4094,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z5370,Z1115,Z1115⟩,⟨(R u10 Z2136 10),Z7140,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2973 121),(R (R Z7820 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4666,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1428 91),Z6713,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,Z7373,Z2389,Z2389⟩,(R u64 Z3270 64)⟩,⟨⟨Z729,(R (R Z4805 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1584 91),Z6846,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2570,(R (R Z7495 u21 21) u85 85),Z2570,Z2570⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5085,Z927,Z927⟩,⟨(R u101 Z1901 101),(R (R Z7055 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2780 120),(R (R Z7713 u44 44) u108 108),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4226,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5411,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7165,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z660,(R (R Z4742 u8 8) u72 72),Z660,Z660⟩,⟨Z1503,Z6744,Z1503,Z1503⟩,⟨Z2429,Z7406,Z2429,Z2429⟩,Z3353⟩,⟨⟨Z765,(R (R Z4827 u8 8) u72 72),Z765,Z765⟩,⟨(R (R Z1654 u88 88) u128 128),Z6874,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2590,Z7533,Z2590,Z2590⟩,Z3633⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z3994 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z971 91),(R Z5154 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1986 101),Z7084,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2836 120),(R (R Z7749 u44 44) u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u25 25),Z5492,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2317 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3158⟩,⟨⟨Z681,(R (R Z4762 u8 8) u72 72),Z681,Z681⟩,⟨Z1520,Z6787,Z1520,Z1520⟩,⟨(R u64 Z2455 64),Z7439,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3413⟩,⟨⟨Z796,(R (R Z4858 u8 8) u72 72),Z796,Z796⟩,⟨Z1753,Z6926,Z1753,Z1753⟩,⟨(R Z2642 u123 123),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4026 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,Z5314,Z1030,Z1030⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z7103 u21 21) u85 85),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u57 Z2926 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4536,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5714 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2356,Z7347,Z2356,Z2356⟩,(R Z3208 u128 128)⟩,⟨⟨Z707,(R (R Z4787 u8 8) u72 72),Z707,Z707⟩,⟨Z1545,(R (R Z6814 u21 21) u85 85),Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z7466,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3483⟩,⟨⟨(R Z824 u72 72),(R (R Z4884 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1813,(R (R Z6965 u21 21) u85 85),Z1813,Z1813⟩,⟨(R u120 Z2684 120),(R (R Z7600 u21 21) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z4980,Z909,Z909⟩,⟨(R u37 Z1878 37),Z7013,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),(R (R Z7628 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4136,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1141,(R Z5376 u36 36),Z1141,Z1141⟩,⟨(R Z2164 u108 108),Z7148,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7825 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4722,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1469 u21 21) u25 25),Z6721,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2403,(R (R Z7379 u44 44) u108 108),Z2403,Z2403⟩,(R u64 Z3277 64)⟩,⟨⟨Z747,(R (R Z4811 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1591 91),(R (R Z6856 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,(R (R Z7499 u21 21) u85 85),Z2577,Z2577⟩,Z3586⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3881,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z931,Z5124,Z931,Z931⟩,⟨Z1958,Z7064,Z1958,Z1958⟩,⟨(R u120 Z2790 120),Z7718,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4276 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u24 Z1202 24),Z5431,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2276,(R (R Z7294 u21 21) u85 85),Z2276,Z2276⟩,(R u57 Z3117 57)⟩,⟨⟨Z669,(R (R Z4748 u8 8) u72 72),Z669,Z669⟩,⟨Z1507,(R (R Z6766 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2433,(R (R Z7413 u21 21) u85 85),Z2433,Z2433⟩,Z3373⟩,⟨⟨Z772,(R (R Z4838 u8 8) u72 72),Z772,Z772⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6886,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2597,(R (R Z7546 u44 44) u108 108),Z2597,Z2597⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4000 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z5176,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),Z7089,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2841 120),Z7754,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4432 u36 36),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5508,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2329,(R (R Z7321 u21 21) u85 85),Z2329,Z2329⟩,(R u64 Z3174 64)⟩,⟨⟨Z685,(R (R Z4767 u8 8) u72 72),Z685,Z685⟩,⟨Z1528,Z6795,Z1528,Z1528⟩,⟨Z2476,Z7444,Z2476,Z2476⟩,Z3441⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1761 u102 102),(R (R Z6939 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R (R Z7586 u21 21) u85 85),Z2647,Z2647⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4040 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1038 u88 88),Z5320,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2096 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z7783,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4550,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z5736,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,Z7351,Z2365,Z2365⟩,(R u64 Z3219 64)⟩,⟨⟨Z717,(R (R Z4792 u8 8) u72 72),Z717,Z717⟩,⟨Z1549,(R (R Z6832 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2537,(R (R Z7471 u44 44) u108 108),Z2537,Z2537⟩,Z3495⟩,⟨⟨(R Z828 u72 72),(R (R Z4889 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1845,(R (R Z6969 u21 21) u85 85),Z1845,Z1845⟩,⟨Z2688,(R (R Z7607 u21 21) u85 85),Z2688,Z2688⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),(R (R Z4897 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1854,Z6988,Z1854,Z1854⟩,⟨Z2697,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z176,Z4052,Z176,Z176⟩,⟨(R u24 Z1107 24),Z5346,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2112,Z7131,Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R (R Z7800 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4568 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R Z5776 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u102 102),Z7358,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z722 u74 74),(R (R Z4798 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1554 27),Z6839,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z7483,Z2553,Z2553⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z916,Z5073,Z916,Z916⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7020 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2762,Z7693,Z2762,Z2762⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4152 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1148,Z5384,Z1148,Z1148⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7155 u44 44) u108 108),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2982 121),Z7837,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,(R (R Z4734 u8 8) u72 72),Z642,Z642⟩,⟨(R (R Z1495 u85 85) u89 89),Z6732,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2412,Z7393,Z2412,Z2412⟩,Z3319⟩,⟨⟨Z754,(R (R Z4817 u8 8) u72 72),Z754,Z754⟩,⟨Z1606,(R (R Z6864 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2583,Z7523,Z2583,Z2583⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3980 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z5140,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),Z7074,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R (R Z7734 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z348 u72 72),Z4326,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5452,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u37 Z2294 37),Z7301,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z674,(R (R Z4754 u8 8) u72 72),Z674,Z674⟩,⟨Z1512,(R (R Z6772 u44 44) u108 108),Z1512,Z1512⟩,⟨Z2439,(R (R Z7418 u21 21) u85 85),Z2439,Z2439⟩,Z3382⟩,⟨⟨Z777,(R (R Z4850 u8 8) u72 72),Z777,Z777⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6895,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2621,Z7552,Z2621,Z2621⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z5186,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2011,(R (R Z7096 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u120 Z2891 120),Z7761,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u10 Z478 10),Z4506,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5599,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2345,(R (R Z7326 u21 21) u85 85),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u10 Z690 10),(R (R Z4776 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1538,(R (R Z6807 u21 21) u85 85),Z1538,Z1538⟩,⟨(R (R Z2486 u108 108) u128 128),Z7449,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3463⟩,⟨⟨Z809,(R (R Z4869 u8 8) u72 72),Z809,Z809⟩,⟨(R Z1787 u36 36),(R (R Z6952 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7592 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z4910,Z896,Z896⟩,⟨Z1863,Z6995,Z1863,Z1863⟩,⟨(R u37 Z2708 37),(R (R Z7618 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z189 u72 72),Z4078,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1111 24),(R Z5363 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u10 Z2126 10),Z7135,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2954 57),Z7809,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4652,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1425 91),Z5850,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2381 u102 102),Z7365,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3265 64)⟩,⟨⟨Z726,(R (R Z4802 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1570 27),Z6843,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2560,(R (R Z7492 u21 21) u85 85),Z2560,Z2560⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z5081,Z924,Z924⟩,⟨(R u101 Z1897 101),Z7032,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7701,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z290,Z4204,Z290,Z290⟩,⟨(R Z1174 u21 21),Z5401,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2211,Z7160,Z2211,Z2211⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z651,(R (R Z4738 u8 8) u72 72),Z651,Z651⟩,⟨Z1500,Z6738,Z1500,Z1500⟩,⟨Z2421,Z7403,Z2421,Z2421⟩,Z3341⟩,⟨⟨Z759,(R (R Z4824 u8 8) u72 72),Z759,Z759⟩,⟨Z1635,Z6869,Z1635,Z1635⟩,⟨Z2587,Z7528,Z2587,Z2587⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3988 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z5146,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),Z7078,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2831 u56 56),Z7742,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4358,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5463,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u101 Z2311 101),Z7309,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1517,Z6782,Z1517,Z1517⟩,⟨(R u64 Z2449 64),Z7434,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3388⟩,⟨⟨Z787,(R (R Z4854 u8 8) u72 72),Z787,Z787⟩,⟨(R (R Z1735 u36 36) u38 38),Z6922,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2632,Z7564,Z2632,Z2632⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4021 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z5205,Z1018,Z1018⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R Z7769 u44 44) u108 108),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u10 Z484 10),Z4524,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1387 91),Z5656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),(R (R Z7330 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3205 u128 128)⟩,⟨⟨Z701,(R (R Z4784 u8 8) u72 72),Z701,Z701⟩,⟨Z1542,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1542,Z1542⟩,⟨(R u57 Z2503 57),Z7462,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3472⟩,⟨⟨Z816,(R (R Z4880 u8 8) u72 72),Z816,Z816⟩,⟨Z1801,(R (R Z6961 u21 21) u85 85),Z1801,Z1801⟩,⟨(R u120 Z2678 120),(R (R Z7597 u21 21) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4964,Z906,Z906⟩,⟨(R Z1868 u108 108),Z7010,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z7623 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z193 u72 72),Z4130,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1138,Z5372,Z1138,Z1138⟩,⟨(R u10 Z2137 10),Z7141,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2974 121),(R (R Z7821 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4668,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),Z6716,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,Z7374,Z2392,Z2392⟩,(R u64 Z3271 64)⟩,⟨⟨Z733,(R (R Z4806 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1585 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2571,(R (R Z7496 u21 21) u85 85),Z2571,Z2571⟩,Z3577⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3866,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z928,Z5086,Z928,Z928⟩,⟨(R u101 Z1902 101),Z7058,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2781 120),(R (R Z7714 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4250,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5415,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7167,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z3106 57)⟩,⟨⟨Z665,(R (R Z4744 u8 8) u72 72),Z665,Z665⟩,⟨Z1504,Z6745,Z1504,Z1504⟩,⟨Z2430,Z7407,Z2430,Z2430⟩,Z3357⟩,⟨⟨Z768,(R (R Z4829 u8 8) u72 72),Z768,Z768⟩,⟨(R (R Z1656 u88 88) u128 128),Z6878,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2591,Z7534,Z2591,Z2591⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z3995 u8 8) u72 72),Z88,Z88⟩,⟨(R u91 Z973 91),Z5165,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1987 101),Z7085,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 Z2837 120),(R (R Z7750 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4372,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,Z5498,Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z7315,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3167⟩,⟨⟨(R u10 Z682 10),(R (R Z4763 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1524,Z6788,Z1524,Z1524⟩,⟨Z2463,Z7440,Z2463,Z2463⟩,Z3415⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1754,(R (R Z6933 u21 21) u85 85),Z1754,Z1754⟩,⟨(R Z2644 u123 123),(R (R Z7582 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4028 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5315,Z1031,Z1031⟩,⟨(R u57 Z2067 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7779 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z541 91),Z4542,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),(R Z5715 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,Z7348,Z2359,Z2359⟩,Z3209⟩,⟨⟨Z711,(R (R Z4788 u8 8) u72 72),Z711,Z711⟩,⟨Z1546,(R (R Z6815 u21 21) u85 85),Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R Z7468 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3486⟩,⟨⟨(R Z825 u72 72),(R (R Z4886 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1814,(R (R Z6966 u21 21) u85 85),Z1814,Z1814⟩,⟨(R u120 Z2685 120),(R (R Z7601 u21 21) u85 85),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z5003,Z910,Z910⟩,⟨(R u37 Z1879 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7630 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4140,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7149,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7827 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4726,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1470 u25 25),(R (R Z6724 u44 44) u108 108),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2404,(R (R Z7380 u44 44) u108 108),Z2404,Z2404⟩,(R u64 Z3280 64)⟩,⟨⟨Z749,(R (R Z4812 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1592 91),Z6857,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2579,Z7512,Z2579,Z2579⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5125,Z932,Z932⟩,⟨(R u37 Z1959 37),Z7068,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2792 120),Z7719,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4286,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1203 24),Z5432,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z2278 37),Z7296,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z670,(R (R Z4749 u8 8) u72 72),Z670,Z670⟩,⟨Z1508,Z6768,Z1508,Z1508⟩,⟨Z2434,(R (R Z7414 u21 21) u85 85),Z2434,Z2434⟩,Z3375⟩,⟨⟨Z773,(R (R Z4842 u8 8) u72 72),Z773,Z773⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6888 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,(R (R Z7547 u44 44) u108 108),Z2600,Z2600⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4002 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z5177,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),Z7090,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2845,Z7755,Z2845,Z2845⟩⟩,⟨⟨(R u10 Z466 10),Z4436,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R Z1355 u89 89),Z5579,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2335,(R (R Z7322 u21 21) u85 85),Z2335,Z2335⟩,Z3178⟩,⟨⟨Z686,(R (R Z4769 u8 8) u72 72),Z686,Z686⟩,⟨Z1530,Z6796,Z1530,Z1530⟩,⟨(R (R Z2482 u108 108) u128 128),Z7445,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3443⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1762,Z6940,Z1762,Z1762⟩,⟨Z2649,(R (R Z7588 u21 21) u85 85),Z2649,Z2649⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4042 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1040 u88 88),Z5325,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2100 121),Z7122,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7787,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4552,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z5737,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z7353,Z2367,Z2367⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z718 u74 74),(R (R Z4793 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1550,Z6833,Z1550,Z1550⟩,⟨Z2541,(R (R Z7472 u44 44) u108 108),Z2541,Z2541⟩,Z3539⟩,⟨⟨(R Z829 u72 72),(R (R Z4891 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1847,Z6982,Z1847,Z1847⟩,⟨(R u120 Z2690 120),(R (R Z7608 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3805,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4901 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1856,Z6990,Z1856,Z1856⟩,⟨Z2700,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z182,Z4054,Z182,Z182⟩,⟨(R u24 Z1108 24),Z5352,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2117,Z7132,Z2117,Z2117⟩,⟨(R u57 Z2949 57),Z7803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,(R Z4572 u36 36),Z560,Z560⟩,⟨(R u91 Z1422 91),(R Z5780 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u102 102),Z7359,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z723 u74 74),(R (R Z4799 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1558 27),Z6840,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,Z7486,Z2554,Z2554⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,Z5077,Z920,Z920⟩,⟨(R u101 Z1894 101),Z7022,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z7695,Z2771,Z2771⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4156,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1154 24),Z5388,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,(R (R Z7156 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2998,Z7849,Z2998,Z2998⟩⟩,⟨⟨Z643,(R (R Z4735 u8 8) u72 72),Z643,Z643⟩,⟨(R Z1496 u89 89),Z6734,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2415,(R (R Z7398 u21 21) u85 85),Z2415,Z2415⟩,Z3322⟩,⟨⟨Z755,(R (R Z4819 u8 8) u72 72),Z755,Z755⟩,⟨(R u24 Z1620 24),(R (R Z6865 u44 44) u108 108),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2584,(R (R Z7524 u44 44) u108 108),Z2584,Z2584⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3982 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z5141,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R (R Z7075 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z7735,Z2824,Z2824⟩⟩,⟨⟨(R Z349 u72 72),Z4328,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5457,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u101 Z2304 101),Z7302,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z675,(R (R Z4755 u8 8) u72 72),Z675,Z675⟩,⟨Z1513,Z6774,Z1513,Z1513⟩,⟨(R u64 Z2443 64),(R (R Z7419 u21 21) u85 85),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3384⟩,⟨⟨Z781,(R (R Z4851 u8 8) u72 72),Z781,Z781⟩,⟨Z1712,Z6899,Z1712,Z1712⟩,⟨Z2623,Z7554,Z2623,Z2623⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5190,Z1005,Z1005⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7097 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2897 120),Z7763,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u10 Z479 10),Z4510,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R (R Z7327 u21 21) u85 85),Z2348,Z2348⟩,Z3202⟩,⟨⟨Z691,(R (R Z4777 u8 8) u72 72),Z691,Z691⟩,⟨Z1539,(R (R Z6808 u21 21) u85 85),Z1539,Z1539⟩,⟨(R (R Z2487 u108 108) u128 128),Z7450,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3465⟩,⟨⟨Z810,(R (R Z4874 u8 8) u72 72),Z810,Z810⟩,⟨(R Z1788 u36 36),Z6953,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7593 u21 21) u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z898,Z4937,Z898,Z898⟩,⟨(R Z1865 u108 108),Z6999,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 Z2712 37),(R (R Z7619 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4084 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1112,Z5366,Z1112,Z1112⟩,⟨Z2134,(R (R Z7138 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R (R Z7818 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z596,Z4656,Z596,Z596⟩,⟨(R u91 Z1426 91),Z5851,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R (R Z7370 u44 44) u108 108),Z2382,Z2382⟩,(R u64 Z3267 64)⟩,⟨⟨Z727,(R (R (R Z4803 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨(R u27 Z1572 27),Z6844,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2563,(R (R Z7493 u21 21) u85 85),Z2563,Z2563⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z925,Z5082,Z925,Z925⟩,⟨(R u101 Z1898 101),Z7034,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2778 u38 38),(R (R Z7705 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z4210,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,Z5402,Z1193,Z1193⟩,⟨Z2214,Z7161,Z2214,Z2214⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z654,(R (R Z4740 u8 8) u72 72),Z654,Z654⟩,⟨Z1501,(R (R Z6741 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2424,(R (R Z7404 u44 44) u108 108),Z2424,Z2424⟩,Z3351⟩,⟨⟨Z760,(R (R Z4825 u8 8) u72 72),Z760,Z760⟩,⟨Z1644,Z6870,Z1644,Z1644⟩,⟨Z2588,Z7529,Z2588,Z2588⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3990 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z5147,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),Z7080,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2833 120),Z7744,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4362,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1307,Z5482,Z1307,Z1307⟩,⟨(R u101 Z2313 101),Z7310,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z679,(R (R Z4759 u8 8) u72 72),Z679,Z679⟩,⟨Z1518,Z6783,Z1518,Z1518⟩,⟨Z2450,(R (R Z7437 u44 44) u108 108),Z2450,Z2450⟩,Z3390⟩,⟨⟨Z790,(R (R Z4856 u8 8) u72 72),Z790,Z790⟩,⟨(R Z1737 u38 38),Z6924,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,(R (R Z7578 u21 21) u85 85),Z2639,Z2639⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4022 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5206,Z1025,Z1025⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7101 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R Z7776 u44 44) u108 108),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u27 Z518 27),Z4526,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z7343,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3206 u128 128)⟩,⟨⟨Z705,(R (R Z4785 u8 8) u72 72),Z705,Z705⟩,⟨Z1543,(R (R Z6812 u21 21) u85 85),Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z7463,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3473⟩,⟨⟨Z819,(R (R Z4882 u8 8) u72 72),Z819,Z819⟩,⟨Z1811,(R (R Z6962 u21 21) u85 85),Z1811,Z1811⟩,⟨(R u120 Z2679 120),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4965,Z907,Z907⟩,⟨(R Z1869 u108 108),Z7011,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z7624 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4132,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1139,(R Z5373 u36 36),Z1139,Z1139⟩,⟨Z2148,(R (R Z7145 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z2975 121),(R (R Z7823 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4670,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R (R Z6718 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2395,(R (R Z7377 u44 44) u108 108),Z2395,Z2395⟩,(R u64 Z3274 64)⟩,⟨⟨Z739,(R (R Z4808 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1586 91),Z6850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,(R (R Z7497 u21 21) u85 85),Z2573,Z2573⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z5100,Z929,Z929⟩,⟨(R u101 Z1903 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2783 120),(R (R Z7715 u44 44) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R (R Z1197 u85 85) u88 88),Z5416,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7168,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z3110 57)⟩,⟨⟨Z666,(R (R Z4745 u8 8) u72 72),Z666,Z666⟩,⟨Z1505,Z6764,Z1505,Z1505⟩,⟨Z2431,Z7408,Z2431,Z2431⟩,Z3359⟩,⟨⟨Z770,(R (R Z4831 u8 8) u72 72),Z770,Z770⟩,⟨(R (R Z1657 u88 88) u128 128),Z6879,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2593,(R (R Z7539 u44 44) u108 108),Z2593,Z2593⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3996 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z5171,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1988 101),Z7086,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2839 120),(R (R Z7751 u44 44) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4400,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1348,Z5506,Z1348,Z1348⟩,⟨(R u101 Z2322 101),Z7317,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u10 Z683 10),(R (R Z4765 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1526,Z6789,Z1526,Z1526⟩,⟨Z2465,Z7441,Z2465,Z2465⟩,Z3417⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1759 u102 102),Z6935,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2645 u123 123),(R (R Z7584 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u8 8) u72 72),Z141,Z141⟩,⟨Z1035,Z5316,Z1035,Z1035⟩,⟨(R u57 Z2070 57),Z7118,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4546,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z5730,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,Z7349,Z2361,Z2361⟩,(R Z3210 u128 128)⟩,⟨⟨Z712,(R (R (R Z4789 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨Z1547,(R (R Z6816 u21 21) u85 85),Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3489⟩,⟨⟨Z826,(R (R Z4887 u8 8) u72 72),Z826,Z826⟩,⟨Z1815,(R (R Z6967 u21 21) u85 85),Z1815,Z1815⟩,⟨(R u120 Z2686 120),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z5065,Z911,Z911⟩,⟨(R u37 Z1880 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),Z7688,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4142,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5379 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7152 u44 44) u108 108),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7828 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨Z1476,Z6726,Z1476,Z1476⟩,⟨Z2406,(R (R Z7381 u44 44) u108 108),Z2406,Z2406⟩,(R u64 Z3283 64)⟩,⟨⟨Z751,(R (R Z4813 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1596 91),Z6858,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,Z7513,Z2580,Z2580⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3891,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z5127,Z933,Z933⟩,⟨(R u37 Z1960 37),(R (R Z7069 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2794 120),Z7721,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z326,Z4288,Z326,Z326⟩,⟨(R u24 Z1206 24),Z5436,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2284 37),Z7297,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z671,(R (R Z4750 u8 8) u72 72),Z671,Z671⟩,⟨Z1509,Z6769,Z1509,Z1509⟩,⟨Z2435,(R (R Z7415 u21 21) u85 85),Z2435,Z2435⟩,Z3376⟩,⟨⟨Z774,(R (R Z4846 u8 8) u72 72),Z774,Z774⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6890,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2615 u59 59),(R (R Z7548 u44 44) u108 108),(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4004 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z5178,Z989,Z989⟩,⟨(R u101 Z1998 101),Z7091,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z7756,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z471 10),Z4444,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5587,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2336,(R (R Z7323 u21 21) u85 85),Z2336,Z2336⟩,Z3192⟩,⟨⟨Z687,(R (R Z4770 u8 8) u72 72),Z687,Z687⟩,⟨Z1532,(R (R Z6799 u44 44) u108 108),Z1532,Z1532⟩,⟨(R Z2483 u108 108),(R (R Z7446 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3446⟩,⟨⟨Z804,(R (R (R Z4865 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R Z1763 u102 102),Z6941,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,(R (R Z7589 u21 21) u85 85),Z2651,Z2651⟩,Z3721⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4044 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1041 u88 88),Z5328,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2102 121),Z7124,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),Z7791,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4556 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z5745,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R (R Z7355 u44 44) u108 108),Z2368,Z2368⟩,Z3251⟩,⟨⟨(R Z719 u74 74),(R (R Z4794 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1551,Z6835,Z1551,Z1551⟩,⟨Z2544,Z7474,Z2544,Z2544⟩,Z3545⟩,⟨⟨Z830,(R (R Z4893 u8 8) u72 72),Z830,Z830⟩,⟨Z1848,(R (R Z6985 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u120 Z2691 120),(R (R Z7609 u21 21) u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30746 ok30746)
