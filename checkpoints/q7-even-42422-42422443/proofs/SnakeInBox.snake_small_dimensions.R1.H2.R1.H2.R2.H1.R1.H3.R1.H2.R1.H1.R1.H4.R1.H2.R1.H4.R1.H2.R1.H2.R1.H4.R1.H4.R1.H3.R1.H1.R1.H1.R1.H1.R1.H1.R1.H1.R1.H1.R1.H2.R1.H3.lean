import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117306057544056471560) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 122056528871456) (lf 57727112224777) (lf 57727112224777)) (lf 1540282755446358038) (lf 3260687)) (node (node (lf 94568470126724) (lf 8560009903114404757516) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 8781641061171104284708) (lf 855780697969049742) (lf 855780697969049742)) (lf 1876069) (lf 3391829)) (node (node (lf 51129505521691) (lf 87970459942926) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451705688218) (lf 122057602613296) (lf 137451705688218) (lf 137451705688218)) (lf 139104127590573) (lf 123155906297886)) (node (node (lf 53328528777241) (lf 90170288537626) (lf 53328528777241) (lf 53328528777241)) (node (lf 178126521409540) (lf 9445732879214366670928) (lf 178126521409540) (lf 178126521409540)) (lf 141304224653533) (lf 116558836432926))) (node (node (node (lf 2483134469) (lf 7231970428395444469768) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 8117504229121800667168) (lf 128104447385737) (lf 128104447385737)) (lf 68725718556701) (lf 3490079)) (node (node (lf 12147957907) (lf 127552744914956) (lf 12147957907) (lf 12147957907)) (node (lf 864788446912544936) (lf 130854501072956) (lf 864788446912544936) (lf 864788446912544936)) (lf 130307766132901) (lf 3457381)) (node (node (lf 14832345243) (lf 1163278) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472861) (lf 114361826410556) (lf 139101174472861) (lf 139101174472861)) (lf 2007267) (lf 1425454)) (node (node (lf 1306097770557636643) (lf 7231916395095520575514) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 15637995657) (lf 8560289170271767347292) (lf 15637995657) (lf 15637995657)) (lf 1153061709118554302) (lf 123158187999296))) (node (node (node (lf 1543626759) (lf 120955406614536) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 1343524) (lf 59926672416781) (lf 59926672416781)) (lf 69825498701855) (lf 3391797)) (node (node (lf 5838659603) (lf 8191237151226128269324) (lf 5838659603) (lf 5838659603)) (node (lf 1515687) (lf 120960238452816) (lf 1515687) (lf 1515687)) (lf 13208337187768711561254) (lf 3424627)) (node (node (lf 52229017165851) (lf 107761669537806) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325087) (lf 129755526299716) (lf 12819325087) (lf 12819325087)) (lf 16712114357) (lf 123159664394326)) (node (node (lf 125906229469349) (lf 107762474844186) (lf 125906229469349) (lf 125906229469349)) (lf 1712271) (lf 141304359002305) (lf 76974940848136))) (node (node (node (lf 1188972292462395396) (lf 78074720927756) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846773498580074636) (lf 8191237164420267802660) (lf 846773498580074636) (lf 846773498580074636)) (lf 70925010214945) (lf 3260741)) (node (node (lf 12416393353) (lf 8560289126291302236172) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 127558247841886) (lf 12416622761) (lf 12416622761)) (lf 16712016101) (lf 3277185)) (node (node (lf 105014166282383) (lf 8560280120191559106574) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 127556637229126) (lf 141300197744801) (lf 141300197744801)) (lf 140754200363192) (lf 94568200896536)) (node (node (lf 11342766215) (lf 8560289133987883630618) (lf 11342766215) (lf 11342766215)) (lf 6107619411) (lf 3318163) (lf 6936669400828223897608)))) (node (node (node (node (lf 1161947396767268868) (lf 96766150443016) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 89464347826477860678582308) (lf 7674638256163890004000) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211594469526) (lf 3375385)) (node (node (lf 148437156880390) (lf 90169349013516) (lf 148437156880390) (lf 148437156880390)) (node (lf 8781505959783715618958) (lf 1441840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 59930430971973) (lf 3473751)) (node (node (lf 33537319477261) (lf 8707583856803861233678) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 140749300564016) (lf 68723570860061) (lf 68723570860061)) (lf 138554371768492) (lf 139648580960286)) (node (node (lf 10625756967207516209176) (lf 103364428267546) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125358554259588) (lf 127558113624156) (lf 125358554259588) (lf 125358554259588)) (lf 139104127525053) (lf 126455112319016))) (node (node (node (lf 1122437) (lf 8707709954294892953608) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 122056528871456) (lf 128105521160329) (lf 128105521160329)) (lf 12839492374438441811996) (lf 3195173)) (node (node (lf 12147957893) (lf 7231916387398939181068) (lf 12147957893) (lf 12147957893)) (node (lf 105564995961000) (lf 120959433146436) (lf 105564995961000) (lf 105564995961000)) (lf 134705543946405) (lf 3506535)) (node (node (lf 10805813389) (lf 129751902421006) (lf 10805813389) (lf 10805813389)) (node (lf 4362592315) (lf 129754989428796) (lf 4362592315) (lf 4362592315)) (lf 1859795) (lf 136351522422836)) (node (node (lf 124255955353763) (lf 8560081968405024210970) (lf 124255955353763) (lf 124255955353763)) (node (lf 15638077577) (lf 8781713156148537688168) (lf 15638077577) (lf 15638077577)) (lf 2105473) (lf 138552693194836))) (node (node (node (lf 4765048839) (lf 130851011411976) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 129753378816036) (lf 59927477723149) (lf 59927477723149)) (lf 12913288357932669026334) (lf 3473719)) (node (node (lf 10671546503) (lf 8191246158425383026700) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 140751448047696) (lf 1368215) (lf 1368215)) (lf 1044962122311188646) (lf 3424633)) (node (node (lf 52228882915351) (lf 8781532962685419290638) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 8560280149878373056580) (lf 17114325151) (lf 17114325151)) (lf 16443547861) (lf 1835104)) (node (node (lf 8412526040113757855906) (lf 108861986488346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1958111) (lf 141304224751841) (lf 8190984947447971807240))) (node (node (node (lf 10268778629) (lf 8559928838321111941132) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763625100) (lf 8560181053094384680996) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 141302345474209) (lf 3211591)) (node (node (lf 17044376608787) (lf 6936669404126758780942) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526425) (lf 140753058660456) (lf 12953526425) (lf 12953526425)) (lf 1117020816129425576) (lf 94568469331996)) (node (node (lf 105014032031887) (lf 8781713106670514438158) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197728417) (lf 8707863110767084290118) (lf 141300197728417) (lf 141300197728417)) (lf 16980598971) (lf 9371657643955939688476)) (node (node (lf 11745419399) (lf 90170691190816) (lf 11745419399) (lf 11745419399)) (lf 51132995625029) (lf 3211529) (lf 8781343808202534502408)))) (node (node (node (node (lf 1204359) (lf 1114120) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 103364830920736) (lf 97318121824393) (lf 97318121824393)) (lf 8255152219) (lf 3162395)) (node (node (lf 95668115988614) (lf 96766418878476) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416622121) (lf 129754184122416) (lf 35737416622121) (lf 35737416622121)) (lf 64328745918533) (lf 3277149)) (node (node (lf 10478164998020239958042) (lf 8117306060842591354894) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557187765) (lf 8707908134668730171440) (lf 106115557187765) (lf 106115557187765)) (lf 69826438324271) (lf 123156845821996)) (node (node (lf 106113677893785) (lf 1261594) (lf 106113677893785) (lf 106113677893785)) (node (lf 179227241013254) (lf 127558247841886) (lf 179227241013254) (lf 179227241013254)) (lf 9335178535360133824700) (lf 117659287601196))) (node (node (node (lf 11074117765) (lf 107761266884616) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 8560280130087163756576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 123160135106716) (lf 3375405)) (node (node (lf 954848893111255172) (lf 7305757406889440149516) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12685090997) (lf 130855037943876) (lf 12685090997) (lf 12685090997)) (lf 9003056068993060733092) (lf 3244397)) (node (node (lf 121506840682637) (lf 96766553096206) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341883) (lf 108864805060676) (lf 8523341883) (lf 8523341883)) (lf 8121131093) (lf 139650460008506)) (node (node (lf 55528357437477) (lf 7305757414586021543962) (lf 55528357437477) (lf 55528357437477)) (lf 127556637982856) (lf 70927023808577) (lf 139653010145376))) (node (node (node (lf 13355786375) (lf 9445723832432693313544) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 8117360116132747804708) (lf 130304007577765) (lf 130304007577765)) (lf 70925010329693) (lf 3522875)) (node (node (lf 31338296188937) (lf 122055186694156) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639465) (lf 1933420) (lf 3825639465) (lf 3825639465)) (lf 66527500755045) (lf 3187075)) (node (node (lf 86440483642843358226989070) (lf 9445669792535699652622) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 70922862567473) (lf 8781650085962545086532) (lf 70922862567473) (lf 70922862567473)) (lf 1693423836756607080) (lf 1867876)) (node (node (lf 8412526040113757855876) (lf 122056126218266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1712209) (lf 1157564759124410592) (lf 78074452492296))) (node (node (node (lf 147336437276676) (lf 6936669403027247153164) (lf 147336437276676) (lf 147336437276676)) (node (lf 61026184060943) (lf 120957285662756) (lf 61026184060943) (lf 61026184060943)) (lf 9445746397716005126304) (lf 3195211)) (node (node (lf 10404369013426501156891) (lf 8117261024846317568014) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 8255299691) (lf 125354795368476)) (node (node (lf 8191210140627843104918) (lf 87971265249306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 127557308317776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70926889492573) (lf 8265105201110486532124)) (node (node (lf 1384489) (lf 8191093047033168429088) (lf 1384489) (lf 1384489)) (lf 121510330785989) (lf 3195149) (lf 8560009900915381501960)))) (node (node (node (node (lf 1089541) (lf 130851011411976) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 107762877497376) (lf 97318121808009) (lf 97318121808009)) (lf 51133398294557) (lf 3375389)) (node (node (lf 1269907) (lf 114358605185036) (lf 1269907) (lf 1269907)) (node (lf 1369129474381414440) (lf 1540156) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 128108474425509) (lf 3342687)) (node (node (lf 103914654638235) (lf 96766553096206) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021045) (lf 8560172059089269456956) (lf 139100906021045) (lf 139100906021045)) (lf 139654017630382) (lf 136350985551916)) (node (node (lf 8265006124671624773784) (lf 129752707727386) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15637995717) (lf 129757942218856) (lf 15637995717) (lf 15637995717)) (lf 69826438225983) (lf 138550143057966))) (node (node (node (lf 13221798021) (lf 8117459179931387346952) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 103365099356196) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 3506479)) (node (node (lf 954862087519273092) (lf 7305793435686459179020) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443154597) (lf 120959567364166) (lf 16443154597) (lf 16443154597)) (lf 61029942616135) (lf 3309935)) (node (node (lf 14832607389) (lf 8117414147233648443406) (lf 14832607389) (lf 14832607389)) (node (lf 12953575599) (lf 8560226106682844512324) (lf 12953575599) (lf 12953575599)) (lf 7852564533) (lf 139650862661696)) (node (node (lf 99517413499043) (lf 8560136011600552755226) (lf 99517413499043) (lf 99517413499043)) (lf 22146793562) (lf 70926889394241) (lf 138553901154406))) (node (node (node (lf 13356032135) (lf 9445777875628221857800) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 7305793448880598712356) (lf 103915460010125) (lf 103915460010125)) (lf 70925010329633) (lf 3547567)) (node (node (lf 10268893321) (lf 140746884644876) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 127558113624156) (lf 3825541145) (lf 3825541145)) (lf 1621353597059760168) (lf 3383707)) (node (node (lf 105014166282395) (lf 129751902421006) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421873) (lf 8781713136357328388164) (lf 106115691421873) (lf 106115691421873)) (lf 140754200461544) (lf 2064508)) (node (node (lf 6912548903) (lf 8191345245313766752282) (lf 6912548903) (lf 6912548903)) (lf 22549364817) (lf 3162371) (lf 8559928836122088685576))) (node (node (node (lf 94568470126724) (lf 87970325725196) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 130852890460196) (lf 97318524477583) (lf 97318524477583)) (lf 7181492323) (lf 3244369)) (node (node (lf 102265185853586) (lf 6051252710184853962766) (lf 102265185853586) (lf 102265185853586)) (node (lf 138001394393243) (lf 108863462883376) (lf 138001394393243) (lf 138001394393243)) (lf 1639370194860933164) (lf 94568603549726)) (node (node (lf 18144022470681) (lf 90170288537626) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 8191345275000580702288) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141304224768237) (lf 126454307012636)) (node (node (lf 31339370061861) (lf 103364830920736) (lf 31339370061861) (lf 31339370061861)) (lf 14832804037) (lf 3326221) (lf 6936714436824497684488))))) (node (node (node (node (node (lf 155653) (lf 8707601867903835865096) (lf 155653) (lf 155653)) (node (lf 57728186064937) (lf 127554087092256) (lf 57728186064937) (lf 57728186064937)) (lf 1540278906820018198) (lf 3326223)) (node (node (lf 1171471) (lf 90169349013516) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 103365904662576) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 57731139264581) (lf 3490133)) (node (node (lf 33537051025421) (lf 8117288046444081840142) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 127555160834096) (lf 1548349) (lf 1548349)) (lf 16913375460) (lf 125354929586206)) (node (node (lf 10625756950164884652056) (lf 8117306067439661121562) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 178127595151364) (lf 9445777915210640457808) (lf 178127595151364) (lf 178127595151364)) (lf 141304224653501) (lf 138549069316126))) (node (node (node (lf 4630618117) (lf 103363220307976) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222793) (lf 8191291205416773091360) (lf 101716705222793) (lf 101716705222793)) (lf 12839492374438441861204) (lf 3277089)) (node (node (lf 14295441555) (lf 129751768203276) (lf 14295441555) (lf 14295441555)) (node (lf 864788446912544936) (lf 108864805060676) (lf 864788446912544936) (lf 864788446912544936)) (lf 128108474179749) (lf 3359079)) (node (node (lf 103914386186381) (lf 120955809267726) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 120958896275516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2007251) (lf 138550143057966)) (node (node (lf 11208532131) (lf 96767358402586) (lf 11208532131) (lf 11208532131)) (node (lf 15638077637) (lf 8707863122861712195676) (lf 15638077637) (lf 15638077637)) (lf 1153061709118423230) (lf 139650862661696))) (node (node (node (lf 2617368583) (lf 122054918258696) (lf 2617368583) (lf 2617368583)) (node (lf 33538124849165) (lf 120957285662756) (lf 33538124849165) (lf 33538124849165)) (lf 69825364418591) (lf 3359031)) (node (node (lf 5838725143) (lf 8560172032700990390284) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 122059750096976) (lf 1515671) (lf 1515671)) (lf 128108608643271) (lf 3473779)) (node (node (lf 18144022421519) (lf 8191237152325639897102) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325179) (lf 130855037943876) (lf 17114325179) (lf 17114325179)) (lf 16980549861) (lf 1753174)) (node (node (lf 125906229502117) (lf 8191237158922709663770) (lf 125906229502117) (lf 125906229502117)) (lf 1827015) (lf 141304358969569) (lf 6493884492663606050824))) (node (node (node (lf 1188972293469052934) (lf 7231763265011608305676) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025444) (lf 8781532974780047196196) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 141302345490653) (lf 3293509)) (node (node (lf 101715631349897) (lf 9445732841830971326476) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 129757271130206) (lf 12416622745) (lf 12416622745)) (lf 136904835899561) (lf 3309953)) (node (node (lf 122608365609119) (lf 8707854072781503954958) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557171377) (lf 129755660517446) (lf 106115557171377) (lf 106115557171377)) (lf 8389615675) (lf 7895918118056491204636)) (node (node (lf 15503532199) (lf 8707863086577828479002) (lf 15503532199) (lf 15503532199)) (lf 14430150867) (lf 3514795) (lf 84671522357256)))) (node (node (node (node (lf 1106053) (lf 103363220307976) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 96767761055776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 122060220711062) (lf 3408153)) (node (node (lf 148437157003279) (lf 8117306059743079727116) (lf 148437157003279) (lf 148437157003279)) (node (lf 1071961176664227982) (lf 120958090969136) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 59930430971941) (lf 3490135)) (node (node (lf 51129505521677) (lf 90169483231246) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221912093) (lf 8191345257408394657840) (lf 35738221912093) (lf 35738221912093)) (lf 138554371768492) (lf 94569274638376)) (node (node (lf 88521357631641) (lf 107762474844186) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 129757136912476) (lf 1630279) (lf 1630279)) (lf 9445872513900345131228) (lf 136350717116456))) (node (node (node (lf 11074084997) (lf 8781496930589865377800) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 127554087092256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139103322218709) (lf 3375401)) (node (node (lf 14295670937) (lf 96766418878476) (lf 14295670937) (lf 14295670937)) (node (lf 105564995944616) (lf 122058944790596) (lf 105564995944616) (lf 105564995944616)) (lf 9003074085041039229124) (lf 3539303)) (node (node (lf 12684894365) (lf 130851414065166) (lf 12684894365) (lf 12684894365)) (node (lf 4362592287) (lf 140750105870396) (lf 4362592287) (lf 4362592287)) (lf 137455329886418) (lf 123157785346106)) (node (node (lf 1351717) (lf 8707655920994969059354) (lf 1351717) (lf 1351717)) (lf 127557309087940) (lf 70927023841401) (lf 139652204838996))) (node (node (node (lf 9597689991) (lf 8191345235418162102280) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 130852890460196) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1144037465621446814) (lf 3506487)) (node (node (lf 7895918115861830975622) (lf 8781541968785162420236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465954029718) (lf 1802332) (lf 104465954029718) (lf 104465954029718)) (lf 1071984270166769830) (lf 3449251)) (node (node (lf 52228882915343) (lf 9445615749340171108366) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 8707854102468317904964) (lf 1581121) (lf 1581121)) (lf 16443547829) (lf 136354475212896)) (node (node (lf 8412490009117514285188) (lf 8117459189826991996954) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1826959) (lf 141304224751809) (lf 8559919828922833928200))) (node (node (node (lf 11342651529) (lf 9445372553860781031436) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 8781541981979301953572) (lf 1433647) (lf 1433647)) (lf 141302345375905) (lf 3227975)) (node (node (lf 32437673631771) (lf 7231817309306648477710) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 130857722298476) (lf 16711688377) (lf 16711688377)) (lf 7449976939) (lf 95667980976156)) (node (node (lf 122608365592731) (lf 87971265249306) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115288670369) (lf 9445732873716808532038) (lf 106115288670369) (lf 106115288670369)) (lf 17114816699) (lf 92369446043676)) (node (node (lf 15503581351) (lf 7674584212968361459744) (lf 15503581351) (lf 15503581351)) (lf 64327672045637) (lf 3227913) (lf 87970057289736)))) (node (node (node (node (lf 1335431) (lf 120955406614536) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 8117414157129253093408) (lf 128104984289447) (lf 128104984289447)) (lf 6241869851) (lf 3195163)) (node (node (lf 1204243) (lf 103363488743436) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879528) (lf 130853695766576) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 59930162274341) (lf 3342685)) (node (node (lf 85837127663781805736280076) (lf 8191093037137563779086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187757) (lf 7305793462074738245692) (lf 106115557187757) (lf 106115557187757)) (lf 69826438291503) (lf 125355869110316)) (node (node (lf 123708011454617) (lf 120956614574106) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503909063) (lf 129757271130206) (lf 15503909063) (lf 15503909063)) (lf 9445872510601273245884) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 8191237149027105013768) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 9445723845626832846880) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 138553499295900) (lf 3440941)) (node (node (lf 954862087519273106) (lf 103363488743436) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622757) (lf 140750642741316) (lf 12416622757) (lf 12416622757)) (lf 9003074083391570215076) (lf 3309933)) (node (node (lf 121508719763613) (lf 7231970431693979353102) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228243487) (lf 8117459212916736180292) (lf 4228243487) (lf 4228243487)) (lf 8121131061) (lf 123158187999296)) (node (node (lf 88255274414894044227608610) (lf 103364428267546) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 127557309087880) (lf 70927023611969) (lf 126459138850916))) (node (node (node (lf 10134610055) (lf 8781650052977196253192) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 7231970443788607258660) (lf 103915728511117) (lf 103915728511117)) (lf 53332690051105) (lf 3309885)) (node (node (lf 1261038684137005078) (lf 127552744914956) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543145) (lf 1949806) (lf 4362543145) (lf 4362543145)) (lf 57731273498665) (lf 3219847)) (node (node (lf 86441664369572614550798358) (lf 120955809267726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 70922862567457) (lf 9445732872617296904260) (lf 70922862567457) (lf 70922862567457)) (lf 13872528070710125199416) (lf 136354743648356)) (node (node (lf 1368103) (lf 127553684439066) (lf 1368103) (lf 1368103)) (lf 22549364817) (lf 1157564759124213952) (lf 6493893499862860808200))) (node (node (node (lf 147337511018500) (lf 8117261023746805940236) (lf 147337511018500) (lf 147337511018500)) (node (lf 61026049777679) (lf 122056797306916) (lf 61026049777679) (lf 61026049777679)) (lf 1153045214564843680) (lf 3342667)) (node (node (lf 837756402579759250) (lf 8191048001141289992206) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364871227) (lf 8117450194722365145136) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1941613) (lf 1277980)) (node (node (lf 8191210140627843104910) (lf 8117288053041151606810) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933595545776) (lf 129756331606096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 70926889492541) (lf 9371909845535072895004)) (node (node (lf 26940786663461) (lf 8560027928508030550048) (lf 26940786663461) (lf 26940786663461)) (lf 14832804051) (lf 3244301) (lf 8707583853505326350344)))) (node (node (node (node (lf 872488965) (lf 7231916385199915925512) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 8191237162221244547104) (lf 128104984289445) (lf 128104984289445)) (lf 68725987057749) (lf 3391773)) (node (node (lf 1728659) (lf 1146892) (lf 1728659) (lf 1728659)) (node (lf 106114751783085) (lf 120958896275516) (lf 106114751783085) (lf 106114751783085)) (lf 130307497681061) (lf 3514795)) (node (node (lf 121506840682651) (lf 103363622961166) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557138605) (lf 8781532987974186729532) (lf 106115557138605) (lf 106115557138605)) (lf 811091) (lf 138550008840236)) (node (node (lf 1008911880453079196) (lf 130852219371546) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13356277897) (lf 130857453863016) (lf 13356277897) (lf 13356277897)) (lf 14093889002893577404478) (lf 139649654702126))) (node (node (node (lf 1105927) (lf 8191246156226359771144) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 107763145932836) (lf 59926672416805) (lf 59926672416805)) (lf 53332690034719) (lf 3211569)) (node (node (lf 2080579607) (lf 7674728317161321299980) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675520925860) (lf 129755660517446) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 57731273252903) (lf 3482023)) (node (node (lf 121508719730829) (lf 8560136005003482988558) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 120959433146436) (lf 12953575583) (lf 12953575583)) (lf 16980582645) (lf 123159530176596)) (node (node (lf 125906229436579) (lf 8707709964190497603610) (lf 125906229436579) (lf 125906229436579)) (lf 1712327) (lf 70926620958785) (lf 138555109113976))) (node (node (node (lf 7305658333200028598407) (lf 8781713103371979554824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 7674728330355460833316) (lf 130304812884133) (lf 130304812884133)) (lf 70925010313297) (lf 3178821)) (node (node (lf 88520954929289) (lf 8191345237617185357836) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639529) (lf 129757136912476) (lf 8120639529) (lf 8120639529)) (lf 1621361843598311464) (lf 3441023)) (node (node (lf 122606352326811) (lf 130851414065166) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744829) (lf 114362497499206) (lf 141300197744829) (lf 141300197744829)) (lf 1153058410180968632) (lf 2080894)) (node (node (lf 6912598055) (lf 8560280126788628873242) (lf 6912598055) (lf 6912598055)) (lf 22549364817) (lf 3195139) (lf 8707502788712033533960))) (node (node (node (lf 10470137988) (lf 6936696424625011425292) (lf 10470137988) (lf 10470137988)) (node (lf 131403519221927) (lf 140748495257636) (lf 131403519221927) (lf 131403519221927)) (lf 15369789603) (lf 3260753)) (node (node (lf 1286173) (lf 87970459942926) (lf 1286173) (lf 1286173)) (node (lf 104466222637210) (lf 8781541988576371720240) (lf 104466222637210) (lf 104466222637210)) (lf 1639378441399517228) (lf 95668115193886)) (node (node (lf 35736342749213) (lf 6936714446720102334490) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602263833815416992) (lf 8560280156475442823248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139105067180253) (lf 136349911810076)) (node (node (lf 26940786647049) (lf 114359947362336) (lf 26940786647049) (lf 26940786647049)) (lf 16443482325) (lf 3162383) (lf 7231862342004387381256))))) (node (node (node (node (node (lf 286725) (lf 8781388844198808289288) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 129753110380576) (lf 57727649128457) (lf 57727649128457)) (lf 122060220809414) (lf 3358995)) (node (node (lf 1215997190170861574) (lf 6936714439023520940044) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071953480082833550) (lf 107763951239216) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 59930162520133) (lf 3359063)) (node (node (lf 51129237069837) (lf 8191075022739054264334) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 129754184122416) (lf 35738222026805) (lf 35738222026805)) (lf 15906668716) (lf 1294366)) (node (node (lf 10625756967207516225564) (lf 8191093043734633545754) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459221260487139332) (lf 9445804936808404729936) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 141304224522429) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 8117414143935113560072) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 9445669802431304302624) (lf 128105521225897) (lf 128105521225897)) (lf 12839366271999406669852) (lf 3326241)) (node (node (lf 12147990681) (lf 130851279847436) (lf 12147990681) (lf 12147990681)) (node (lf 97318457409704) (lf 114362363281476) (lf 97318457409704) (lf 97318457409704)) (lf 134706081079461) (lf 3408231)) (node (node (lf 121506572230797) (lf 122055320911886) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 122058407919676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2056419) (lf 105565196386356)) (node (node (lf 15235063971) (lf 8117360110635189665818) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 9445732885811436437596) (lf 14027366537) (lf 14027366537)) (lf 1153061708313116862) (lf 126458065109076))) (node (node (node (lf 4764852231) (lf 127552476479496) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 122056797306916) (lf 59927477723173) (lf 59927477723173)) (lf 12913288357932669026390) (lf 3408183)) (node (node (lf 10671562903) (lf 8781532961585907662860) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 127557308317776) (lf 1564839) (lf 1564839)) (lf 131407277777095) (lf 3252619)) (node (node (lf 34636831121423) (lf 8560172033800502018062) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819226783) (lf 140750642741316) (lf 12819226783) (lf 12819226783)) (lf 16980549845) (lf 139652339056726)) (node (node (lf 125906229436549) (lf 8707745992987516633114) (lf 125906229436549) (lf 125906229436549)) (lf 1958087) (lf 141304358969537) (lf 7231754255613330292744))) (node (node (node (lf 1188972293469052932) (lf 78074720927756) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062946280693858444) (lf 108862657576996) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123710025212065) (lf 3342661)) (node (node (lf 828750302635278472) (lf 9445777877827245113356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 129757942218856) (lf 16711622837) (lf 16711622837)) (lf 15638241449) (lf 1245208)) (node (node (lf 87421577519247) (lf 8781641049076476379150) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557105825) (lf 130855172161606) (lf 106115557105825) (lf 106115557105825)) (lf 8523833403) (lf 8264852999531353325596)) (node (node (lf 11745419427) (lf 8707908122574102265882) (lf 11745419427) (lf 11745419427)) (lf 117661972979858) (lf 3383707) (lf 8117261021547782684680)))) (node (node (node (node (lf 1204357) (lf 107761266884616) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 8117360113933724549152) (lf 97318121824421) (lf 97318121824421)) (lf 6376104027) (lf 3424537)) (node (node (lf 1215997190170861574) (lf 8191093036038052151308) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1450033) (lf 122057602613296) (lf 1450033) (lf 1450033)) (lf 64328477483077) (lf 3539287)) (node (node (lf 51131384602653) (lf 7231862345302922264590) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 8560280138883256778800) (lf 68723570745373) (lf 68723570745373)) (lf 1957999) (lf 1376296)) (node (node (lf 106113677910169) (lf 108861986488346) (lf 106113677910169) (lf 106113677910169)) (node (lf 179227241136199) (lf 130856648556636) (lf 179227241136199) (lf 179227241136199)) (lf 9445872513900345000124) (lf 138549740404776))) (node (node (node (lf 13221568645) (lf 7305793433487435923464) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 129753110380576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 139103322218653) (lf 3408169)) (node (node (lf 14295670941) (lf 8117360102938608271372) (lf 14295670941) (lf 14295670941)) (node (lf 1482805) (lf 127556503011396) (lf 1482805) (lf 1482805)) (lf 9003074085041039229092) (lf 3309929)) (node (node (lf 14832378013) (lf 140747018862606) (lf 14832378013) (lf 14832378013)) (node (lf 4228341807) (lf 8560280145480326545468) (lf 4228341807) (lf 4228341807)) (lf 8389599349) (lf 1523770)) (node (node (lf 55528088969251) (lf 8781442897289941483546) (lf 55528088969251) (lf 55528088969251)) (lf 114362498449544) (lf 70927023841345) (lf 136354475212896))) (node (node (node (lf 10134560903) (lf 8560280116893024223240) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 7231916400593078714404) (lf 103915728511141) (lf 103915728511141)) (lf 1843297) (lf 3522871)) (node (node (lf 1253401) (lf 8560226075896518934540) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1818718) (lf 1515577) (lf 1515577)) (lf 1071983720075411622) (lf 3473785)) (node (node (lf 52228882882575) (lf 108861181181966) (lf 52228882882575) (lf 52228882882575)) (node (lf 70922862583857) (lf 8781641078763290329156) (lf 70922862583857) (lf 70922862583857)) (lf 16443416757) (lf 138553498501216)) (node (node (lf 8412526037914533249156) (lf 8560226083593100328986) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1958031) (lf 141304224555201) (lf 8781280757807751200776))) (node (node (node (lf 756688309476966532) (lf 5903651734897633214476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189316623) (lf 114360215797796) (lf 26941189316623) (lf 26941189316623)) (lf 1153045214564942032) (lf 3342663)) (node (node (lf 50029859676187) (lf 7305604285601620901902) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 7231970450385677025328) (lf 12416524441) (lf 12416524441)) (lf 8255283307) (lf 116558702215196)) (node (node (lf 7010483411371519295630) (lf 6936696432321592819738) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695665) (lf 120960238452816) (lf 141300197695665) (lf 141300197695665)) (lf 139654890217658) (lf 95667980976156)) (node (node (lf 15503515783) (lf 90170691190816) (lf 15503515783) (lf 15503515783)) (lf 1531287651155091538) (lf 3326217) (lf 7674566185375712411656)))) (node (node (node (node (lf 1335443) (lf 127552476479496) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 8560136014899087638560) (lf 128104447402121) (lf 128104447402121)) (lf 6376087579) (lf 3277083)) (node (node (lf 1234031379621265427) (lf 107761535320076) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1369129474381430828) (lf 107764756545596) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 64328208785445) (lf 3162463)) (node (node (lf 10805813403) (lf 8560027918612425900046) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472891) (lf 107764756545596) (lf 139101174472891) (lf 139101174472891)) (lf 1648386740300103726) (lf 126455380754476)) (node (node (lf 864779649745649816) (lf 122056126218266) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15503777927) (lf 130856782774366) (lf 15503777927) (lf 15503777927)) (lf 2089087) (lf 136350985551916))) (node (node (node (lf 1351813) (lf 8781532959386884407304) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 9445732852826087604256) (lf 1417261) (lf 1417261)) (lf 138553297895580) (lf 3440943)) (node (node (lf 954862087250788484) (lf 8117414146134136815628) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685058213) (lf 114362497499206) (lf 12685058213) (lf 12685058213)) (lf 9003074085041038983332) (lf 3342701)) (node (node (lf 12684861581) (lf 7305757407988951777294) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 8117504248913009967172) (lf 8523341871) (lf 8523341871)) (lf 8389566517) (lf 1572928)) (node (node (lf 88255274414894044227608580) (lf 8117414153830718210074) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 127557309071496) (lf 70926889590881) (lf 136354743648356))) (node (node (node (lf 11208351879) (lf 9445732839631948070920) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 103365099356196) (lf 130304812916909) (lf 130304812916909)) (lf 70925010329681) (lf 3350935)) (node (node (lf 1261038683667218440) (lf 129751768203276) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543129) (lf 2097280) (lf 4362543129) (lf 4362543129)) (lf 66527500754985) (lf 3416479)) (node (node (lf 88521357615255) (lf 122055320911886) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862469153) (lf 8781695121958818873412) (lf 70922862469153) (lf 70922862469153)) (lf 1693423836756607032) (lf 1884262)) (node (node (lf 2751782947) (lf 129752707727386) (lf 2751782947) (lf 2751782947)) (lf 22549364817) (lf 1157564758855778496) (lf 6936615357632695353352))) (node (node (node (lf 147337511141389) (lf 8191048000041778364428) (lf 147337511141389) (lf 147337511141389)) (node (lf 61027123585039) (lf 127554355527716) (lf 61027123585039) (lf 61027123585039)) (lf 1153045214430625952) (lf 3178833)) (node (node (lf 86871888846994) (lf 8559982882616152113166) (lf 86871888846994) (lf 86871888846994)) (node (lf 11585104751533025091610) (lf 8191237171017337569328) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 68726792478765) (lf 136349911810076)) (node (node (lf 8191210140627843072142) (lf 8560009910810986151962) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933595545760) (lf 130855843250256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70926889361469) (lf 123155772080156)) (node (node (lf 22542605918217) (lf 8707601881097975398432) (lf 22542605918217) (lf 22542605918217)) (lf 14295916741) (lf 3260685) (lf 9445453616455050592264)))) (node (node (node (node (lf 2483101701) (lf 96766150443016) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 108862389141536) (lf 101716168319113) (lf 101716168319113)) (lf 53332555767837) (lf 3408159)) (node (node (lf 10403111059) (lf 120955675049996) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 127555966140476) (lf 106114751783081) (lf 106114751783081)) (lf 125909316706469) (lf 3375461)) (node (node (lf 10537361549) (lf 107761669537806) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 108864268189756) (lf 106115557138589) (lf 106115557138589)) (lf 1666398940121808978) (lf 105564793733166)) (node (node (lf 1008911880453079192) (lf 140747824168986) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15638077639) (lf 140753058660456) (lf 15638077639) (lf 15638077639)) (lf 14093889002893577273406) (lf 116560715481146))) (node (node (node (lf 1006706695) (lf 8560226073697495678984) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 108862657576996) (lf 33538393350157) (lf 33538393350157)) (lf 69825498701911) (lf 3309873)) (node (node (lf 5838675991) (lf 107761535320076) (lf 5838675991) (lf 5838675991)) (node (lf 1396149973103722518) (lf 140750776959046) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 61029808365639) (lf 3359091)) (node (node (lf 1302559) (lf 8707709957593427836942) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 122058944790596) (lf 17114341567) (lf 17114341567)) (lf 16712114405) (lf 1736788)) (node (node (lf 99517413531813) (lf 8781496940485470027802) (lf 99517413531813) (lf 99517413531813)) (lf 1827025) (lf 14167680482238421467232) (lf 139654889193596))) (node (node (node (lf 1122313) (lf 9445795890026731372552) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 107763145932836) (lf 130303739076749) (lf 130303739076749)) (lf 53332555735073) (lf 3195205)) (node (node (lf 10805780617) (lf 8560280119092047478796) (lf 10805780617) (lf 10805780617)) (node (lf 8120639513) (lf 130856648556636) (lf 8120639513) (lf 8120639513)) (lf 1621361843598295080) (lf 3506559)) (node (node (lf 88521357582479) (lf 140747018862606) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691323553) (lf 120959567364166) (lf 106115691323553) (lf 106115691323553)) (lf 140754200461496) (lf 138555109113976)) (node (node (lf 11342766243) (lf 8781641055673546145818) (lf 11342766243) (lf 11342766243)) (lf 5839167571) (lf 3227907) (lf 6051225685288554807304))) (node (node (node (lf 11543879812) (lf 87970325725196) (lf 11543879812) (lf 11543879812)) (node (lf 105015240155279) (lf 8191345250811324891172) (lf 105015240155279) (lf 105015240155279)) (lf 15504007331) (lf 3293521)) (node (node (lf 18143888236557) (lf 6936696425724523053070) (lf 18143888236557) (lf 18143888236557)) (node (lf 137451705696443) (lf 114361021104176) (lf 137451705696443) (lf 137451705696443)) (lf 13429788191944845590572) (lf 116558836432926)) (node (node (lf 53328528793629) (lf 7231862351899992031258) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 9445723872015111913552) (lf 1613893) (lf 1613893)) (lf 139105067180221) (lf 138548935098396)) (node (node (lf 57727649128485) (lf 1310752) (lf 57727649128485) (lf 57727649128485)) (lf 16443416773) (lf 3211535) (lf 7674584199774221926408))))) (node (node (node (node (node (lf 155655) (lf 9445471630853560107016) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 140748226822176) (lf 57728185999369) (lf 57728185999369)) (lf 122060220809366) (lf 3391763)) (node (node (lf 148436083138566) (lf 7231862344203410636812) (lf 148436083138566) (lf 148436083138566)) (node (lf 1071961176731410574) (lf 114361021104176) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 55531981545509) (lf 3408215)) (node (node (lf 51131384569883) (lf 8560009904213916385294) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 130853695766576) (lf 33539064438813) (lf 33539064438813)) (lf 16913375404) (lf 136350046027806)) (node (node (lf 10625756967207516225560) (lf 96767358402586) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15369674949) (lf 122060555403356) (lf 15369674949) (lf 15369674949)) (lf 139104664527069) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 8560136001704948105224) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 120957017227296) (lf 128104984289417) (lf 128104984289417)) (lf 12839492374438441861148) (lf 3359011)) (node (node (lf 14295474329) (lf 140746884644876) (lf 14295474329) (lf 14295474329)) (node (lf 105564995961004) (lf 1605700) (lf 105564995961004) (lf 105564995961004)) (lf 130307497435301) (lf 3457383)) (node (node (lf 121508719730843) (lf 127552879132686) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 127555966140476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056403) (lf 1474612)) (node (node (lf 15235080355) (lf 8191147086930162090010) (lf 15235080355) (lf 15235080355)) (node (lf 15637979273) (lf 8707908158857985982556) (lf 15637979273) (lf 15637979273)) (lf 1148555359906676926) (lf 136353669906516))) (node (node (node (lf 4764917767) (lf 129751499767816) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 127554355527716) (lf 59926403915789) (lf 59926403915789)) (lf 12913153249393756520478) (lf 3424567)) (node (node (lf 14429659287) (lf 108861046964236) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 129756331606096) (lf 1564823) (lf 1564823)) (lf 1071984270166999206) (lf 3375481)) (node (node (lf 52229017165839) (lf 8707745986390446866446) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325167) (lf 8191345268403510935620) (lf 17114325167) (lf 17114325167)) (lf 16980549813) (lf 126458870415456)) (node (node (lf 6641602578041397330052) (lf 8781532969282489057306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630351) (lf 141304358772929) (lf 76974940848136))) (node (node (node (lf 10268778631) (lf 8190993956846249820172) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877965025420) (lf 8117459195324550135844) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 123709890896033) (lf 3162439)) (node (node (lf 1269787) (lf 84671925010446) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 130857453863016) (lf 12953526441) (lf 12953526441)) (lf 16712016041) (lf 92369446043676)) (node (node (lf 122606218076311) (lf 8707908115977032499214) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197728433) (lf 140750776959046) (lf 141300197728433) (lf 141300197728433)) (lf 17114833147) (lf 86871887822876)) (node (node (lf 15503515811) (lf 8781713113267584204826) (lf 15503515811) (lf 15503515811)) (lf 1744981) (lf 3178761) (lf 8707556831907562078216)))) (node (node (node (node (lf 1335429) (lf 114358336749576) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8191147090228696973344) (lf 92919941079177) (lf 92919941079177)) (lf 6241869907) (lf 3490073)) (node (node (lf 11745353871) (lf 8781388846397831544844) (lf 11745353871) (lf 11745353871)) (node (lf 26941189365801) (lf 127555160834096) (lf 26941189365801) (lf 26941189365801)) (lf 57731139018789) (lf 3195229)) (node (node (lf 51131384569869) (lf 90169483231246) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899516968988) (lf 8707854091473201627184) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 61030076833839) (lf 138549740404776)) (node (node (lf 123708011454623) (lf 114359544709146) (lf 123708011454623) (lf 123708011454623)) (node (lf 179226167271430) (lf 140752253354076) (lf 179226167271430) (lf 179226167271430)) (lf 9445872513899808129212) (lf 116559775957036))) (node (node (node (lf 1155205) (lf 7674728314962298044424) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 8191345248612301635616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 138553499295956) (lf 3457321)) (node (node (lf 810733705035399300) (lf 7231970430594467725324) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1387172460931514421) (lf 129755526299716) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8707908163813707907236) (lf 3195245)) (node (node (lf 103914654638221) (lf 7231916388498450808846) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341791) (lf 8781641074365243818044) (lf 4228341791) (lf 4228341791)) (lf 8121131109) (lf 136351925076026)) (node (node (lf 55528357404707) (lf 7231970438291049119770) (lf 55528357404707) (lf 55528357404707)) (lf 1044949476048404616) (lf 70927023808609) (lf 138553498501216))) (node (node (node (lf 11208302727) (lf 8707854069482969071624) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 96768029491236) (lf 97318390243469) (lf 97318390243469)) (lf 53332690051153) (lf 3359035)) (node (node (lf 18143619768329) (lf 120955675049996) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543157) (lf 1900648) (lf 4362543157) (lf 4362543157)) (lf 1908841) (lf 3506553)) (node (node (lf 52231030431759) (lf 8560181040999756775438) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221944865) (lf 8560289157077627813956) (lf 35738221944865) (lf 35738221944865)) (lf 2039929) (lf 139653010145376)) (node (node (lf 8412526040113556504708) (lf 120956614574106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1071978771065127054) (lf 141303956119745) (lf 5682236760618164142088))) (node (node (node (lf 1155085) (lf 84671790792716) (lf 1155085) (lf 1155085)) (node (lf 61027123601455) (lf 8560226089090658467876) (lf 61027123601455) (lf 61027123601455)) (lf 1013431976714698912) (lf 3162443)) (node (node (lf 10404368998033204142098) (lf 84671925010446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 103365904662576) (lf 16711622825) (lf 16711622825)) (lf 7449960547) (lf 123155772080156)) (node (node (lf 8191075032088930599054) (lf 7231844337501482516506) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197630113) (lf 122059750096976) (lf 141300197630113) (lf 141300197630113)) (lf 2072701) (lf 102265050841116)) (node (node (lf 8486285992611741450374) (lf 8117306070738196004896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1531287650685304900) (lf 3178765) (lf 8117288043145546956808)))) (node (node (node (node (lf 89070240841860) (lf 129751499767816) (lf 89070240841860) (lf 89070240841860)) (node (lf 101716705222821) (lf 8707709967489032486944) (lf 101716705222821) (lf 101716705222821)) (lf 1810525) (lf 3326235)) (node (node (lf 1237139) (lf 108861046964236) (lf 1237139) (lf 1237139)) (node (lf 1369129474381430824) (lf 108864268189756) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 88521223397517) (lf 8707601871202370748430) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399665325) (lf 8117450201319434911804) (lf 103916399665325) (lf 103916399665325)) (lf 1648386740300070958) (lf 1409068)) (node (node (lf 1008894837821505688) (lf 127553684439066) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14027382981) (lf 140752387571806) (lf 14027382981) (lf 14027382981)) (lf 70927023726687) (lf 105564793733166))) (node (node (node (lf 1613957) (lf 108860778528776) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 96768029491236) (lf 33538393350181) (lf 33538393350181)) (lf 1135030266232471708) (lf 3457327)) (node (node (lf 954862087519223940) (lf 8560136003903971360780) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16443220149) (lf 1622086) (lf 16443220149) (lf 16443220149)) (lf 1892455) (lf 3285391)) (node (node (lf 14832345229) (lf 103363622961166) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 8191291225207982391364) (lf 12953575611) (lf 12953575611)) (lf 7852564565) (lf 136352327729216)) (node (node (lf 99517145063587) (lf 8191201130125690634266) (lf 99517145063587) (lf 99517145063587)) (lf 876635) (lf 70926889590849) (lf 136354877866086))) (node (node (node (lf 13355901063) (lf 8707908112678497615880) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 8781496945983028166692) (lf 130304007577741) (lf 130304007577741)) (lf 53332689952801) (lf 3408193)) (node (node (lf 10805780631) (lf 130851279847436) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 122060555403356) (lf 8120705081) (lf 8120705081)) (lf 66527500738601) (lf 3359103)) (node (node (lf 88521357615247) (lf 127552879132686) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268288241712) (lf 9445777908613570691140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1693419988130267192) (lf 2031736)) (node (node (lf 3154452519) (lf 130852219371546) (lf 3154452519) (lf 3154452519)) (lf 2752593) (lf 1157563659344150720) (lf 78074452492296))) (node (node (node (lf 1206988891270258692) (lf 8559982881516640485388) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11142328850567662002214) (lf 129753378816036) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6913040483) (lf 3211601)) (node (node (lf 102265051635858) (lf 8707556835206096961550) (lf 102265051635858) (lf 102265051635858)) (node (lf 105016045559963) (lf 8781532981377116962864) (lf 105016045559963) (lf 105016045559963)) (lf 1639378441399517284) (lf 138548935098396)) (node (node (lf 1318945) (lf 8707583863400931000346) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 140751448047696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68726792364093) (lf 9371954881531346681884)) (node (node (lf 57727112241161) (lf 9445471644047699640352) (lf 57727112241161) (lf 57727112241161)) (lf 134705007206597) (lf 3293453) (lf 90169080578056)))) (node (node (node (node (lf 4630585349) (lf 8117360100739585015816) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 114359947362336) (lf 128105521160357) (lf 128105521160357)) (lf 68725987057693) (lf 3440927)) (node (node (lf 14161240211) (lf 122055186694156) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 129754989428796) (lf 106114751766697) (lf 106114751766697)) (lf 130307766132933) (lf 3391845)) (node (node (lf 12684861595) (lf 114358739402766) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 8117459208518689669180) (lf 139101174472885) (lf 139101174472885)) (lf 2056437) (lf 123156980039726)) (node (node (lf 1008911880453062808) (lf 6936768489915630878746) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14027382921) (lf 140753461313646) (lf 14027382921) (lf 14027382921)) (lf 1153061709118554334) (lf 138550948364346))) (node (node (node (lf 4764803079) (lf 8707800026287440527368) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 114360215797796) (lf 59927477755949) (lf 59927477755949)) (lf 53332690001951) (lf 3375413)) (node (node (lf 2080563219) (lf 8117450174931155845132) (lf 2080563219) (lf 2080563219)) (node (lf 1564857) (lf 1704016) (lf 1564857) (lf 1564857)) (lf 13208364209916567371814) (lf 3391859)) (node (node (lf 18144022454287) (lf 8781496933888400261134) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325103) (lf 127556503011396) (lf 12819325103) (lf 12819325103)) (lf 16712114389) (lf 138552693194836)) (node (node (lf 125905692598437) (lf 7305793443383040573466) (lf 125905692598437) (lf 125905692598437)) (lf 1958097) (lf 14167680482238421270592) (lf 6051162634893771505672))) (node (node (node (lf 1188963496369373188) (lf 6051171644292049518604) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 8117450188125295378468) (lf 130304812884109) (lf 130304812884109)) (lf 70925010313249) (lf 3227973)) (node (node (lf 12416458905) (lf 8707854071681992327180) (lf 12416458905) (lf 12416458905)) (node (lf 12953526453) (lf 140752253354076) (lf 12953526453) (lf 12953526453)) (lf 16712016103) (lf 3539327)) (node (node (lf 122606352326807) (lf 8191345238716696985614) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744817) (lf 122059079008326) (lf 141300197744817) (lf 141300197744817)) (lf 136905574121656) (lf 139654889193596)) (node (node (lf 11745435815) (lf 9445723842328297963546) (lf 11745435815) (lf 11745435815)) (lf 5704933395) (lf 3252619) (lf 84671522357256))) (node (node (node (lf 11544002701) (lf 8117288045344570212364) (lf 11544002701) (lf 11544002701)) (node (lf 131404458762415) (lf 8707854084876131860516) (lf 131404458762415) (lf 131404458762415)) (lf 126459139874978) (lf 3342673)) (node (node (lf 33537319477275) (lf 7231844330904412749838) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451571470490) (lf 120958090969136) (lf 137451571470490) (lf 137451571470490)) (lf 1639378441399468076) (lf 117658348077086)) (node (node (lf 53328528793625) (lf 7305649328194964455450) (lf 53328528793625) (lf 53328528793625)) (node (lf 178127595274309) (lf 8560289163674697580624) (lf 178127595274309) (lf 178127595274309)) (lf 141304224719085) (lf 139648446742556)) (node (node (lf 31338833158153) (lf 120957017227296) (lf 31338833158153) (lf 31338833158153)) (lf 1098999269653364932) (lf 3244303) (lf 90169080578056))))))
set_option maxRecDepth 524288 in
private def p20628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185630a8601010d31f62b884fe98f712a41c14c7998ce01b263bc21b055531d601e8bc498e30dbc0ca4c5786de0672628c115185d30e611382a88dbf068c00b43f587ea14aa328c6510dbd2ffe01b838897a313ec1db84269777045436240df806a037a436c4b907211b8e015821900d91b861ae8c708db3006c03846d581ba21b2369c03707f20e22368c03d010d1b3e06b8c388d9700f404446c5813202c2361c07300020222360c56b06860bf235fc14b17fe1aee00380868d6f005405746a18422088c165469f807a17bc5d880888d37006c367465980462f421abc23f18ad0ca619483568cab045462846518cb2194228ec6cb0a39191e36586468c2f195430b46038caa180a1dcc6d30771002636980088c531b4c314468b8d361a2a341c69b0d051a5e35d86a08d2b1b5435f45db8daa176a338c6d50d3d186e36a861a83431b640d040958db20252337c6970dc5194e34b86528cd71adc37045dd8d8a1772325c6c50cd5189e36886268bb31b442ec46498da21a5228ec6c10a391916361851c877319c41dc46278cde0ee215ec64b0579181e32482bc8c0b191415e41a18c4e068204ac6050129176e30380948013176c00445dd8bba00222ecc5d900110bbe1778bba983b0f9c21840df8596037c15980ae895319742f443f780720fdc254838880a70374439822304223074029819498e709e416546b98d2e1ae214ec5970a29014e60e835d053a0b2c029809098cb03746324c7186d6319a637c035039531b6011824709262f42635c5e90bfa017c04380cd027a065a633c04d18cd31a61ae827f0551319e02782ca98cb319405846cf984e017c16c86ce98cb0044036458f8b1e0822631c38317c613e2630c131187d31760118c5c98bf006c62e45ed8caa17b262ec3d718b719dc62cc5f100e128e61238a38942715dc21341d1807e309a0e4c1d1001e072245ac165059508a611482ca8c9b0af432c864c8c271b4c309487b802a02d2438c96d10f621c408088b492db25b407e810b136925b6509810512d9315e120889298ab17a42f8c6d30be1314e1aa8b2a91b7314c46d810710e9314e081810f13b131460ab8c2e92e715dc27d487f847e1c5a439c04b10db00a403647398e72042407f810d10e51ce639c810f020e21b239cc87f020625ca39bc57515b51cce39c87330b5e1cda627c34f05291afe35f851c989b00bc08e8099016d312e00981ca9893004c0e346218d361882623c02309122f42357c68f0ced019635786d30ced018e032800100c50db6062836c8c4b19543124681869e0612305c60b0d01311606680b098870d04620c56905f930fe013807a987b11442134c3b81c20b2a133c2670e2d30e606f82ca8bf319542fc4c37803e0e02311c6b70c4530d630686348d1f1b4c34746478c8e0af2619c691084d30c60868426985f026407a4c2d803601ca615c63d0cf930a62308b8e984f006c03046158d6e1852612c48b14b9308e0fe863a98432eb427d4c1f970e1174514463d8d2e18f25fdc02317f502060068080983b05740b082ca983707645d54c1988ba0f6a359c6970d65305e17680e497df0d0c5f74317862e0aec17d80350372026400b45fb8bf61b442f346738ce60ee260ac65d0ced304e0118c1180e6303e1ea8c0d8bf2195433f45eb8d8a17aa605c51f0ab9302636986ae980f19041574c0581d60bd2601c2c3057e05b236bc6d90dad3006177855a97ff10540a580ee97ef2fdc0394bfd8bfa1976369865c97f701c45fcc38117ef17e432a866497eb19ac36285fe97e71a5436886748c9f1b643274bf181860f742014bdb85de183a5ddc4e30ab528c60ef828a8d9f082415e8bbb0c551b360a982bd17b6187a364c5670b3d18be36a86808aaf155c06a420b85b6082a2f1c6cb0d91155e2f186ce8417082c0b9c5570c5e1aec366416f82de0b1c0b949db93b6237407e8a308c1b1b2c30646bd8d121a9e35d86a68caf1504172855a8c171b5430546098c12034a2f2c5e50d7a1472320c6570daa19025f7c56b0b45190e2f2864305791a8e0698685857a2eec304460f8a76156a2f1c5e30c1d164e51b8a91048e22422c7c6a30db218aa143c6d90d090a1614282c5050d131e096819e896b164c28f858e85ff15a417f44af83ce11f4263437b895e148425a437786f60afc1bb4bed825a0fe42184beb82622fa6019807a89571524255423185da08c25f3c1290d59029e05386ad805e01ea1b6c2e9031a03921afc36d06be0b2a2f0c5e10d592f9612e803100f92f8e358865f8d8a197a5f0c2e704622f7e162837297bb00bc09b807a8ac30bac2b04bdb8d96191a5ecc03300f92f5e28f852707fd18de127807c84671aec31b41e383c6132a116c22d058208ca5eac53d0ab118ee010823900e60a4c2f886d30c752f4e244801f07052f4603985df8be6177c32f83828beb17d4348c6b70d212f3e2498382979b124c012838297970074100806097930efc1e0828a978f01145e2c27101112f0e0fd8bc1807e01825dfc53b0ab92ef6200851d0d0e1b5435f46678da2199a31fc2bd0c7e2eee36c864297730ce41454bb784d60a925dac04501112ece2f78bb18da217ea5d7c0db059518463688610975b1acc34b85f68f6f0f74200478b8f6e134c3c54407818e101a112c22504260b2a1abc2cf060a0d5a5d5c477097d) (ReplayFast.packedGroup 6 0x34640304de987ae34646134de787ae34640e84c87804e01f25e0c03f1782321c4364de5825e094c03c4de3824a30fa6f0c09d02aa03d26efc12f00f1377608686809bb70ad40e34dd982560da41934dd7841e068c0e340b5812e036405a4dd58bea01d2252c2190555126e252849b0a55374e22783d89ba30ed41dd83b09b9f05143684d0b803e19dc33a86790cba199c2f58d0b0705191627584f10c89373669f8d7e9b97128412e85049b93097c03f4dc7869e0a62077c413020203ba6e2c10d08a610345094dc380460e026e0c03f072136fe2b784f69b7b09040394c1d81f63072647c4a10a151a4e2138c8f0d250d8e1b18217055536ee11a807c999b030c3db405780ae33326dcc6110bdd36de01e85ef0be62ec42f58089010e01846c58db581760ccc0eb82d90d4536ce01983889a5f34bc02f4db19a4a0f6243dc03510f6073a1f6c3dd07d936be17e80f69b5b19ec1ea4dab981e01c26d4c1b113e9369e07e8d4a85d30ba41ba4da5818e1022163c2c7057e0392668c00b19a1368e01a80b5002a07326d0c45707a9340e0148d0300d9367e0a586d0922f04e405949158a6215522c5c42b0a8a162a486cd9f121a245424489169b3f367c247849312cd367e4a3848b1289367609d80789b370b7405d86469b331c9c39a83050e59365e01c83889b2b00f469680609b272b946c8c249153931ee00f8c7b1b15363e1c18d8d982a0f526c5c01f00bd362601180729b0f04cc6c2c585086d1afe33a83d68c2318445d886be9b0717c46c0c67707ad35fe24483828bbf008c2ef4d7d808a30f26bdc03d01090236022808c9af313543bc4d7780462fdc1c04d75807a01826b9c03d187935c601a80ae9adf0a54688c63d1a2135b66238b709ad713ac3134c7f807a31fc2f74d69881a0ee26b3c5f30be2197c33b838107aa0f9c22684369acb01141c84d63804634c26b0c02719d9357e2cb84489843308403b4d5d86ca0a9a6adc11b01e93566022838e9aaf0374014835d06ca0dac6558c67012e326a6aac01b007a1b2c0438c2700be0ccc05d828f03ae1a6a6a9c0e1056202ba6a8c03f071d353e60a83809a9b04146a5c02300e1302e2d2859f057e302a6a4c01703ca0b2a6a3c3350b3535160058013039d350e098843089f3008424584f885eb159417a4d418176034a69fc65f0cf20f5a61ec3d71a4a02225e7c40d18791a1e2f985f10cbe2f3c34383829a7b00fc69dc86d1a7334541eb4d378216316c60c4637806218da343c03f0bd219a402f806107220b64343440f807e10342074cef99de30ba316c2090c5a125a067c03f003e17a4334867700be0e3c1ea80cf08ae06040388bfb0be618bc32f8537070519c61358bb48c5b19c431643fd805e04dc03c43f587fa0fd269ac11d185d02b601984a304360e2412781c9015a01e2699cd33181a3062699c01b1a63042c0384d2f9a320f52696cc7f0bcd056e08a815b185d34ae24f86d29a53086c12882aa87e30fc42954d279a420f52692c6030cfd348e31386749a4319d45d886d09a3f04fc0434d1d8cea0f4a68dc3d71a3317b433f4d178012176e2ed86049a17342c1c84cd5894e335268ac64b0cf1344e35784289a2319f41eb44f989f22eb40394d0f87ae30340394d0d88260ee2685c4d317812ff65fe838299f3152c67c4d098ade1422683c1f1054934162f680609a07004405a4d018cba0e0a67fc47b03ca06a267ec02509260e1267dc045010d311600f8381188a017a207c411081e007c1c7805f017a33ea622c3e7188933ee1c08383071e0e441f58477177933e60e182ba99ef09c40454cf581ee310c07a407b824a01ea679c57108be10a2678c3e7070133be1a080f699db095c03e447d83ce11f40d44ceb87ce197c1c04ce980520fe436980b1016e152c07082ba99cf0b2c0708872845313ac27c4215842a08a20b4c099002e068c165816904fa0242672c04b0dc532462298c9099c70484670c09901ed337e2f485f10db133760dd801699b7068c1654cd98282105407748b582d222d266bc0f702d2310266ac25103911a1e0ec858f183518be1ee840107da18bc3434cd38c9a1a3420087b7081e109230ac413027e18540774cd180260732667c0d10c47193434646018c461802362c1210d89333602c82ca9997051c0434cc9808a04fc07e8cc7810e2ecc0384cc5894e327a661c4a70da533061008bc0997f0b8c0724cbd807a017a65dc0230912177e2ef807099730e445fa8086996f097465ac03100f132ce11c8072994f15046534cad995a2ed2640c02b190132c60a5808a8a9b02bc2a680b0995f11a4219438d89720e32656c5fd0be201ca655c0af0162153415d4ca9805a129c12882190396004c06e806c89870694261847e994f0b942ae40b9802a072a059c0b9001a02ca652c47703b212fc29b8ca38d4a19c424b4ca1806a072c00a80b0993f09442824c9d8cba17ac645cc8b1859062e0a5808682bb012c0c5816102ba326e350806c993316042814c9784ae2f6234bc56f0a0515ae01c84a707110d0e1a1856b0b4d191624b86970c8932563538606992712042824c91881a10925d7c0e3175d323e2fc80709913123c6444c8d891e0e0a645c02303a206c41c14c89870612e432d86670721321e33385e6990b127c2824c838062093c03c4c81844201b263fcbb1010d)) (q (ReplayFast.packedGroup 6 0x8145e04f01834a005a537c493091229ba66cc0fd19b132960118dcc993b19dc33c8c9d19493bfe1f3848110f5191627786449dfb0b7c1654efb8902196277cc46107b5377e0188dde9d772afc75d805d06fa3bde1e383ac9deb0df41d64eeb9be62622765cbcd092609147754ebb9d76226c56888111dea0f2c7658acc9deb31845654ef380ca0f4a765c37d1ba619dc32e8bcd1d962902778c3d30cee19745e68a44842b2ebc10a4eef86f61d426efc2591bbd3bb611f857709fd3bae2bb8ecc837b06f405946838ade0f9c21b44d388b60f6a1f6c3ed0d06134a5f1c3c7075508760258be281c700ac071821c9dd3019427f4ecb809603745f1c3c71d9513f61c18be309f93b9e2758e2e9dcb04f47274ee38cce103c3134ee1802a35c276fc4eb07713b763458ccc977b0fac1f48bbc9d630ad409a8031016602dc066801500c607c47584da3867a16922c7c05f00c203340f88da281a3134c0ec80d10b1d3b6e22e8afe994b00fc00f86770cea19e4685865d0cce17ac61b83831b8232940304c4f9d7e29c2622cebf14811a1608e8099007e311223fc1a508fd06261a7810d1bee313c6ee818903f207cc13780bb0d093b6627584fa9daf08fc2bb8bd1821a2f4276ac0b7002a073a769c11d19c1328e23b8ca3097d1a0e34186a89da311341e94ebb9d762afa760c0e11d8113660f884d89d773aec44d4ecf882635aa75dcebb13f93b3633186b309fd3b2e64083aa9b1b36345e64ec98926318a75dc3cb17ba11bc75d4215842a01b2763c45d16153b1609a8078812f00a406c809701613b0e08f80f69d830acc6b840cb81b2025c0654eb782823ada75fcd3f1799318e2758c629d7b11bc5168ebb8e923ae622b8c1e922f0ad448b4eb781fe1a024b9c23f12e51096209810108490276062809d01e906161aa845903093ad62098c191d6735ac33a4eb184b2376a757c12508693ab604c811d01613aae04c811f1ae13aa619d837099bb04240c241c5838a337205cc00d017125b610b82b303911ce6037873912d93a9e1218a3e9d47008c0828ea31d4b17d403b4ea3882604142134ea1856a04ac193c365064d3a7e74f8103021e277274fc9bd020a2cba74ec3e307fd2fe65fc80769d333a645254e9b84fa05840484855889e116c42a4e9984862a8274bc0dd10e53a5612a8e938b12142a748c0231a1d3a3e3fa845b0fdd28d6227845b14693a3612a8e029a1700fc6854cd78132335c6174e8b9cca368243dc2b510f6072406681f100c53a2601f886c81e310540a080f09d0f117422b8ad6895300d40e481cf03e200546b880b7019a0f9c03184a9186d2e9622b84611749087610e806c9d07026408f8e829d0b0264741c035056a02da740cd8d070139fe33b8dd29cfb056402c80de9cf713942824e79813203e273bc54b057539d633c8dd29ce7123c72b4e718bb2179a737c0d910e539b62cb875a9cd7008c72b4e69982a374a716c2b5039118560808614864b1b2419244f9848e13e2644c0251911354e0148d529473092451c4e29803a32326ebc33b1c5902d601480b49b0f00ac6eb459d8662167260dc4691b0d0bd619882f489a7134c60d453d863e38a2177c53d05dd399e1b282aa9ccb30541c14c9f8942327a731c3a1099a329c2744e61818a05d272fc2350a1312042844e5d823610ca72dc56f08690a2619c82889cb316247254e579a7e0e0a0aac1550329111e20684468a23103422785111ba62fcc2244e55806a39525ddc02901ba2eea710c02b1c41119623284309bb700d46ed4e55856a0164729c6cf1ae130766e18c1d1a95394601980789c9f04846174e4d807e362a725c127086903ce08c82f702b203ca724c25f00f9391e06e86e297eb01145fa8bc68c7709c431d42d3983230341694e4580523192721c6510891390619981d701761a6a71fc0a1002d38f601e8cca9c7710342134e399882141a71bc241188d34161028d0517a538d668484269c6709742844dad8a7e1562683c26b1a0d1a4621286911b5938c6100801d1bd934866908c189a0b34143324e2f881a189a716c18d05d11946198856505e619442cd4bef813203ca29cc15518a1016602c86de864b16945f7833d06490abe29c82ae90e31ce4438455385b6154a2afc3310abd0a0619f82809c57091c56845358a6a0aba714c2df1c4f151c15d4e25818a0392711c247147d388610c81ca993714ec2ac4163868e16920afc15f02c6326a70fcc7f0db138766928cb09c3710d424083e7070916762b2859c9c33051c4e84cdf803600f466f80609c2f2a2411e8a989c2b12042ef455f8aca11042ce42e58a820b942af4e1385ca150415d46858d0a035231ac6470c6a09da708c26b055138367068e0f92e204145134e0d81fa042c4e74e0b936603f45084e09821225c2183c3071531381e2c185069c0b3814480814112a938160a5813f1451380e2c4850697eb2fd443646998c061a62700c3510aea16fa169c10b00e90a4e14982d30529313e11b8c4e9bff04ec6f84dfd847a043c03a4cb3804232ca6fdc5851bb137e608e86ac9bef08dc6e34df597621afa6f8c0311be137ce018825900f937c612c80789bd700fc6f54def808a21b2357c6af084d348e69183d2808301040a180869a5b34b402f4c4b827a03340cc400b8016312a660c01d198137b601e8deb87ae) (q (ReplayFast.packedGroup 6 0x3b4042802306d6162c24483830cc61acc49684ff0ae6246a2c5c34712ad0dae0768bb7068e008c126812b056a0c9c2b7892709123b341c140ed976e0d1c0428023046a0924652858b1b2212241c1865f0cf20f5c59083bf01d9063e37086e281db2cac3678f2106d60d7401184890706197c33c83d71642198c359865b006a03b40c7882b01ba086463c418f9e4615bc79340ed804612241c1865f0cf20f5c59086630d66197432d8cbb154200f45d884eb1e46189c63580870ae2063c23380ed18a226d2367c02309120e0c32f867907ae2c8433285ed0cb6198c3598b2b1e422ec434d86cf1e4e12944154f278cce3c8c2b88f25104a0e7c6f78b1e8d9f13cc2b784b51e46119c263882a8b17329411a8bb700460d9409582b50b1612241c1865b0cca197c5d885ed0cf23c9c1eb83bf0d361b3c4074f27891208d415a812b064e15bc01183830cc61acc79186650bda196c5d883650d362064367c03501ba086462486e28b1704ac1b28ca5046a2edc1a380850046162c1c1865b0cca2ec42f684a50d3620522c5c365046a04ac15a8323064e15a401a84f3090207240e7820d002a35c405b86cf0b160d040cd4ca58492329448d4f2588ce10ca652c023068e2edc49384890706198c359823502560ad4193856f1e4624ac65283bf123d3c8e27584f69e4303ec65d469b807a32f461380cd03e21a6c0ca4d2d807a34b25dbc347176d3c76413810f10992ede5db8a470cb1108e2068422948f124c5234bb7976e13cc1be8eee976f091c523c489148d28e675983d6801f005400780b6877717a42fe8d54868f24841a38235048e0eec1d48bb714720d9415382ab04d607c43fb803d184e179c5d88bb51e452ede124821b011a2a621ddc347048e24841dd8bb7044e092412382351cce29521ddce11068e092411a83bb12413c561248a988777086c1d0808d054a2c8454b826b1af90d1e49080851e3a169c790828d1e4a0ea41dd8f1506ca31b41a34f1f876e108a1a3c7ff185a17c41a34f15899e13cc01184b51e3e318c78a849314d21fe21ddc28d07753c9663683a90a1a133c14687ff185a1a1c791c39d14c93c866368a7a9e3b021456a85a7010a3c7278fc4cf109230b4343839d16c93c761df821b011a0a3427983bb096a3c543ac8f1b8ae22a6a1ddc4cf08ce0eec1d48bf90ade3c6c678c02309d613ec61086b101f6197c67884309e372124616868716c93c562b9875881bf026406f468780461a1a77fc12d18c939f62498ecd179938462d382471cfa24845dbca3f048e1fdc0118e11176d39f62d389211cfa2afa729c33f1ca539f610d8811176f08d45db8d7298af11ac48d4c5589261962537cc2d18aa32f20cecde1033929a62ea8c2c88d70934716419d825a00d462880991cf902361b2819c810b3bfc042836f004629bc235839f12423c5411a8247094a0aac153806b04d6067c62b80fb027a29a424483830cb62ec40468a3c94d3008c03885ef0be62ec432f8bcd176a29a278ac36f08d6008c5678489070619942fc8f1b00ed29be0428f1514de091c51f8247004637345234a6f94de008c6e68c6d14e93c6e07d8f1a9e2b3bfc042836f0046129411a824d1d222c845628489070619942fc807701f6043c78a8f1b81ba067a78cc05107553c5e0f882a304d61b2a78ac46916d9175601e85ef0be62ec42f580870112175402f4eff810a3bfa34dc69b05453bfe1be8dd09dc301641654e41976217ac6aa4085810a353e6368a40983b0f9c536cd4f07ad0216042836f14da08d4252881094db02142d383a91021255609e819a8b4f3a4455f44c781ba131a0cec24d05550216042836f033a169c6368f1518da30b42f8867707ae29b22d3c19d18da243a0cec08506de086c0ce892112aa08d41248e4105462c8413d827f0b4d255661685f10cee0f5c55f45a78d9e376c09582b51dc1067610d808506de06742d382350492390459082a304d61b2c01185fd0bfe19742f583811dfe0e0a2d3c19d007a06ac267828d004630b42f785f3176217ac02f85a700c106760ce8085123e24ac01183d709d619dc33a86270be2197436c83810832248a0cec19d048e02141b78955183a3c5651f8e41846a008c6b9826b054638460f88dec983b08d41b7821b054609ac6b98abe92ab067412480850046247c1eb86770cba0e041f38c1b12350676490836f08d2008c03985ef176217cc2f5803d00be033403081f1033a0aa434dc13d04d635ea2eac0bb066609cc34d45a7810e3904365408586de11ac0428921068e17c432e8c1c868f00f42f485fd184e1b2c0f88e10810b0efc235836f010a08d415382ab09ce17542eb83470ace0ef42d3408588d60dbc011807312aa17bc2f9803d176217ac613805f03e20334154819d04d604f404249558046256c4a989550bde196c03b8381179a03ec082810f07ce243c4778e85126d25562758e2f1ad62554209815b11dd3c4e0f48d4897f3008c217843307ce03ec5fc4f11824e10ca755c2b51d553aee090843487c73aec544415782ae066a065c0fd18b502d606584050a460f8c04b80b502560aea783c3cb08623c1c21a4e3b88a638ea75dcebb157d3c3e11c824114ed3c3611c8d0e9d773aec5688f0b80463c261208d0e9e0f16142394a17820603f450b4d8582723612782c12d086d29be53786589e07) (ReplayFast.packedGroup 6 0x17c433b86190fea1fbc26987ec8c3304ac37940e9804601c42f8867701d227ac4fb84d313dd03a61b28658817f025c01180710be2186404a40098d62120411a8505012e281405f81b1035e025c01180e9102e105c00446b1890208d404b86b10cc63a4c32946b18902198c47d82351d2603ec1b282ab1246041447380990d0f37840798224812b0eec4014009807a025403085e90cba00241ef83808cc7025c4944659804601c42f886770cb2201c3fe84d31001196601180710bde2ec478b8cde8ca7008c03885f10cee120411a89290a16160c491891f09a624b230cc1b10b8b337c40b42158b8a008c01e80610bd217ac32e80090cf20e041ef8095020a10741ea898e822300f46bd806104d60852074ca4903622b6c5638817020a00f44cc806102b617ac73a8ae2817f025c53b4095807a01842f480091b2a03a405f8111012a18622e2c7df020a204a2cac10512f1082e1dd880082cb10540a58d5e81d300f46ca806101d239c204bc5950b8a0f040b285c50416004412489f9012e0e7c48d8a97004612241c186650bf2196c5d882491976358c07e8a9b0ca6262204bc20b012e36422e2c5c50b2b025c2ca45c5841609245908249012e082c01183d7182a35fc54e458f854a0aac19c835f05d112461d08ab6812f05941d48abf1d2205941058249012e0ea459040979b0212440b28d4f0056089c11a82490416008c2f8865d00e20e0c1c080fb01fa12041f3896d039602e404b81a3131233bc16544918492082c00889f884d309a4152427b84f6171217bc1391e0d082e17b816500ba0a346a7802b043209343318c470cb2120424881cb0392068c0d2858f1ada0e7c38584c90e2a0b940ec820b0e31198e0b283a9157e163e17b8e908957047c61742f782ca08d417b858f095517561b38c768b1f339410c82b51cde03846c382cb04fa0a92255c2f70782091c17b801113d2008c51f83d70cee17c432e8d6300e20e0452180fb07ce3c1a17bc23502ca13cc1be85d5099e0bdc10c84ab19750bde2ea816505ee008c24483830cca17e432d8bb1048e163c4858cbb1ac603f4521839f12f228f4329ce4f027a33ea2eac16505ee0ea456744858752280a17bc04d05ee1212255c0fb09550bde0b28219046a376c011846b09020e0c32f86790cca17e400a82b51b0e00ac2ef8d6301f603f40578d5301b20f5c560898f05960bdc67145c584fe0b2a242c02302ca013410c846b09020e0c32f867900220f5c4fd42ad983230346b1416582ca204204fc09f0a5505961568165078212122c7c011048e27a2242cbd30cca17b426784f306fa32ec62380fb046a09246a7848501fa171401e8c2703e2163a2e2c91b095607c403180cd1d5623ba1b5ce4f19c6310c75d4165959e0ab41e0816506d60ab22d9c0bd0c5d0dae1ce802300e631b4146892100462adc2ea868682cb0044279802306fa08d42428d4f06d6364c2e2816500e2177c5fd85f309020f9c2f585b282cb03ec07e810b132e2b647558e4f02ca305c25545c589e6353c1b58d93090a08d400889270ca617140f88cde8ca703ec07e810b07f6265c56c82171d563894727436b855a353c1e0821b090a09241b585c58bbe120412485bb88d62a621b5c235021603f407d821b06d6163e54c83fb804611ac15a8ddb090200541c18d710cca03342f68cbc86d7086c48d88e71246315c67183fb1d090ab62c7880f0b762f4c33285ed0b1e0dac279837d1976311c07d823504922c8415680fd1c4612ac0f88063019a3aac4c745bb8b1e0dac5b845b3849a21ea2cacc47159d05fe03985f10cee17bc5d88a6f0da205fc1ea458f86d6162a255c035056a11ac6ed8015034a12ac05b458b80463734567457181f603da27ec3cb14890fee1f983fb09320be4295436b86d63bd2242c01113f90dae1e38e10868f0d9c151430f8cee19d433c85f1176217ac36c86d102f232f2159c4c50a32171427442ad802227ea042c5950e6616c42d9874a802300441e0808481bf045406f421d878e2ad210ac1f10541075668583d6810b02141be8be30021068624984fc81db103451c408580220f04076801106fa021410e804b1d362ebc13c8c39031a0242076c011078200441e680ed03aa008c63184930341075662a8a4a8343343c51f40ed80220f040088235009a086c124837d010a087401580db00963a6c54c8365042a09e4150409388aa0f4a042cef5078e0042027c3a116cd01361238a4080232edc1a3808501da0dac6238ae90ae2162c0118d0f009a004432c404d8ae60efc59040118902008c2b8801101f601dc2f9865f07020f9c049884501ba08647238d03009e01340d04093804603ec03b85f30cbe0e041f385eb0b1613cc09684b5022a00f42c782ad0cae008c03b85f70ca62a7456c8997061e3a8c2dd875c802315c401a81ab0126211406e82191c8e0044027804d1ae206861598c690595024e242828d004600f46168a6f1aee17bc2f980cd07ce17ac058806101260b642ec81d50412068431545718b162ba40118d0f0cc615bc2b9857116422cb40968f248cc7008c33180fb00ee17dc3598ed915cd198e5cd803500463b6433186b1043233ac63246638046343c2758ed90d6a30842fc8c2d1e3a20f42338cf08b17008c2c58d0f077e2b122c5c0231df606ac146846b15ce0864534881486d7)))) (q (q (ReplayFast.packedGroup 6 0x71c15a8ea1042e0c8c2be833f05160c0429c827a838f0d9415381df045e0bb4158819f01660c9c233854507fe14a4258850481d308d47338a02817f002405f801581d2005407d81c6802b03a400a81c78bbe025611a8c92802b03a411a8e7b01d23a3400a8235004602547338e0f13d21fac01e8c2f027a365404381b117f903a600a809701d203ec09587f319be177c0f88481036211ac4fa40e9802a025c074820b03e21712074c1c7012e03a410980990d0e2812109c0971332041456d420b846a025c73387f307f6337c6d485de838f025c0748213046a28141b28467054e066c046c3451791005600a8097125208d473d4015846a0052004c009011a071c1058b27017e138c5b84569827e03ba271ce8d055a2e22105c235012e008c2718b21055a2ca410580fb0bbe01c424085f10a1619dc1ea846116561604591420b855a2c8c011820b131203f45fd807107ce17c433b8ed10861082e11a8e4f19c60d042b484810706197c33c83d5089a118410584328ad3310428544e3844e08d4011836309c603ec08f81390bbe01c424085ef0be2142c5d886770b060c84151826b176a15a41d08b5a8ad330641ea808b08c204fc4ef44e3957e08d40118e8d09c6177c03884810be2142c33b8583183230a41ea44e3804608d47468227005203f4085899309c6196c32f8bb10cf20f54230817d011609ac1a38b8e89c702641c1838109020f9c28580f706330c6405b4363812e2b42088c1670221071e0468009038e2a741b18ac489a703740148f1900d90d8e5158235025603741b28195033e04f422683d50cea2ec4045826b054d071e11a8227038e284418ac02900460374152806d04d600ec04485fd0be21974038838101f60f9c63241c7844e08d40e38e6713f5071e11382350046071c73383150bbe01c424085f11d26142c33b858307aa27fc22d8a06862b089c11a81c71cce008c07d8e8d13fe04141b183150cee0f5422d84d304d60d1c503431581f6089c11a8e670cba0e0c240850b09a609ac151896b062a3382269c08b027a30bc4b843638bfa2ec432e8675070210741ea41c7844e03a611a80971cce28b2046c0e9011904460b582ca81d3134c49b4095894211aa046c009124e00a411a8227011a23f406e806d0dc20aaa046c235044e005673388fa8013008c0048015011a2c84413893b012a03a42ef408d802a00240468ac5046a071c1b180230bbe01c424085ef0be617c45d885eb0cee306474a811110990d8e04a8814838f025c011885709c602540d58362811b249c00ac009012e0054590808d0356071c64f8023105202541b1cc590775071e64f893c811b002400a8b21046a008c48d808d038e177c03884810bde17cc2f8850b176217ac33b811118320f5441284610417160459541c790160256011830f03020f52046cb21012e02544144015846a025c011808d04361754235848109420e0c32f8679002a177c07d83fb107e3be442e40158046086c2358481070619942fc84a1006a0ad40e38013002a025c3ed86d901f603f41b182ab054a02bc47b8359013a3522046c4d3157e08d401184e3011a082c2ef8071090217c4749850b0cee160c60c83d508c22142105c10b1d1a204a046c23500460c3c699808d07aa0e0c0c0848100e2337c74985f10362082a271c097102e025611a809700460c3c1ea808d070606040388cdf0be206c404a418182fa060469644d3846a025c49484d30bbe194c2408e9289a7042c7468922895317bc2f98bb10bd6044210ac097153d023632d8665176217b4088400980122c8448d880b004600f4046838318f6196c3328bb10bda1b2c0438db51ae903a60388cdf0be206c41dd408d80460f5c6f686750cf206c47204009846a008c00481ab056a023407489070fe20eec2f8865d00e20e0c07d8481095103a615a8235012e008c0958ea106ca0c8c07485830b1208542b487d90952126c15582a7013608347294215842a20f45bd83fb09c607c42f48cdf0cba04141c089cd07ce3a1210ac12b056a008c26984810706199432f85ed0cf20f5410a84e380460fec0f88d7489a712a442240e9835608d4011885712ce12a42408d010775023615a81ab046a025c011821b0392120425083830cb619945d885ed01d202346aa87f2811b086c04640e98436025c0468908801308d40118009124e03a41c185df0cb619945d885ed09a604443f844d38cca17b432d8bb101f608d401183651a7e1a6c41e40e994062b1405f848106ca08d40118e9501d201c42f8867707aa142c2c186590362337c10ac84d08b62162074c12b090202fc74a8815004629d40d781b1042a365409e8c2e817f025c5724009801202fc07484d300460e0c32f86790cca17b432d8bb1046a27ec01183d5089a3a340888e8f06ce160c2eb82ab09c6142a269c23506ca0a9c135802302560e0c33285ed0cb62ec434d865f0cf2203c1ea808b089a2552074c023070619942f6865b176208d404b80e90fe6044601e8d751a0e0222074c023070619942f6865b176208d404b812b06ca1a6c074883e817f008c1c1865f0cf2198c2ef88fb1d1a02fc48f40e986ca04ac32f86790cca17b432d8bb1012e008c1ea844d102e32f46258110817f248c0828dd311ce056c4924009846a12043588009017e142c749858301d206c466f802300e2) (ReplayFast.packedGroup 6 0x1de02980770096199410c8ce507ae19dc2f88c090796036404780b5012205c419d82a1046a093403a82290e7212043694077819601dc1e58aaa8197199403b8a1900a63394066821900ee012c22b8da10cfe189405a8091027a060c0c3810906960a841268b14816b0af4029408f82d2014a032c11d17d1014e2d3808f078235845ee8053079602d45f483a717b2047411a8abf0196307c0328ae307a619dc33a8c091d9e08a45d0848b14f901964f0898513c60f642458064819727f46b080cb082a2b447598da081972fa408e8d6113aa2f6411a8be9023a03ec5ee8da10cee1a3c6048229090236cc1f38c91139d02d604783c100a60f1c03b80b506ea09f459f82270af102d608e8c3e811f014c07c83cb078e2d7c02980f9078e231c02980f9078e023c05a8a1d078e2724065802114c902d602980f9016a014c07c83a50439023e02983cb00520f1c02583cd01320f0405a83a7002e12bc04788731cde033407085490a4a0244237813d16b6287475c86590a121c7c33f85130c4a1d3c0c183430ae102d61e380771545014e1e58029078e012c74d8e9700a61a84111815d016903e61e580f911a20f2c07c8a29079614a42eb83a701f22e440f183d70cee19d42f8866710da000403880fd021604244ec8663136d078e2eb83a501f20f2c56140f993fa175c294865f097210e41d283a70cca115c1ec80f90cfa1b4c2e285e10902136207cc439078e0f3423780f903c6196a07cc3c700960f3473780f9087211bc0b8865b058a132a332c5d7074a2afa2e2c04b1cde171407cc0f90121198e1d282f68cbf0e9c56742f787f20bda294c5d7009600a404c8017074e0f3425783cb074a14a42928ae1097228a42378b6f1d721d1a294c04b074e0f340148099002e12bc1e583a5011e21cc73780e10a921494237852913fa196e25c8abf0cb3115c3a34529945611bc5b884570a121c7c3a386770a1e35a45c4452587f20bdc1b5427d899e0eaa065c0cb1b41023e10882230052012c04c88b50122023c13e8017185e06a408f852505f90dd60258375079602441e381710756089c7374375878e09e413e852906e9194e1c583aa8c330e94553440b87362ada063c0c7081517e654a82431475175e03b8aa680cb0194114416999ca038406c8029009605a22eac2531d8917460948c3e8b8b15e40b8454984fa352229cc21919ca09e429c407780ee18dc52085490b4f0f34569457f804a39ca2a4c54900ee009c6dd857e8a931524568457f804a3b2203bc077113515f645b80ff110115e6025827d01220cec154454980ee15166b0889a80ef0f0403b837d078e14a474b4539809602440c682a8873b008c32e839c8a133ae41ea43759cde339a15ec219057901de1be8077078e14a215ecce504fa09e47378c3a80ef01dc07cce6f10e6038413e8c72811f023c07c4077878e0df42948077046a0a9203bc0770796025c5168b731826115c5c9407780ee0f1c1be8269993e0eaa03bc3c706fa14a41e5809700de01dc1ba826916e6008c28482bd027216146b3807286eb21cc070804b07960f1c737840b0052024401182a50552095419d837502e2026400b8bf70a8901de04b8a2d10e6038402583cb078e0df45f18e6f081600a40488023079a0a94154825506760dd40b88099002e151433285f900ee14e44fd454587060e0424083e70a060f942bf8579116a069c2954539813203ec66b80f70a060d0c24084e10706174432f844d0cf20f4a294c22707550af615e8c128a133ae460944e38b123c4215ec457057912c655d82471479121622e8ba488bf117c5bc42b18562240c084893888cb0fcc04d80b087770ad401a83ba87ff15241ff852909610fee50b89bb021225da0cec12d0339085e10b820d059503be09f86bb01dd0eee1c1838109020f9c76a439d8a120e0a1a0c80b04861fda191c2a305820c8a046c50b011a10ca19fc3d5004619dc33a86790be219742f58c8b193a0e0c1c08ee3064f14dc1f48644838f04143084009959e071c1d480090b4d0af62308b96838f20440e3892100120e740118a6f1aee30b42f78bb10cce17cc2f58ab7004635d416c803d1ab2370467d8bb5017a076419980bf057a332c76e4323857e0a2a0e3c1c7157d02fe16c803d0d96021c0eb80be838f248400481c710210c5642a884b08aa2142180c22704aa399a176c12d08c90ac6085810f11f909ee011810f1d4a08562ba8bce8427338c72783411d2a3104281418f81ba063c6ab420b80523bfa0e3cc2d004605fc6db40bf81760ccc3514009959e0d8c00480bf0752327c12180231216071c08480710be219dc1eb8ea6838f08d412189e9044e0c5205fc0bf193e0d8a05fc00904860d8c4908023017e01c42f883bb0fed02fe1218303046a040c08789791486338c72783411c7100260048a98811b03ec70a40158cba02fa004c363001208d400a8c930bbd0056746810b159500260048015011a0ea454e40e981320454057408d802a023459382351cf60852046c015011902fe6498382811b08d4152826b0046085448d850509020e0c32d8bb10d96208a00ac009002a02fc1088485025608d406e8365032a023415340bf846a399c24240158012005405f80fb02561fc44838cdf0bbe07c424081b108d627ca05fc009017e005411a80e914060df41b282a703be)) (q (ReplayFast.packedGroup 6 0x72c0d18efc866f0d7424080a705fb07b477e422f85fa0b8c267833700d608ba19bc2e3057614847098e77099e029c264839508fa172217ec2e3014202a47098e770926029c0f6c1e703d90bee171833705f60bf415d40a7814e1e2c3da41ed83da17220d0c10d048a15dc0d0436d803629ba17dc33705c6029417d85cd18ce0db220fc421083e1cea2e6c2e3066e336c2e441e983d2172217dc337185e0bea13cc2790b9a1dc422187768b9b110421f877284f31d943b1843d0ed1015602a827901210bf628f82fc88370e4c377841b0dd90e4e37b873f083a1d320f0c393081107160e28e7683bb0b8c16581e103ba17260548e3e89270784249456787ae34546ac455f808a34ea2a1c55917aa14ec2814533827e134620a80868927077400b41b588ba344c60c41b39c0a25c470c88ee800b06d400281b286530ca4528885510010ca61948b0d03f62132194c1fd0402207a168c49309162d2203ec2cf00fa0b442bb830597ba2b2a168c02f19da2b42167c50915310b366128b3e855f11ec0d441a1979a068433083b71865068601281a0814f029c3c384d10f11029e26b84d50f6501f66fc802f17ba14246768637051a2f9c3ac84b505fe16a403e80a7055e16442b387570eb617241de83c10e921cb40b787050882384c59283050e4d0abe2a1853b059a1cbc3a982cf055d0b3629d85470e510abe19483050c820aba053c07d06962f74284802f19da37e417f8637051a0b3415484b50b521cb405387271c4e0b0415f8bc8814f0b5c05342cd80fa0b5c5ee8509005e33b425a85a91bf20bfc31b828d10f61cb439380a78a66196a03ec02f00fa029c14f8734814f2f74284802f19da12d431b870d014e0b3416d82d11c4e1ca42e58724814f1cd45ee8509005e33b425a85a91bf20bfc03e85c1053617342e587570e421cb40eb83bd1bf22f9c1e0816f065a1d24382875b0abe1b6c2f18d9b122a1b94053873c933f04d46e44979858a0afc1154977803e3412077c0ef183125ae6d88cfa92ab02fc02f493d8002373249dcd6b1a39241e022885c92070cec1b948fd807e34ba45ac071020a36e22f4cd750bd21974714487b85c2389a39bc2e1059515ce2b98f1b165115ce2b9873690bb332c6928da090b300745e1485783f621561028a748d9708e436540e182ee0382428c45d1469212e04c8cee908b0944647412b82563952067c2ad019d20fe04c8cef01b120f620a8bc69077026408e813d01e920e64cf805311d120ae0ad89ae90532f9434d40ef8cee03bc33a4827804a208e2478d8e89b334cc26c48078c3e054a401c3d71a3232f23ffc12919051ff61388c228feb08ec63e47f1847622223f7c239048229fa3f6c02d013204841fc8ce906330c6472547eb8b0232ba3ecc4811b6503be3098bb101dd1d765d88bc48e8f04d4356473988ba306433b868f18123b5a399c25f1c0d1c7e08286d88e2b048c6f8470b827e33ea18cc13901320c64671420b87f2082a370c05300111b7e36f823d0472294a36fcaed0486293206cc0991d8200ac63386e101b21b7c16546e181322f5c7558dae8d9f1dfc3bd85af0ee91b2e1218a82839f00d415a81ce8d771aec5c7844f16ed0216042874e8d77114422a8b6c83032e5c5b7845b170d01c6082807082ff006c0c0823502fd14fe29f855c8d6f008468746b59a7237022bcc0210af11ac6128821b09420722351c3d71a4a31d2350c12f1b911a6e02983e2822f045c61f468784aa357233dc58304c1177e01185df00e603ec6b3466b893e140a254c0271c910c3e5d98d4a8303006c18784a907aa060436c441597621052254c01b095119962f8865d0bda322a331c02f19d9196e1828c070651196612f80788c5f02c417180b685ef0f2c17b4229975a08a217bc3c7157e15c446384eb00a618bc41d8da10cee302432c82f71ad220e232cc0530c5e025c416462f80a634cc3178ab9003613ac1fc86d309020f5c2bc86770be2302436c84f701fa15bc75d852912fd18be04b8aa28baf080403142f981320be47614077821a01da2eacb7d08a62e022e2c4fb0aee2a620e8c5eb03a115c607089fc8a93006c68740e180a6038440843fb9d9e19d217bc4eb07f21b4c240822909ee09242b78a99027210d2070c2f7005e33b42ea8bdd07f62f6411a8abf15a20f5c33b8c0901c23b6217bc549157e226c69983fb05ee127c3698aca85ef2afc44d801b1a660fec17b85710a722e2c5388579848e343a2b8c01b171615c459142f7957e226c1fd86d309460bdc00d857907ae19dc2f886d900e604241238b288af329dc52a85718492343a2a4c38b00a60eca0e8c01b056a00d401f81d100be07c406686b71bb514e610d84a308d514a636984a307651496335867a8a1300bc2ea44d9803e01cc2f880ce899735a473f44af80a62052214c25317b1105622e8d1c87f7014c0b443758b120e7215ec38b07650306060862e85431204281427d890236fa10ec5810a15078e02988108307095424f8e92816b007405a416987160eb20aec0530ffd03e604c8ec281c32a642bb8aca8197025c44d40b584022f02047c2db041101de2bb842880a7169c03b805319ca012c74d8539175d01de03b80530c6e226a03bc0530096199410c8ce500ee0f5c33b85f10796036404780b5012205c419d82a1046a094412683fb00e9) (q (ReplayFast.packedGroup 6 0x2c18d831d063e0b8c02d85410aba0d9c2e780a9056a06c202dc05b00160c6c38b405b80b6068c005831b063a07740d481e700d201e446781a300ae002c15a8a43048e2b6a0f3c1a300ae002c18d831d05c6039405482b506ca01e45288b0f048e22b20eec05700160c6c17184c900d2321c05082b50b260d640ee41a980160c7418f80ea80b7016c0d1805700160c6c18e831f03ce064c05482b500f206a40ddc71b0e3203ac0dd8710835303ac0d441e7851a016c0d1805700160c6c18e831f05c603941bc80a9056a01ac19c80790e2e06a4106820f03ce1baa107c4210e790836387828f0e4506a63f781a882fb289c38886e902fa1be202dc00b05c60da4072806b00b506c6544871700f2063407581a991be08ec445405b80160da41ad800b0636190415a82fd014e29d418e80a900f2068c18880f900b5031e00582b7014202a4188831f05c606041d080c7060d068e005831f063a02ac21a418d9e1e164a0c0cefd18ce069c00b4173841e072a0b8c2b50352172202dc05b13b6274c0808105110103ae0c0841a80b71b9c37881b10dd1015e005831f0636142a005c2e30016016c17d80ab041a03ac2a38e2701520284162837101ba06340c881a306e617040c9801700ae05c40b9844b08120bb429385910ad60ef41d6417397de1ab40b98b2482e310e4063817081d70834171800b00b60b141b88191031a064c17d80ab086e2fbc3ac81810e5a0c244da80eb0e09085e1978c04841b0b8c005805b058a0dc40c886f283db133c03582308123012c04841e7851e1b9a052c4e105c9016e02d80a50de506e6229844f1411016e77e833b05f603ec5f7805b0326079c77e80fb187e0b1a02dc0fb1dfa0cec17d805b17de06e40f3c1e703da03fc081887883db382443741e79c16224a0f0ce87144d06e607d86ac830303ec20f839280b70bec1178efd06760d840c08ca701ba02ac0dc83cb00b506ee2da8b8e80b7028405582e307860ef402d81c517fe0eb20dcc0fb17de06ec5f381b8837705c420385230a4e16340dd872b0e761c043a680eb08420c244da41bb83761104398875f01d60c244d941bb8dfa1c1c384841d0b5e2e3a0b8c44302e21c2421e86fe8373236c59241b796562c9422a8b20830303ec055843082e7234408189d082e310fc220874482db063419d8170811f1aec0c04055831a05b2005c2e3001602ac73b8bff1c260294356820d00aa0dbc1af80e500d6019c04784e903ce1722047caad0dc2228202acdd705c6002c15d8523015639dc5ff853d014a1ab40b9820d011e015404181b9036e07841ae82c703da0ea41d08da5037607be21a847483db2d5c37088e483c305cc052800b1c2614f404781b9036e01540418dd705c60aec29180ab1cee2ffc05080a90d5a08341748efd032603740dd81e11ba2124c27441bb84f2112c471800916a506e6171800b0576147c19e85a10792168a0dbc77d0b561dfa02ac08f05c6002c15d8521015639dc5ff853d1c2602943568173041a01541178efd06ba0b1c029806b03d206dc1d48e630d9e0f2423940559bae0b1402a82e9032606dc3ba85b50ef906de4a5800910d5023e0058e13066d002e05080a905c6002c0dd8cf9002e019c2be80e4801707bc2a781ab015202940b9820d051a02ac17181b9001606dc23e8339011d06de0db85c88017019c00580e506ba085a0dcc54f014202a4171829f0372005c03380e503da0d7477e41ed814202a402c81ed09d20ec20f7c2b901520b8c19b82e509c2139c2ae84df06de0d7c07281a30396019c14d81ee866f02940b986f483d3014c43486e1128905ce19b817301f608940f48173041a0f942bec35d015202840eec2e31dfa077478982a48adb0424081896e844b02a403c41cb8346072a0f4c2e3044a15b473b81bb03d1089e08088e883d305cc152833903d23bf2112c17301f60bec05582e3043621ec11384c9015210dc03c858f044915b60b9856d09d2384c6378ca703460d7a2b6c56d02e703ec055817303261ab421882e319f20bec106817306ba06341b7857d053e329c2e6865b0bc6041c32088dc8bc70b8c43b85e30595196e10688b70c833bf42f1c1ed09d117360b982fb06ba06342be80dd046a03342e6810f020a1f8477e801b00aa29bc47445cd82e60bec1ae818d0afa037411a82e3019a173408187e51dfa006c02a8a6f11e11736165882500aa006c53789388afb03ec5f7417381f602ac0b983370d5a10d4438433781f60bec05080f682e703ec17d80a101ee03ec1718e27190606e40b980ab086221c20b9c2e3066e1722047c6e70dda1bac37a81d7011e0b6c298817288871d3c3a084430e0115b60f582a487cb0f942be887687cb0f944dc810912e90f9608180fd1429083626782e5041905b619d816c872b043c565433780ce1322183c3e50ada14aa117c33d1df90836183822f066e0a9410681c30ea10c1e183833703d61c3426a875483d70ce40f58efc860f0bec3978395060e1c620b6c0f702d9163e19d835d17de21c2183c0a5060e1bd2264c19301c90e56106822f03861ed219bc22f03821d44106c22f066e08341ca835d0e6d0ec66cb83b0872b0cdc1178219197d0cde240822f0156365c240822f099e0cdc0dc80a70b9207b4033839500b60f041d74337845e00d411784810396068c19b858e88fb) (ReplayFast.packedGroup 6 0x256a23dc45d1bf22a644c88ddd02820f2c566447787a23bd2231c34f18a5114e53a881505c7306468c8858844f15bc1718227084e104c1e48e3b11e5089e086822685c70c6c62682e31c4d108660c86750cce2ec4022885d09a22ed46b284211ab1112e09e813f1a6a2772221c6450771030606085d8811b162404642a190a228ca046c08d046a0a842ef408d873a19dc1ea844d011910fe5d88670887b08640298251094234a4152817317710fee1fd83d6886f0f5c2458ee8886311540f68c2b07b11086666826d0d7a2eaa20fc4891dd20f5a20ecdf5178d106e33486650cd9101e00e86770cea2ec43338bb519f637046a88deb04e6143c13a80c303fe0ee471784068813007401f86770cea19e45d886670bd62ed467d8dc11aa201840ed8333018607fc323864d0c3e1aac25f8479077235a42098152880f191c209880681431ad40ed8deb10060b6405041d59cae29b41eb81d50d6a37ac23b85370cf207642f5862d05b23932143ce5714da14dc65140bd87ae395c53686b50cea19e429b84770cce17ac24b8d511c9a1a7405e828687df043c50943dd8aee3bcc27d439181760e4200bc099006e005a1d8c11517dd098618e8260874b014c4a04317889a160421980fb0a0e04de11a82d081931604046823517f102be09b80af07f903162378748815f02640178ed301ea212c0ba8225018a03242a68317015d0b8602286150006332216dce5906d50b0662d8ef883830b840e08e7685130b0414442d585aa0b6c304437186e20f5a1c9c75109ae1d5a1c8c3330c69079612281e486f3042412480748413042c104437387aa0dc668a839086df007c40143679a3e26121b0c7e7109e1fcc07787da86bf19bc2df435b84e20d660118cac85eb14bc17a4287850e1eda19ece9911490cee6f98aee866f1a6c487433194ea29e425c8a64865f2a1c138891e865b0954703431f80460e0a18ec49909850c6e0178eac82e314ec0b842f782ee0bda18cc14b12e10c463108638831b24740c68a8485830b045ef43098dbe22bc4548237110d08260a38cc6814302843158208860f120472b417d840a05f217ec2010bd10bee014811d00f10bd605e82dd0aae1552179c045028e021c300868085db128446942eb881a114434941718b9605c2174cb2b047a2c22173c2591ca10b7e58184af12ad0b6e05d832b0c8503561ee80d50c160fba168cd8300e90b1e31f853481af0bac29f405581ae0152162cc031d510b0e253850485770084121807285732d2c1688a5e831b09c45584069831a01a215bce1d1ba50a7e0848a988537160c15a825b1bb1073e15a800f039d0a0e3d687af0b6e1e8213ccc0f196508c66078dbc81f30f9c07c422f9b7a2ecc5e242298cee08d41ce422585860afc0ba4217806e0fe418c41cd85be0b9c0e641cf84b6073a107c3b709ed083609182531ca107be19d817483db0d4411b829483d7095c03c41e7889e103434841e584762bba0efc8b3196629520eecdf519f506ee1ce8676837309c42cb8516835300f44bb41a387f21b4c2408e5b09fd060627784c082fb00f46ba85fb178905c6175855a81ab02f406a416d8d92141a0a4c3e70fb104ee09d8589086503e6240818081d713ac33940e5881a113c34940c78d3e30b2055c01b1e0502a61148c2c814b01143ae40a1866602ec321405580aa0b8c00580e480d71d2c3a685ab0e9d002e005831b063a0894005836906ca068c06380a506360c7418f80ab056a05240dd405581ba002c15a805480af283c0dc8a0c80ab002c035835b05c6319c005831101f2015c05080a9002e11ec05580c7001601ac6c281a906ce0c6c18e8311063e05c40f2805501220f2c0b6405580aa03ac0ee817c8353002c18d831d00b501ae00582b500d506060118bf70709052607581dc80d7002c171805701420c6c03580a90292019c1528cff002d05261bc82c500ce0abc00b40c7818e064c055805700160c6c18e831f05c60ad4264850703de0ea41d2837a818f052406385c70b5202ac052800b06220c7c18181a903021b1c32786d703be10843de81e70f3d077e3d5879d0aca0bd42ce821701ce10e40b6878083531eec21087a683030524063800b01560c7c17181a903be10840c0878483bf06043c641a980160c7c05581d30292031c1ad85a90aa613540d4842105fa1e920d4c00b06b616a4055831f03521ea20e9c5310a5a1ea20a4c5c700160d6c2d4831d06220c0c3b7877f02921db4328851305fa1de20a4c00b06060c742d4836706b60c7c18880a50b8e1dbc3bd877f0efa158c0a486c70a5a07ac0e9876b03be07b42a841d39af2154a0a4c3310c9e1b5c10682f50b3a166c3b680e7087214340b682830ece074c0ef81490ed60b6c321420d865a0bca0f3c00b063e0c0c2b2821705ea1674073843902da1e0a0d4c00b063e14c42a984d505fa1ee20c0c06b0991031e0c0800b06ce064c18d831d05c6039415a80c700b607720c0c00b06b6015c2a5831b063a0b8c05480a1056a079c0d481810991079e0f380c78016171c1ad819301560c6c171846301ca380c00582b5014202a402b854b05c6060406384ac83cf002c18d831d0622064c46780f91c1a1ba20eec89d03632a2c11c8a428353267c72884b2814b029402bc0ab00ad05ce015817280d31fc42c9405b804e01e202bc1a300ae))))) (q (q (q (ReplayFast.packedGroup 6 0x103c229412388ba048c39c8453125e103c3e94123824637cc4994123806237cc3ea868511d102f60788101024602f446a89fd198a233c43281d9114902f608080f10246228c450810101e2048c4fe82ed119e219405e8221114a076412888450d6238840b981a5099a13a465385cb18320a8c21f867483b320f444840bd808a0bb40d581d9107a217405e8251043634a415280350672072c14540bd8f8602f445441d9808a23143e6885d0179048e4fe81d90246079c10e8ba912ce20f431b8b10843b0f445738957107a2a3c6b083b283cf117425183a717ca36cc1f38c190cee1a3c21281e7043a20f40568a90843b019447b41e790b625a44f3803f107613420ecc1d903ce27f45f28929008a03bc268885d1076278a0f3c1d913fa2f945d1890712c507660ec812313fa2f940f3821d044e093c4ac80ef05f62662113c45d125220f44b580ef107626aa10ec45d0fb625ac09e8d3506c1079e171896883b310e40d589fd007e048c05e8be505e6251a091cbe5171503c608083cb113627f456581d901e2306433b868f15a63ad40918dc515321c544c841238c6e2c0439c8b25026a0b9a078c4f308ba0f440f380f109d60f64113821d0ced03c61e8825d095a13cc1e883e315ee121c0788259138e048c65a425d96a220a442941e789e60f4460c867703ce13ac113821d9ad22aaa0f3cc190cf217ac33a86670cee1974279845d03562ac41e883fd07c5076656581d9043a11d41d388470946365c1f383a7196e03ec0f38842843b07641e8805d076612bc56841d9959627f40ec825d07a22f9410e8b4084bb27f422e81ab07a2306433b828704ba109c2108481155a007c7454421996e108408e8996884f02f45a74287844e2aba12ec9fd183219dc347845d0356097465b84a101f6108414384271c750a1e05e811d138507661e881d917ca08745ac41d988ba06ac60c86770cea19e432e86670bd6076414680d117ca2d620eccc190cea199c6e081ab07a213242618b55003e37ac0ec82868987128426144c987c62d62261cc190cee117465b8421097f04744eb44b397ca2e9a257c25d09461412256c0531031083e2bb820f08a512a622e8c190cee1a3c24cc0771be62a62243caf70e722c6a23acbe51731118e1d38810884f15bc64744218d1e32dc07d8413084e15bc71943fd851a0342080c101113505760ae890e817b007c05e43ed846a36740f243e1928215c457840a1883a3afc00f80a0875b3afc487433784ae0ff212fc05d075904065ee8100844f15c41f1421d8d3610841f14189893e08720c2c46316120d4c5774179909215c43eb4061803a00fc1b983d50cee19d433c82270cba199c2f58e8b186e3544030849507d904060c48acf02f20e9c56889fd159605e40c2810084a715dc22e8c190cee1a3c6048bd0830b27f4520825f154d04061298ebf0202247422e83d90cea3b9c1e68ab082032aac1e5891c81e311741ec8677081a19fc31286750c92184c39c81011d9e050407881851c85094e1e8833714b9016e129812300b50bce07784d1027a11d212fcc190cea2ec40208bb50cce011442e845d04be00941b98e811ab2121c0ed87b7177a1a2420886a705e6348a171c45d12d603bc09e8d3513cd05e64fe83e105c620440bc8a4088ef34d44be4179983219d45d88bb50cce37040ed8d510cf217ac33b868f1a42050c0a2804510ba117400e8d75197a07fc0bc8cd288eb34d44e242e393fa0f84171881088a715dc61842e387a2290417184530ae22482229c5a712410b8e1718a8888030f3448e43e193fa114c538884117160f5c022885d003a19d433c8bb10cce17ac5da80411b9e37046a88d7503b607fc32686ab0d1a100428d83e11ad612fa229ca7108a6254c1e88571079a2b72229c8411a36216457f44218ae2216a1aac57115d5034601f801f11fa370403080d10705028602283d70cea30f45d880a119f50c8600f88fd186e333c66642f389e212fa0c4c1890cc6226a12fcc19004a3992113c01f0cee19d433c865d0cce17ac61b83831aa2393424a85b2831327f40c482271596097c21084931179097e4fe845304be2c0c17984a9164d0bce086845d079a255c17983c91721097e1d3802708ba2bc412f83cd162a250408682f307922cf212fc3d10e66097c32c8475168a141c19083550f41114e1e883b313fa114c019849f190a19ac1c4825f0ade0f9c54c810d0369114e4188a5d05c62bc2113c18913fa2b2c113845308ee124e1d388a088ef062456582271129114e5658421911222ac17187c6844f089c32f8aa6844f27f411384531605089e4fe845d183219dc347822708422bc4019849f07120f9c2128df9134510864fe82e31021089e60c86770d1e29e45278a5d107a00cc24f890f0712267c1f38a99021a324427e418993fa062423b8227183219dc32e850d115622240128383070210841e68864844f0df41e8822709520eb2113c9fd079a306433b865d0d1e11742868493004a0e0c1c0848107ce140c113804510ba108424bc3c91601124e487804510ba11f61e48a7288ef06244fe83cd12a6011442e83c9170d062623b81890952226a0c4c47700ba27f4565845d183219f433f863d0c4a11f444488d711660624455447d9512306433f8625148211ec60c86770cba00941c1838108fa1074490447d8842) (ReplayFast.packedGroup 6 0x226a062c40d089e1abc6e940ad846609da050c053124101e600f82fc80ef04bc173406588ba27f2031c3d102d100165ee80a1037a0014031807700ca02b418d406580ca35840298509074a2f9c4fe8c190cee246c604868f00f22562061c2450e25019616a8be713fa198c21486371532306433c85eb0cee302434780791492330440b406380c6030c5f380651be6031461f80fb15fe2c8c643823513fa0d3c1eb8d6f0cfe09ac3128091079604f40f08680818b018c545806300ca37cc54d806300ee01945f28be713fa2b6c40983d7047e081433e863d1b8d0196032874717ce27f4031807715fe321c11a8a7103fa34446e38a9a80cb018c03240c380c600144a9407988ba048a031c3d10142018c0de800500f2030c5f389fd08ba0f2c06240c387ae19dc604868f17ca37cc5f389fd08ba2564091891a80f32a145f282d50ba237cc4fe8b410e722a52031c0a100c60af43a38263190d018e544800500ee29045f389fd183219fc312867d0c7a267c0fe8df708f624da002c00500c601e43ff82f280f301e400281bd03ba030c5f389fd027e2fa408e8992818702841bd82b90ea1018e031812913fa00141064063800a2a2c0de800500ee2aa47288235008a0f5c0ee8c3d0ace19f433c80c304da18f42f5820d13fa1744031881280f300bc6768be5000a01dc03c85d113fa267c0228d3b10ba0f5c33e86750c7a2ec467d844b01e20f2458540f194862a6c0fe8df680f30014032c0a1045a0ca43864005837a0b8c18d800500ca0f5c0ee8677027a1a3c604807917ce37cc4fe845d01de048c078811d131103c66f980bd985e262203cc5d113fa03bc69a898a80cb01145f380f113f9001618d807705c606f4002850900f202f45f38bd900ca27f411a80ef04a6262205ec3d70cee302434781dd027a00142848be713fa117407784770916083c54a4079808a01dc69d82e3037a2d045f3806513fa217407789e30792279a002c045005e08ec5f389fd08ba306426880ef0cee1a3c60480bd0246001411a8079023a04d40f2897a800b011469d8be713fa217426880ef183202f433b868f18121174091813d050e306433a86671aca12ec33e85e10c7a19dc314804509a205140a18a410916001421b423b808a34ec55783d703ba159c6be83710cee19f409e80c3066612ec3478c090c5218f42f085d113fa117442e80ef08ee122c10782c704762a12163c48b09fe001457b83c915e900160fe8299000a137416b82c685ab0f441c583ae80c7081403182d505310c6e05082bc85c7028415e804500ee34ec6b085d113fa3064171885d09a203bc33e813d0c7a0c6c143c497050d0c6e0228d3b133e07f46fb8b2507922a8215ec3d1057901de037838b00ed0bce10689fc85db0f4432941bd81420f441be8652832b03740de8e44831f063c0ca42e3983219d4333804501de21746f782e3196e047425f83c913290b8e022885d08fa292a151c3e30fa10a2e1f1892081bf378406f425d8aee3c7c4b9410189d61712050c06f0716133c03bcbe7020201dc050889a81a3096c71640a18c6e2b2c4fe80a101a20114299825d082a33ec09e8d35130d0976022853308ba1ce41ec8675176233ec0f3c13d1a6a3baa068c63713fa2b2c05080d103ce2a3c39c8df31539079e60c86770d1e11742518db307ce1262068cacb13fa02840f380d0844f0f4410ec8291231079e20083d1105224641e8882903cd034656589fd0142306410e845d0a1a06ac39c86790bd619d433386770cba20240688a84843b13cc1e88df3152a0f8c48d420d87ae19d45d8870b19f620ec4c941db803e37b2056c05312a502860ed89fd015a028422e8be512d603bc09e8d3513c9076e4fe80ad0142372c02280f189a203bc05ec13d1a6a2662050c0a1096502b61e689271b962562050cdcb171501de08089fd01e202f4050807710ca233c46b8493107a2244450845d07b219d45d88cfb027a2ed402285330f8221bc35a85130a7239e4360875a80ef218444e88d708ba0f6433a8bb119f604f4022853310de12ac22e83d90cea2ec402086771dbe1044333868f008a217444a83731ab212f44498bbd00ed02864fe80a10159048e107814900ed02b6493804515b2117429983d90cea2ec467d813d1a6a265a050c9fd0142128c6cb83e702460114056845d0a66306433b86750d1e2ec403b8bb504d6076c41e833b049e086c6418a9901f608341a38cf31339076e6f98df9137902b60228b8d07ae30f433a827117621c2c67d813d015a34d44d241238946365c1f389fd0952254a050c123043a076c553845d07b219d45d88cfb027a2ed41358045107a14cc050825d044234d4113898684bb34d43ef41db8246087460c867517622ed4135845d12d604f4022853303b6088412e8227050f34d44d6425d8e7237cc55041db83b620d44e3883b1a41076e22e804518320dcc4b5885d0cee19d409e8143028a19745d88667176a35640ed83211a6a1fa210ec123171a08741108045083a30f41358a8b044f093c152421d95520284409412392a624ac75a8123043a093c17d88e6843b24640f3c73902e737cc48d412388ba0f6433c85eb0cea199c33b865d0d1e3ad4091891d08ba0f6433c85eb0cea199c33b865d0d1e3ad40b987cf03b30474641417388ba00fc61b8d8b07ce0334758831b11d2)) (q (ReplayFast.packedGroup 6 0x2844fe80dd1c8a31c41c38dad014d0286078800f053e004a046c00f00260bb4038805300c20864078808d13fa082c137408d851a014c0bb810901fa0ac441c83f906d5004e007804701e23c54168400f811a0bb40388061043209342358ddb001e12740098e4713fa0284078806115b20b840aa8996814301840388219049a376c0098e4713fa11ac24e804503ba157c42e813f01420f240aa899a814305544ca408d814201c2007c3f9001d01c6544804701e201c407d824107ae19dc60480bd0346023205ec0f1008e09047488aa6811b0234565409581323c040aa408d81e2011c12082d313fa03740388105021e2a640308eab132101c6078804704820b42023cad1008e01c40308cc3040901c60308047017a143421e8061008e014c10c80bd01e20bb466a84a70ad60ad41f38ca913fa01c415881090216157c596407181e2084456c869702ad01265a4810f1631011e024807115de01840238cc3150a03c4011820d020604244fe8c1d03a901260308047017a01240468221094203440308cc301e20f5c33a8bb1178e025448e8a951d2e04244fe409581e2008c7488a6d047a0f9c48d82db1d2e382a046c0f1017a01840238cc300e202345568a951a7608f40008d0e811b0254078407180c2011c66180f1011a2a9a024c061008e330c078820d00e2088425080d1009101c605e8047041a08440308cc31559011e023807101e2018412d8395153101c60238061074e02f4078821116060e9c168823d04b62a72023c0bd008e0184078813900e20184250822101a2133c07880cf026e2bba067c0f1004601840d583d71a1e29b4735867703c60fac20c80ce82730184250822101a203c41068a850093088c16840478092011c03080f100e32aa40858105021e27f44c581af1529011e03080f100e2011c586810b020a043c4fe81b51351011e05e8139008e2a2a038c0f1004603ec05e806114da39ac1f38481039e03c40118d0f047a2a7407880231a1e078c09c8046809302f4108820d1559011e078810f020a0f5c33a8667071a19f42f086b90c7a19dc32e8d3b0002343c02380490abe12e403081ab14da0c7c0b4841907d2120c1dc84f1177a1a542f2861d0c62092c03881510c0a1444101829705ae136a108c0f11a760f5c0008c5a841b3174078400f849a003a05ec0bd15a201846628061040b0f441c58268817b081405e8ad082ab0be41fa8e82817b083405e8061008a129c281857b00c2055425b8370826f043c57f40bd84da04dc35f80f1176233ec09e8acb01f6043c08280bc841b0184661820d01e209fc1368211050e27f41688e9f0caa2594087893e850f0b440858109165d09fe13683cd026e09bc078413780c203c409b82c284df254c087893684db018412dc25b05850816553820515a108361068a92848b043c082882b1649088e11e8a94840b03c403082ed094208147484211847a2a82106c3cd1261078e11e8a9a83ab2eec4c341b595de06be06e8eaa827303c4156802300c231747358a6d01f6042424083e7039e2a6a007cddb02720ad4007417f84b63a4a0bcc1cf15dd05a624683eb06fd05561fb8039071211fc1f84145889e108a08ccd251b3d01c613785990a2d01860788a4100c201c41008de680e301840bc814502fe008469b89fd082e0f4410681af046a090c54c8169023201c42f8867707920f54196808e82330d9440889911cce04641538223042209fc1658baf02a906be2af80211822113c56983c9159905fe0f1814482a709dc188815282f32b2c10681451d1a09120b4c55f15a505160a28a8882af042c0da40e199662a12067c3e908850306236874880c303c40b4828d02fe025c011806103aa09b2030c16902fe002401183d102ae0ab40708179007e136420d80cf00c20e3c2f8865d08ae370c18f8c8b092a06bc06085e682f3055c0b483d102fe0024370817701060f340bc415793fa09b46c182bb02fe352c07d81690012025c1438a9906ca2b2c19f8d4d089a055c4c84287812e2a640468ad084db05a40bf86e1102108ee4888053100105fe0bf8a40837b014c487417f959e06f411d8aa704da05a40bf846284db2b2c23183d7080e102211dc1bd004205a40f18acb1a6627f435b823504862a641b2823b0555078e0f18920847707c46f541bd959e08ec4fe8169037a091c136817f154e2b440c183a7068109b60de8247046a09b42008c8515a109b60b4823b037a091c13683d106aa0ae20dec23b13fa05a40de826d02fe118c553426d84da0f34695894084db0a341e88d2b07c22d0a0dec9fd04da008403985ef176233ec09e8cc902fe06f41d38e4f0fc509b601080730be219dc136828707960ae62bc8958850f15e45c9426d9b4227f212fcee5138108ee5678169041a08ec0c182458d6e090c54c423b841a05a41e8838b04be00846878243101a0c0454c420d9c561ada0f2c49f193106f62bc8b4082d32a240788169037a079404ace91012a39aa0f2c0231e1229220dec16900463c320b4c00502d222ac0b48a4f03ca06f40b4820d1605085676d83d50cee17c46988afe841b15e4582849f103a1524102c2350a0907960de8169074e2c0a0dec16915e106360c6808882d303c4520814584721ada0a1c01b1e1104d622a8c10825f043c10a412380423c2208ec2390042116c60840f1800a) (q (ReplayFast.packedGroup 6 0x243df888d1116007c2658a6d064e395a02ac4cf0011013e004888e803b00142d4800b01b20704027801d07b219dc33e86750d1e19bc5d8864900f2015445788bf0f8a218c4608575081a00f42cb86d1028a16f42df8089088a053c0a68bf105ae09cc311405587b219dc2f880210bf201ca00ecb5116362d3441a88c514c615d4087801d01c9013e44a80d90b52002c0e08a3b04aa00846d580fb064a07042d48ab11556165c024c46d0f61003e2d4800b008e003c1a580550b5203640278049013616a453a83db0cee19f433c85f10cba19bc2f5808501fa22143df888f111a222c00f8d751cae165c2ba84d70b7902166c48d4b063e08d4240850b0ade16fc042810f14fa165c5404085964a165c52b40498b52013c02483d90cee1a3c03c808500db00846d5400f8b52011c005800f00ab2c8402a80b700da203a060c10f0aea0baa05bcb351176082c59b8575081a0a841114055821629d412188cc801f16a406c800f00aa077204dc025016e0f6433b865d191a026c3e540b7804a208c00440498b52013c1ec86770cf217c434785eb00f2021401082bb009220846ba8932810b03f44618e310f89012602482bb0402208203cca5314c2297c0978886801f03642d4826f0016013c00785a91935003e2d4800e80db28fc03c891e808f011c036836501b21b24042409b94ea002407e88e102ae2372036c36504aa011c06c8286809f0c540e0845508b6257c53e80791741011e06c80471b461584102404783ba0364137808f001d00ae0ee8da30409003e236820280172f94015800f0016011c564400b801600ac03680c10b12075c584800f01b20a7c1cd828f16cd011e002804e8057003c015800b00da0374023857b0b12161c09684650a56126c0d28505032a10ac26381cd032d011e036800f008e036413440558d920782023c04700aa08845df8ca7041901565ed8210808f00ac250850105de183c32b80e2801f2b54060803500da161c2bd800b01b20a14364800f008e026c02a852b063a0f3a04dc09b03c1011e66183b4801f030401a806d0b0e15ec00580b7008e0154295831d001d011e036800b018202dc25080d90d9207846538047039102de2c480350b0e15ec06c86c9016e05c402a8be10936074458140b78ab2078204dc191043e2efa023c06d00161284060858915de003c130804705fe366202ac12d08ca026c1f98055016d002e64f800a8543006c011882e80170944662800b04a2129466283b480170ed400583aa84d31b24134428797b60c8c3074085811e11b404241c188b611545a3406d838201b20c8c70d0e6a0a44390406d818201b40988cb680db01b4253850280db0eac14380c10a0e0ed4028802b054201b40c8819308650a860df850280170d74028800b0dc50a1e1438507046a0a7e5648ab31d222362143c28703b9038e62480e284d311b4134428f800a2e145c18bf512a10a1e5ea850284ff09c4390426f8b4a167c15f851f0ab509b600f8e5684d31d243ab85af0eb5096e0258c8080d313cc034424d948e0b32046c023011a2d6a0e4cca7177e087c0e44223821e1a4a108c02b0cae183c66882f100d9083666880e283831284281414183820834108845f1445036e06d8943143604fc4e140db80c223fc0a088ea8017036c0058d87175d07060e085d51449084622c845114410836230885108aa28ba105cb3508a22cda02bc05708ae3b1a102c7570eb616ac3ac42038f621ebc2d687a083c31cd43ab85b10eb507763ac87570b6e1cd20cbc1971206067a0ebc2e9113507560da874883a30e4c386410b919a042c59c41cf813200d441f80b68383121415040818102356a038c0711ba506d660f844f03c106be2d4846c8357115c4fe40d381a630d413b41a390ca055e0ac815682ff041c3084169807a08220acc14b089e349a0abc01d007a113c6e98d270cee19e40a6814f0cba17ac61b83831aea0fa40ff81f5035a345a0aac5951b5505462bf89ec8273090c6084137804a39a4646413588c2115c5b5411b804a3a2a007c00f15f1027e51e809f112d042e5bd8b8304f62dfa07ec86910be218c433886b004a024e2478e65012503e60118e911cbe395a078ce171d2103661e280a681a32e242bf8a708183023c06040cf847a3a4205ec10f1b5502b6011813516cd029e0078ab6814308e4608409f84862a5a046c08d00e5025e007840a811b17c433b8dd316bd01c633b868f0289019e06e86d307f204b410581c10165011e0bf811b008e140a031cbbb022a31440ac80d880c3051c18c40478b0e15ec04f8cf4807f140c07c842e801f2afc002c00f000a01841e8838b0a522b2c023803f01e2018c087810501f6011c69989fd00ce246c32a898880cf03c4023801b00c20f5c6878679046a074201fcd83007e0f5a031c013008d017e1d98251190900e604c8039049a0ad40aa8f01093a351201fc0f1185a006c01f8061035619d433c8bb10bd62ed467d8c2700be0a3c0eb80bb0666355416c86071a7a02b2023c0051021004e62f80f0801f018c002c005074e03c40238071012e2a9a002c06100e20864078800505da004c007808d00ce27f41058b27021e2e22033c0fb005605dc085810907ca2cb404c86d307f23b0405880b700ce0712046c01301f60bb4030807104320f5c33a8667011a07746b2813d096e) (ReplayFast.packedGroup 6 0x2de19e87928127142c253833d0e2d0246364866a80d7021403c81af1a5603645cd4049809216a406c825502da1154023847300d502160498ac3016e02142d4800f013602f423080908137024c5618085016e003c2d4809b01430ddc0c287348137024c05b80bd0b12026c77c86770be21974050889e810b02f419b80848137024c59e408581262dbc05e8093001e16a406080b7010a2c9406b80db01f6042404c82131c9e04f42408b2506a611840028ef9119219fc3128187019a09b43e4805300520144112809a81b7024c05b80bd018216a40078085164a036c06bc35308c2230477c867f0c4a3b9466e40c18126003c51480c1164a035c06d810901fe21d206dc8d100460b0206bc35308c223042b682c11df2006c33f88330c4a014c06d8cdc81833a3405e406b8b1216a4217806b01ae080a05ec00f0b5205042388748816f003c514809381262afa048c47302760242050c0231b12352c11a80fb1c36142a04dc1c51ae232aa049c00f0b5211cc03c409186ee06143d0408588e6138a03cc4550e91003e566800f0b52036404280791ded02260028aa2810b39b4036404980da165c2d480d9009101e62d2816302c20242024c68702c61d6a023c06d08aa165c2d480d908da02843d8834b0d92302c141400f80922b0c024800f00f2011c0498597065e16a406c86a116420d44042816305121e8a042c79b1b461e5a03cc049123e0124023809300f2021444c82710b2e308c11c8cb30c760d642fb85ef03f207cc31e86b917620a540dc851519ee0d3423c84c1029a3252042c5a9001628fa03cc0491549011e02380498092249403c80d9001e01245ca827101030a143904079801e2c04024c0490b52002c22a806d00f2318435080850102246c1a883d90cfa18f44858237053207ec3e840818d423184098845504e202241ec867d0cea18f45d88cf7196204f404d835108620a543ee82350101026e630880a811336c463a4085801e246400785a90016012403c806d0112318422a83d90cea19240b28a37010a2022044c00f150901e603680490b52002c03c80890d42165c22a83d90cfa19bc48d8e01124502262cb845504e20014350809b07b219dc33e86750d1e197431e86b90cde2ec432481b90a2a33dc63a8bc5196211e41db814f029a00040218445016e15fc21884c10d521aac3458089104a045c4da40b7816e38044c18117100102de3fc811712f5026e1388597013610c41388b17056e374c4d78675022e2ec463a88208137115452f8a531ba614947004079801e246400785a9001601240368a3708aa036403c83d90cea19240b280851012045c4c3408587b219dc32e8679004a00f46938c371cae37b40a7814d03fe07d40d685dd07be176a03cc45515e6374c33a8bb10c9205944d08117103600f40c6406d81b22b4a024c06d11a2003c2d4800b009201b406c8b95151a24942d480d904e2291411c8cb304f217dc31e81ed052a06dc2dc8589050a1e62036c0490b52002c00780d908aa01e40428093013601b2050c7b11b461e8204dc45504f2105c0bb8271000a026c2bf843107b219f433a86b9176206e414e8c75178a32c423c87c100861304352861b0226028445b83a11161028609982850ed9026e22a82791129024e0078a88810b036400785a90016012403c8a4f1112242c22a83d90cea2ec433b85f104e22f143618001046a380c2828307061101e65258455160e09e446b40498b52002c0078049148a2a3444f811d15ad012622a800f010a012448c806d84f22182024c08500da0094049800f0b52002c03c859708aa012413880a1000a0f6433b867d0cea1a3c32e863d0d722ec432481b9053a33dc5e28479076e053c0a68043088a130435486ab0d162274044c00517e205141c2856f09021934285823505250126042806d004a003c2d4800b00f2165c22a80d9112236ac60880fb046a1b2c1928048810b16a4005890b001e16a4005806d00f2115406c8a4f04e20f6433a8bb119ee2f146588001110604f422a8a4f0b2e16a46d58c1101f608d411e875b06860c941d8897a80f3036453c80d911ae009422a80a1160d01b60e085a900160f6433b85f11476003c0708894801f2f9c007889a809f31fc616400f801e2afa023c0d916e9003e02384cf00122aac06c800f1d1a16a4005845500f211545a18597009e008422a85f91821011e06c800f1d1a16a40058047076a01b45928a4504861ada036c45500463a340368e991821011e55580471d1a115403cc07900da008409c8b1a80f3298c036c59700f1011e023883312862d3c7188a60808f115474680470b2e01b40108139104224cc7188b1880db1154027ca530ff6006c1eb8dab182219f4186830b06bd011e41a894914c638c45aa400f801e22640078b6f001e013c0238b2100da2db203cc0890eb501b601180c0809f003c2d4800b166a296c023804f1641003e00780d900da02244688e6d11ad01b600785a900160364023808900f22c94036802315ae116c05e406d83822d1c530824500d901e67368085171a29e403c8a98811316a46d1859f0d92058c61c851f03ba30041544085969a298c58d804f857617d40974047801e16a41808046801f003c55f401d9b3e1a640b2400f801e133c2d4800b01b2007402780090f8e227c0d1889c80f3090c13d404f809e)))) (q (q (ReplayFast.packedGroup 6 0x9e40aa402981ba00a402e81151776026403180e907fe15341728e9d0e861b943ab82f50ea100ce06e887319021394282867b0a0500c609687ea805b193431385170d560602001c003151100ae2bb80c4801b049c0184003805a2b4455f83e3000600ac0348033001a0f8c49684690546007c53683e71a850036006806680672b54001802b159a2afc0348033026201846f88075008e01ac03f88110d460f5c08c899a80ff11a41eb86751762204400f8ded100600f413686d103e2033461e8481027a09ac159819880eb2afc03483d70cee19745678bd3102100ce1f1800d006501a61458acd00060f8c0158c611bc600ca015cabf07c63c2c4328acd157e00ac0348f0b017a0f6433a8bb110fa38f43e04069957e0f8c0158acd00d22194011823108ae2402034cabf00562b3403480c1074221e403c88a080d3090401181ab182100ae0158abf07c63c2c432402b957e00ac78588a680572afc03a802b000a000c23480690266306c2c28369033e066c2e980cd01460d241b7812b106d01d60158abf00062b34034807511b200141208e37015a0e845ce407588d201ec15a8075046a37ea03dc0051c6e2adc1d08ace80eb04b406083a107ae19dc32e88a10912107c341837e80d30d5c133402b80d200aa006c3e3001900c603a8e4e801b01ec018800c80eb212c7308eaa801b01ec092800d00fe03dc07a822500ea0b24115826306260a040c8407582ea07bc4bc83450321011e09884690033397404c8cf48007000c00c8b4100322e2c03a804700323af203acacd008e0f8c00c807512b2113c42381591a4e275409e8c5080eb2b3402383e30032000c042807512b2377c59483d70cea05fc0494075959a011c00c8095074201d453b4085959a011c1f18019000602144ac83d70cea23540e3809380c62752042c019159a011c04288d480eb04dc5cc404796e6006600c802d80062a9a00ccabf008e01d403083e3157e2b3400c8093016e254c0028813003e09b401e86a31bda120461e8add03e20a4455c802d15be09ac26284e9056614642e187a0816f204c00f80b71b9a258205bc1a915b1024e002809307422ae2049c0051bbe2ae40288a9b10fe2b642448751037e1b5203acabf008e2afc5668075089e0f8c49088111a4e056409e8c51132101d655f8acd003201841f1807500d60e84227809308de132c05b82590f2613d406280fb1be102de5088b2700f224da049c23f0aee094c20f8a2a80f324f442e40759bbe01ac1d08a99047e15dc20f8ace80c3311455f401980062b340498abf0032018403a8005166620b422780b680332afc0498003159a018400c8075800a22e200cc241000a2ccc227840d1ba60b4c13c823100f219dc4fe8a5900322c4c2f880dd056a03a403a8105137d018655f8acd01260304011800500c208c2049c89b01aa024c55f8acd1c6e008c118844f07422b6206ac003112a024c55f8acd00060354554844f081a09e449d83c514c5035655482411ba619dc2f88075020a011c059c0631315024e55f8acd01663c2c1e280928167000c44a8acd157e000c59d844f0462006c4064095800a2d8a042c44f04f22922001c00315a101de00d81688007029c1cd8abf000601ae0028ab680c3113c5ae403380c205bc38240038732000c116870d10ae20540fe87f68007000c0198abf078e01dc035804680ef000c5f58003157e2b3401683d90cee3024347807715322b2c776814904b900b62278aca80072afc00180d50181000e0598085157e2b341208005005a03544fe84571b420b4c13c82310cee299c001861319b21fb44bf402d957e00140598085159a03544fe84571b4208c433b8001000617c4309885d19b20de4016804711da085c49a402d93fa368433b85f106f2090430984570462000c66c82d3000a00b402580951b4219dc2f883790c26115c118800319b2001406b40959396025458f40d79392085c58e40d587360212059cacd157e02cc04240c1800a231a059c89b073602cc002812314c902ce1d380c107b219dc12085f100ea03ec604802d00ba0df406b80dd0da60fe423284810166101427f82e5038615bc3c787950ec21e440e982dd01a9035e0608005157209041ec86770be201d406e80051bfa04144c68eab152d0306002844d089e2fb45ae40bd88ae21f205bc01b0461021655f80851135024e46780ed11ad024642580de810b050c4084079821e37541f74073948e3bba035c07b00cf05bc0d98704809300145af404788de0752015c2650e2d00862d4802b01b21b2473680050b520214015807900ce0124010845501b2011c215856b073229ac465827915f5019e033850117b1019e0198389085611b2024c0790b5211cc03c80d90b5200ac3648085035e161c216842b0ab215ac060402b810a19ac06c85a900ce00aa010c4550b52008423987488043115404285a901b200842cb804901221ec469581ae809300842cb804880cf16a42a140498b52036402486c90eb5012606c85a900921d6c6d181dc809309bc3ad40218042133c035402188aa1d240498251046a021464b804908aa03640d788d707b219dc2f88073185a008403388048127021464b804908aa16a406c816d012602f42c38cc5016e10b42158559018307840c9853d016502de64b80b6817b036404284550092325c2d482c308da) (ReplayFast.packedGroup 6 0x1acc33e807480a3226c004801f07a201441d5407180762b2a028c051004e0374094815f031d01b600f894080d3007c5534061804a395a01dcbdd113500d601d8dd28063000c4fe402f87a200240018a00804306f4004401f800a2adc1cd8008801f369c09f800e802b048404c80351096016431786c5013a0b2a004c81100d6005400486a3078e248200ac3d100d9004e0ce83ce80132a2400a8bdd0011002e52384fe8013002400a800b003e004c1e5802f000a0f1c010813507aa19dc2f8865d07020e0c1f384810182352c6d381091d2a0dac4d84021800a0084463402f87960f1c4fe802f000a01841e8837d01362af2017c3d107960df44fe809b0062229a010c581019211341ea82291825004e0098ad0801300245ee80148013002c44d8009099e01c200ac00b002a0df41e88ef6802b01a45658021001601cc017892b00f6095c00f8be7002a374c60c890480f701fc03d8929003e0fec1eb8a6d0cee19e41f3868f0bd63ac40ec88f312e23714474407b80f6306433a89291d7e13ac717891280ff1ffc03f402f92b6020412b8be7003e00bc6fc81eb01f623ec22e8c190cee19741c1848111de1a3c2098e34802b005433b408186fa02041368481121a093c4b68959005e001400f8dcd07f6253c47a8d350132059c0b58ee0810301fc4ac821b049e00bc1fd826d090225b40e588ef022234d203fc3ad12b101ee4848ebf11f101d660c89ec80e700845658be71bf2264407789fc80430f4406c8085004101c61be83d10769017e07d83bb10e1008656980130016007c44d800907ae15fc72b8483091a19dc7488a6d0be2352c010810f07d210641dc84f104961474319402180120f5c33b85f11a96007c5368e57090215fc4a980fb07ce3a4411a81db06de07c40668ca11485004e065800b9512204400580130609002e00583cd154e002c44d806b00ea248400d850d1ae60f5c4018ded0cea0b640fb8bb107221b42005caa7002602040438029018200844fe800b07a2017c1d980050306027c61685f10cee001400d8ef916ce0c5c0388188801727f4005800507a20bdc5b1402187a201cc1e583b3000a07945af800507a200845b34073800a2d941e88529003601ec275807280f70f2c0028b6900f601fa039c0730d6619f47688bec80e704b40394087878e0206490889b007a006c6878ded187a08d4683407b88aa2d8c18b8b6680e70fe4369827d086901c611a8c1080cf2b5c71e89fe80c7043408389708027004c54440179762005a009c0131021005e0a38e2f0a22022a009caa7002601ac1e3801680772fcc04040179242005c214806b002e00ec5ec823507ae19dc604810080772f6464b824f0732022200bc89b002e2a640878c5e802f005c44d801b1a6e27f200bc01700f6226c27583030076249c27c83d70cee17c438f88e700ce242a01dc01b02ee00f40768acf07ae35cc6f488030cee19d41398275040e17c45d8871f010e02ec366401780f6226c181808d1252249c1eb86770cf217c42f5871f0db203ec0398255006e242c4738063179602640ad82f9019a00ec0588925002e0f9c1fa81a7055e3424038408d803605dc181803d159e0f5c2a48e311bda200c33a824b040e2ec431980870c1a3502044cae51c622922009c013010b0f1c0354081889e111a009caa70026248203fc4b1182101d61cc8ace80d30f4406c401380d2004c0bb8075159e01ee1cc806a80eb006c01e83d71ae601d433a8ded176207dc1038087029e053431a4075803600f41eb8d730cee19d44018ded0be22ec40fb871f010e0ccc05d81528027004c44d407380ce239a034c01300d227f469980c080d3004c490889b1a6601a400d803d07ae35cc6f486751006081c0fb8bb1010e0ccc05d80d280d30e6451540678072246a009cbe901f62f64127892100262adc1cc8acf1c622902031c3d71a32175a024c11f056a073a01fca4706f61c0a019c1bb07ad003e5d98cf680072a24001839b0065000e01f80d90006003c1e58285124209fc569403380662be40028afd006700fc55f80330796000c01083cb009100ce0318033157d018e06c8083157e00145b2827101b2020201fc097007d012e1ee83b70d5e0f4a01fc063155e000c01f806700c62afc04a83a10095018e01f800300c6019e63085a91bbe12d42b9875880c72afc031808907420dec126875080c7011c039403f951200fc568404b94ee15fc5cc403f954e226c03d8abe806700144a64003814e0f0c001402d874200a2001c5d1000500a60028b5c801700145b24003812e226c001800b005200b4584804b006500b655f8029074200145988abf0006002c014802d000a0e840308b66805b001406e825b074229945ae8239011900a65f1800b800600a40058b0908d20324578400b957e00a40318aa7159a000c267800501b200fc005895d173e29ec1388239196609e431d85f70bde07e40f9863d0d722ec414a8cf7065610ec220814d005900fe23485810fd6397407d813300ce24dc11e803e80cf352c2f786111321018e55f8029154e000c0308b9d0afe002c53d406188d20322014ca89159a2afc0148061000a0e84598406181b2250459d8b3f168609c461182b701662972014cabf0052011e002849080532afc0018029011e002c13c8a7a805300a4023829b01e1011e01180d1089e)) (q (ReplayFast.packedGroup 6 0x361fc8249048e2a6410b8a41122e0334010814b1321000e0058aa70062000400d803d001a000c568822f04922a6401c8a888007013456840018062002c286808300022a9c1d18399079d0006000800b154d0006018800100122b3400d803d0a1a0e5c0018a75066229947448bc1000b00b433681470bda180c4aa4003806200241cb8acf016a2ada000c037003600f4661800f002e001400083b30412026402c80250005003e0188cc5159e006c007817d0069003e0558a88801b006c007400b8016006c018800d18ea09c42fe80c70be2197411a82391a9603ec70b83bb14810036544800b959a002c00d800d001f2b2c45a89908003006c00288b500010036006800f001600c404c81151596143404180111532043c379401181e609547338a310d0d0036005800c801f003c0088ad0801f002c566800d93fa01dc565400b959a00c40058271018e08e400d803d045e0a34007899115a2385c0418a4109c60024233800c801f31d42fe8271018e197400d803d045e0a3400789fd15a208d400d8e170b123a4c240838507ce3c1460d844d08ce007400a400b801604f40a58e4f0065002e70f804f00162a6402782350da217f41ba83631511002e07d80310a1a020c1818243020604244fe80190002004c0054019803200ce1be80830066268a00cc467003100d61cb8af8806701546e84031804e2b4a017c30f178d00b60228cb880570e7c00440299a1a17f468f4027877e0362012c1150121008600d8d2c803f0a141818177027e1bec162871c800300044c7401780022b0a00ac0011591002e0008a3e8013000455f400580022db2001ca1f00030024023801f0012002c14680690006008c00b80011a6e0f5c68786770be2369c0d881e30092264a000c00b00d2000c00b8005004601bc00080cf01f20f5c53685890cee0f9c2f88b1d1b4e077c00a8988800701a41e8800900060084012400387a2007c5f18002804320a444d400380d2000c493857f1215005e1e88009051a00c2005c0210016005c015802700460852013c00b002e000c00483d100520874013402b802e002c000802b004e008c1eb8d0f0cee08d41ba8e16805700a400b800b0006089c0044029802e002c001800900ba0b7c2bf8a4e804f002c4554017803e2bc4005c021000600240298027002e002c1568922804f00240008d6100a600840018017004e0944432803318ba1624084893680430f4400480210059009e00480011ac2000c00f81e900ba15fc0ae40258006248200bc00900a601b4001c3d101b22b4c010800302ee009403780690046005c1eb8e5714da343c33b867d0cea120411a85f10cba18f45d88d4b01f60424013805f005209c467b813d02f60a5c0f880b901e900a61f381790001009e0bb8001073a3a4c2c080a0804b005c0008be50042020c1e880d9050a09fc4558021801601a40118017001208640018e5718ba120408485ba800727f400083d10012000c00b821901b210f40144017948201a40048047002d002e0058008802f15fc567400b8a8a0006568800900d6000403483a10b1500060048047004a0084034889b001600041e880090d36005c5678079004e05cc6d086770d1e01e46e28922804f01e46ff8027123612246d086770cba0dfc1f3867f0c4a01e422b823f1d6e107c2b78eaf11cd009e03c8930804b0084034889b00160142000cae100120f4434d800b002e00bc4928dcd07ae000433a8bb11a3e00940138df31649009e1eb867718121a3c24480270e722b5a013c3d10012000c5858057041d009624483d70cee19741bf83e707a200240018dff164a009411f841f0ade3abc4ca4025815e269a00bc3d100121a6c0158927005629d400580250096368433b865d19fa291c60486750c922ec422b8005028e2174020808b0086009c2068017099600d41f4844909da100c19a86890d1608cc36e82770fea351a013c02b15b200ac53a83d10012002c001869b004a012c6d086770cba33f41f38c09148e009c1f684ff0ade3abc0b7803f12ad012e1e880090006280a015c025001600241e8869b0096115c03c8d8d121500965708a470016009402d802b08ba3bc2012c00907a21a6c005802b000624946e683d70002009433a80af17620d9a015c3d10012000c75f89f0801718dc5f3800b00c200aa01fc01f028e00fa030ca75148e046c501402b9722002e31b82cf00162f9c5ee8df9036a3634030806300550186004805d13de01e411d400b80161424592400b803e0dec2448be717ba002c02dc06114f900a600f800907a2134a010c021008e0022010c02100d200a4028807111360f441f1805b159e117460c86770d1e302476b865d1afe000449080ef03ce134202dcb0308ba122460c86770d1e3024107833a80a30f44018800880530084034803b189e00a4025845d104e2902025c3d10012000c0a8402d8006282a014cebf14e9008644d86370012226c02883a100d200ec01489fd005a019401081a1059d0086004804b1532016c0398020809700240298577021a01d417d8235009501d6039890e805b00b400440298012226c01380691bca00a454c8ecb148100a60048051074200ec014407381de00144bf405180d2226c01d80511596007c1bd82cf0017291c004800b05f6030c004805d13da2604077815c801715dc11a8e7d0016) (q (ReplayFast.packedGroup 3 0xc2f786670015000e0028045001a2ed413580031b1208d456782a519120864520400d8bfe192c005c86d159d00160158ab680070024544802715a6000c011839f000a2adc520802f178e0d6c07d85fd046a385c32e83ba800b0e7c1d48cb30ffa17bc0528b60800718640044001902200c400580010006001400686d30902003c0548b92801f006c01e8c2d06da17bc2f98bb10bd6332c05f8d74801b00f459e8c2d0bde2ec4368818b04bd0016001800100622b4401e8c2d0bde2ec4368813d159a062c77389cf18a2019a001cacd0062002c0008009003600f40018aa707460e5c0068b9916c63a245e084b90009) (ReplayFast.packedGroup 2 0x483c11242000c000803a80072b2c0188005001201f4544800700060d3c006827101ce1434041801e80070014005800d000e000c568400d800a37e44c8400b933e2a62003c9fd17ce0016000889a8007104c275802901d6001c30b85688003002400183bd0001000e01880090c3200241d48005008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20628 : (runProg 6 (evenMask 217) (s20628,get4 s20628 0) p20628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s20628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R (R Z7418 u21 21) u85 85),Z1005,Z1005⟩,(R (R Z2193 u44 44) u59 59),Z3386⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z6942,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1195 u85 85),Z7555,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2541,Z3708⟩,⟨⟨Z675,(R (R Z7075 u44 44) u108 108),Z675,Z675⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7668 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2797,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z790,(R (R Z7313 u44 44) u108 108),Z790,Z790⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z7811,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z3198,(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z7462,Z1031,Z1031⟩,Z2348,Z3465⟩,⟨⟨(R u74 Z488 74),(R (R Z6967 u21 21) u85 85),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1248 u72 72),(R (R Z7586 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2580,Z3780⟩,⟨⟨(R u74 Z704 74),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1542,(R (R Z7705 u44 44) u108 108),Z1542,Z1542⟩,(R u121 Z2932 121),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z7333,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u100 Z1854 100),Z7833,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z3259 u123 123),(R (R Z5734 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6863 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1111,Z1111⟩,Z2392,Z3564⟩,⟨⟨(R u27 Z528 27),Z6996,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1380 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2618 u59 59),Z3837⟩,⟨⟨Z728,(R (R Z7130 u44 44) u108 108),Z728,Z728⟩,⟨(R u91 Z1591 91),(R (R Z7751 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2976 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7355 u44 44) u108 108),Z924,Z924⟩,(R u103 (R u101 Z1988 101) 103),Z3294,(R (R Z6718 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6888 u21 21) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),Z7526,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2455,Z3637⟩,⟨⟨(R u74 Z605 74),Z7027,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1422 91),(R (R Z7623 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u100 Z2687 100),Z3890⟩,⟨⟨Z758,Z7159,Z758,Z758⟩,⟨Z1642,(R (R Z7778 u44 44) u108 108),Z1642,Z1642⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨(R u91 Z970 91),Z7388,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u57 Z2076 57),Z3326,Z6768⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z6806 u21 21) u85 85),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1011,Z7426,Z1011,Z1011⟩,(R (R Z2220 u108 108) u123 123),Z3432⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z6952 u44 44) u108 108),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1199,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1199,Z1199⟩,Z2553,Z3721⟩,⟨⟨Z685,Z7079,Z685,Z685⟩,⟨Z1510,(R (R Z7672 u44 44) u108 108),Z1510,Z1510⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R Z7321 u21 21) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7819 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3204,(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6836,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1035,(R (R Z7469 u44 44) u108 108),Z1035,Z1035⟩,(R Z2355 u38 38),Z3489⟩,⟨⟨(R u74 Z499 74),Z6972,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7591 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2587,Z3791⟩,⟨⟨(R u74 Z708 74),(R (R Z7104 u21 21) u85 85),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1554 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2942 121),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7339,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u100 Z1863 100),Z7849,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z3264,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6867 u44 44) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1115,(R (R Z7498 u21 21) u85 85),Z1115,Z1115⟩,(R Z2406 u39 39),Z3577⟩,⟨⟨(R u91 Z555 91),Z7004,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z7611 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2644 u123 123),Z3860⟩,⟨⟨Z737,Z7135,Z737,Z737⟩,⟨(R u91 Z1598 91),Z7755,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2980 121),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z931,(R (R Z7363 u44 44) u108 108),Z931,Z931⟩,(R u103 (R u101 Z1998 101) 103),Z3302,Z6726⟩⟩,⟨⟨⟨(R u100 Z182 100),Z6897,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1146 u85 85),Z7535,(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2477,Z3644⟩,⟨⟨Z619,Z7057,Z619,Z619⟩,⟨(R u91 Z1426 91),(R (R Z7629 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2695 u120 120),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z764,Z7170,Z764,Z764⟩,⟨Z1648,Z7788,Z1648,Z1648⟩,(R u121 Z3138 121),Z5072⟩,⟨⟨(R u91 Z979 91),(R (R Z7398 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2122,Z3352,Z6777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R (R Z7437 u44 44) u108 108),Z1021,Z1021⟩,(R u37 Z2284 37),Z3441⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6959 u21 21) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1206,(R (R Z7575 u21 21) u85 85),Z1206,Z1206⟩,Z2558,Z3746⟩,⟨⟨(R Z694 u10 10),Z7089,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1527,Z7682,Z1527,Z1527⟩,Z2821,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z815,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z815,Z815⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z7823 u44 44) u108 108),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z3209,(R (R Z5484 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6841 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z7475,Z1040,Z1040⟩,(R (R Z2377 u102 102) u109 109),Z3527⟩,⟨⟨(R u74 Z507 74),Z6983,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1345 74),(R (R Z7595 u21 21) u85 85),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2591,Z3813⟩,⟨⟨Z712,(R (R Z7111 u44 44) u108 108),Z712,Z712⟩,⟨(R u27 Z1566 27),(R (R Z7734 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2949 57),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z896,Z7344,Z896,Z896⟩,(R (R u100 Z1868 100) u108 108),Z3271,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z7506,Z1134,Z1134⟩,Z2438,Z3596⟩,⟨⟨Z582,(R (R Z7017 u44 44) u108 108),Z582,Z582⟩,⟨(R u27 Z1396 27),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2649,Z3866⟩,⟨⟨Z745,Z7151,Z745,Z745⟩,⟨Z1621,Z7761,Z1621,Z1621⟩,(R (R Z3073 u44 44) u59 59),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z935,(R (R Z7378 u44 44) u108 108),Z935,Z935⟩,Z2011,(R Z3311 u120 120),(R (R Z6735 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6921,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1158,(R (R Z7546 u44 44) u108 108),Z1158,Z1158⟩,Z2485,Z3663⟩,⟨⟨(R Z642 u5 5),Z7062,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R (R Z7645 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u37 Z2714 37),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z773,(R (R Z7300 u44 44) u108 108),Z773,Z773⟩,⟨Z1653,(R (R Z7799 u44 44) u108 108),Z1653,Z1653⟩,Z3172,Z5165⟩,⟨⟨Z989,Z7406,Z989,Z989⟩,Z2148,Z3373,Z6789⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6816 u21 21) u85 85),Z35,Z35⟩,⟨Z1027,(R (R Z7446 u44 44) u108 108),Z1027,Z1027⟩,Z2336,Z3451⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6963 u21 21) u85 85),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2571,Z3757⟩,⟨⟨Z700,(R (R Z7095 u21 21) u85 85),Z700,Z700⟩,⟨Z1533,Z7693,Z1533,Z1533⟩,(R (R Z2854 u117 117) u120 120),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z7329 u21 21) u85 85),Z826,Z826⟩,⟨(R u100 Z1847 100),(R (R Z7827 u44 44) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3231,(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z7490 u21 21) u85 85),Z1107,Z1107⟩,Z2382,Z3542⟩,⟨⟨(R u74 Z511 74),Z6992,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1353 74),(R (R Z7599 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2600,Z3824⟩,⟨⟨(R u74 Z716 74),Z7122,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1584 91),Z7744,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2955 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z914,Z7349,Z914,Z914⟩,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3280,(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z7522,Z1138,Z1138⟩,Z2445,Z3620⟩,⟨⟨(R u74 Z593 74),(R (R Z7021 u44 44) u108 108),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1402 27),(R (R Z7619 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2670 u36 36) u56 56),Z3881⟩,⟨⟨Z753,(R (R Z7155 u44 44) u108 108),Z753,Z753⟩,⟨Z1634,Z7766,Z1634,Z1634⟩,(R (R Z3099 u108 108) u123 123),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z945 27),Z7383,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3317,Z6744⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6933 u21 21) u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1180,(R (R Z7550 u44 44) u108 108),Z1180,Z1180⟩,(R u57 Z2499 57),Z3691⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7068,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1483,(R (R Z7653 u44 44) u108 108),Z1483,Z1483⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z778,(R (R Z7307 u21 21) u85 85),Z778,Z778⟩,⟨Z1657,Z7803,Z1657,Z1657⟩,Z3186,(R (R Z5183 u56 56) u120 120)⟩,⟨⟨Z1000,(R (R Z7412 u21 21) u85 85),Z1000,Z1000⟩,(R u74 Z2161 74),Z3380,Z6795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1007,(R (R Z7419 u21 21) u85 85),Z1007,Z1007⟩,(R (R Z2194 u44 44) u59 59),Z3390⟩,⟨⟨Z300,(R (R Z6946 u21 21) u85 85),Z300,Z300⟩,⟨(R Z1196 u85 85),(R (R Z7567 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2544,Z3713⟩,⟨⟨Z679,Z7076,Z679,Z679⟩,⟨Z1500,(R (R Z7669 u44 44) u108 108),Z1500,Z1500⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z7314,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7814,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z3199,(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6832 u44 44) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z7463,Z1032,Z1032⟩,(R Z2350 u38 38),Z3472⟩,⟨⟨(R u74 Z489 74),(R (R Z6968 u21 21) u85 85),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1249 u120 120),(R (R Z7588 u21 21) u85 85),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2583,Z3784⟩,⟨⟨Z705,(R (R Z7101 u21 21) u85 85),Z705,Z705⟩,⟨Z1547,(R (R Z7712 u44 44) u108 108),Z1547,Z1547⟩,(R u121 Z2933 121),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z7336 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u100 Z1856 100),Z7834,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R Z3260 u123 123),(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6864 u44 44) u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,(R (R Z7495 u21 21) u85 85),Z1112,Z1112⟩,Z2401,Z3572⟩,⟨⟨(R u27 Z531 27),Z6997,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2623,Z3839⟩,⟨⟨Z729,Z7132,Z729,Z729⟩,⟨(R u91 Z1592 91),(R (R Z7752 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2977 121),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z927,Z7357,Z927,Z927⟩,(R u103 (R u101 Z1995 101) 103),Z3296,Z6719⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6891,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z7529,(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2464,Z3639⟩,⟨⟨Z608,Z7030,Z608,Z608⟩,⟨(R u91 Z1423 91),(R (R Z7624 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2688,Z3891⟩,⟨⟨Z760,Z7160,Z760,Z760⟩,⟨Z1643,(R (R Z7779 u44 44) u108 108),Z1643,Z1643⟩,(R u57 Z3112 57),Z5065⟩,⟨⟨(R u91 Z971 91),Z7389,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2093 121),Z3337,(R (R Z6772 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6807 u21 21) u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1014,(R (R Z7427 u44 44) u108 108),Z1014,Z1014⟩,(R (R Z2221 u108 108) u123 123),Z3433⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z6953,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1200 u85 85),(R (R Z7572 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2554,Z3722⟩,⟨⟨Z686,(R (R Z7082 u21 21) u85 85),Z686,Z686⟩,⟨Z1514,Z7673,Z1514,Z1514⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z7322 u21 21) u85 85),Z804,Z804⟩,⟨Z1765,(R (R Z7820 u44 44) u108 108),Z1765,Z1765⟩,Z3205,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,(R (R Z7470 u44 44) u108 108),Z1036,Z1036⟩,Z2367,Z3508⟩,⟨⟨(R u74 Z501 74),(R (R Z6975 u44 44) u108 108),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7592 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2588,Z3792⟩,⟨⟨(R u74 Z709 74),(R (R Z7105 u21 21) u85 85),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1559 27),(R (R Z7717 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z883,Z7340,Z883,Z883⟩,(R (R u100 Z1865 100) u108 108),Z3265,(R (R Z5813 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6869,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),(R (R Z7499 u21 21) u85 85),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R Z2431 u109 109),Z3578⟩,⟨⟨Z560,Z7007,Z560,Z560⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2645 u123 123),Z3861⟩,⟨⟨Z739,Z7136,Z739,Z739⟩,⟨Z1606,Z7756,Z1606,Z1606⟩,(R u121 Z2981 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z932,Z7364,Z932,Z932⟩,(R u103 (R u101 Z1999 101) 103),Z3303,Z6727⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6900,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1148,Z7537,Z1148,Z1148⟩,Z2481,Z3645⟩,⟨⟨Z621,Z7058,Z621,Z621⟩,⟨(R u91 Z1427 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u37 Z2703 37),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z766,(R (R Z7294 u21 21) u85 85),Z766,Z766⟩,⟨Z1649,Z7790,Z1649,Z1649⟩,(R u121 Z3144 121),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨(R u91 Z980 91),Z7403,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2134,Z3353,(R (R Z6780 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6812 u21 21) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z7438,Z1022,Z1022⟩,(R u37 Z2285 37),Z3443⟩,⟨⟨Z406,(R (R Z6960 u21 21) u85 85),Z406,Z406⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7576 u21 21) u85 85),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2560,Z3749⟩,⟨⟨Z695,Z7090,Z695,Z695⟩,⟨Z1528,Z7688,Z1528,Z1528⟩,Z2824,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z822,(R (R Z7326 u21 21) u85 85),Z822,Z822⟩,⟨(R u100 Z1799 100),(R (R Z7824 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3210,(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z7478,Z1041,Z1041⟩,(R (R Z2379 u102 102) u109 109),Z3530⟩,⟨⟨(R u74 Z508 74),(R (R Z6985 u44 44) u108 108),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1347 74),(R (R Z7596 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2592,Z3816⟩,⟨⟨Z713,Z7118,Z713,Z713⟩,⟨(R u27 Z1570 27),Z7735,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2950 57),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z905,(R (R Z7346 u44 44) u108 108),Z905,Z905⟩,(R (R u100 Z1869 100) u108 108),Z3274,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,Z7512,Z1135,Z1135⟩,Z2439,Z3603⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7018 u44 44) u108 108),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1399 27),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2651,Z3868⟩,⟨⟨Z747,(R (R Z7152 u44 44) u108 108),Z747,Z747⟩,⟨Z1622,Z7762,Z1622,Z1622⟩,(R Z3074 u59 59),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z936,(R (R Z7379 u44 44) u108 108),Z936,Z936⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R Z3314 u120 120),Z6736⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6926,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1167,(R (R Z7547 u44 44) u108 108),Z1167,Z1167⟩,(R Z2486 u108 108),Z3670⟩,⟨⟨(R Z665 u69 69),Z7063,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7646,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2753,(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z774,Z7301,Z774,Z774⟩,⟨Z1654,(R (R Z7800 u44 44) u108 108),Z1654,Z1654⟩,Z3173,Z5171⟩,⟨⟨Z990,Z7407,Z990,Z990⟩,(R u74 Z2150 74),Z3375,Z6790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6819,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z7448,Z1028,Z1028⟩,Z2341,Z3452⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1229,(R (R Z7582 u21 21) u85 85),Z1229,Z1229⟩,Z2574,Z3763⟩,⟨⟨Z701,(R (R Z7096 u21 21) u85 85),Z701,Z701⟩,⟨Z1537,Z7695,Z1537,Z1537⟩,(R u57 Z2926 57),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7330 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u100 Z1848 100),(R (R Z7828 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z3233 u59 59),(R (R Z5583 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6851,Z88,Z88⟩,⟨Z1108,(R (R Z7491 u21 21) u85 85),Z1108,Z1108⟩,Z2386,Z3546⟩,⟨⟨(R u27 Z518 27),Z6993,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1355 u89 89),(R (R Z7602 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2604,Z3830⟩,⟨⟨Z717,Z7124,Z717,Z717⟩,⟨(R u91 Z1585 91),(R (R Z7748 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2973 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z918,Z7350,Z918,Z918⟩,(R u103 (R u101 Z1985 101) 103),Z3283,(R (R Z5869 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,Z6881,Z139,Z139⟩,⟨Z1139,Z7523,Z1139,Z1139⟩,Z2449,Z3632⟩,⟨⟨Z596,Z7022,Z596,Z596⟩,⟨(R u27 Z1403 27),(R (R Z7620 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2672 u36 36) u56 56),Z3883⟩,⟨⟨Z754,(R (R Z7156 u44 44) u108 108),Z754,Z754⟩,⟨Z1636,(R (R Z7769 u44 44) u108 108),Z1636,Z1636⟩,(R Z3100 u123 123),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z954 27),Z7384,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3319,Z6745⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6935,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1181,(R (R Z7551 u44 44) u108 108),Z1181,Z1181⟩,(R u121 Z2523 121),Z3692⟩,⟨⟨Z671,(R (R Z7069 u21 21) u85 85),Z671,Z671⟩,⟨(R (R Z1494 u85 85) u89 89),Z7658,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z780,Z7309,Z780,Z780⟩,⟨Z1658,Z7804,Z1658,Z1658⟩,Z3192,(R (R Z5187 u56 56) u120 120)⟩,⟨⟨Z1001,(R (R Z7415 u21 21) u85 85),Z1001,Z1001⟩,(R u74 Z2162 74),Z3382,Z6796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6804,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,(R (R Z7420 u21 21) u85 85),Z1008,Z1008⟩,(R (R Z2217 u108 108) u123 123),Z3401⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6948,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z7568 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2547,Z3716⟩,⟨⟨Z680,Z7077,Z680,Z680⟩,⟨Z1501,(R (R Z7670 u44 44) u108 108),Z1501,Z1501⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z801 u8 8),Z7315,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1737 u33 33) u38 38),Z7817,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z3200,(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,Z7467,Z1033,Z1033⟩,(R Z2351 u38 38),Z3475⟩,⟨⟨(R u74 Z497 74),(R (R Z6969 u21 21) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7589 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2585,Z3786⟩,⟨⟨Z706,(R (R Z7102 u21 21) u85 85),Z706,Z706⟩,⟨Z1550,(R (R Z7713 u44 44) u108 108),Z1550,Z1550⟩,(R u121 Z2939 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7337,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u100 Z1857 100),Z7836,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z3262 u123 123),(R (R Z5807 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6865 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,(R (R Z7496 u21 21) u85 85),Z1113,Z1113⟩,(R Z2403 u39 39),Z3574⟩,⟨⟨(R u91 Z544 91),Z6999,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R (R Z7608 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2626,Z3854⟩,⟨⟨Z732,Z7133,Z732,Z732⟩,⟨(R u91 Z1596 91),(R (R Z7753 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2978 121),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z929,Z7359,Z929,Z929⟩,(R u103 (R u101 Z1996 101) 103),Z3297,Z6721⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6894 u44 44) u108 108),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),(R (R Z7532 u44 44) u108 108),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2465,Z3641⟩,⟨⟨(R Z616 u108 108),Z7033,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z7627 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u100 Z2689 100),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z761,Z7161,Z761,Z761⟩,⟨Z1646,(R (R Z7780 u44 44) u108 108),Z1646,Z1646⟩,(R u57 Z3118 57),Z5066⟩,⟨⟨(R u91 Z973 91),Z7392,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2112 u97 97) u109 109),Z3341,Z6773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6808 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z7428,Z1016,Z1016⟩,(R u37 Z2278 37),Z3434⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z6954,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1201,(R (R Z7573 u21 21) u85 85),Z1201,Z1201⟩,Z2555,Z3724⟩,⟨⟨Z687,Z7085,Z687,Z687⟩,⟨Z1520,Z7674,Z1520,Z1520⟩,Z2806,(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z809,(R (R Z7323 u21 21) u85 85),Z809,Z809⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R Z7821 u44 44) u108 108),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,Z3207,(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R (R Z7471 u44 44) u108 108),Z1038,Z1038⟩,Z2371,Z3509⟩,⟨⟨(R u74 Z504 74),Z6976,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1307,(R (R Z7593 u21 21) u85 85),Z1307,Z1307⟩,Z2589,Z3799⟩,⟨⟨(R u74 Z710 74),(R (R Z7106 u21 21) u85 85),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1564 27),Z7719,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2947 57),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z887,Z7341,Z887,Z887⟩,(R (R u100 Z1866 100) u108 108),Z3268,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6870,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z7502,Z1132,Z1132⟩,Z2435,Z3579⟩,⟨⟨Z565,Z7012,Z565,Z565⟩,⟨Z1394,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1394,Z1394⟩,(R Z2646 u123 123),Z3862⟩,⟨⟨Z742,(R (R Z7138 u44 44) u108 108),Z742,Z742⟩,⟨Z1615,Z7757,Z1615,Z1615⟩,(R u121 Z2982 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z933,Z7373,Z933,Z933⟩,(R u103 (R u101 Z2000 101) 103),Z3306,Z6729⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6917,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1154,(R (R Z7539 u44 44) u108 108),Z1154,Z1154⟩,(R Z2482 u108 108),Z3651⟩,⟨⟨Z622,Z7059,Z622,Z622⟩,⟨(R u91 Z1428 91),Z7633,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u37 Z2708 37),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z771,Z7296,Z771,Z771⟩,⟨Z1650,(R (R Z7797 u44 44) u108 108),Z1650,Z1650⟩,(R (R Z3155 u109 109) u117 117),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨(R u91 Z982 91),(R (R Z7404 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2140 u10 10) u44 44),Z3359,Z6785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6814 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z7440,Z1025,Z1025⟩,(R u37 Z2291 37),Z3446⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z6961 u21 21) u85 85),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7578 u21 21) u85 85),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2561,Z3750⟩,⟨⟨(R u74 Z698 74),Z7091,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1530,(R (R Z7690 u44 44) u108 108),Z1530,Z1530⟩,(R (R Z2830 u39 39) u56 56),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R Z7327 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u100 Z1801 100),(R (R Z7825 u44 44) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z3211,(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6846,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1095,Z7482,Z1095,Z1095⟩,(R (R Z2380 u102 102) u109 109),Z3539⟩,⟨⟨(R u74 Z509 74),Z6986,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1350 74),(R (R Z7597 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2593,Z3817⟩,⟨⟨(R u74 Z714 74),Z7119,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1571 27),Z7742,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2953 57),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z909,Z7347,Z909,Z909⟩,(R (R u100 Z1870 100) u108 108),Z3276,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R (R Z7515 u44 44) u108 108),Z1136,Z1136⟩,Z2443,Z3613⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z7019 u44 44) u108 108),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1400 27),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2656,Z3875⟩,⟨⟨Z751,(R (R Z7153 u44 44) u108 108),Z751,Z751⟩,⟨Z1626,Z7764,Z1626,Z1626⟩,(R (R Z3075 u44 44) u59 59),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z938 27),(R (R Z7380 u44 44) u108 108),(R u27 Z938 27),(R u27 Z938 27)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z3315 u120 120),Z6737⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6927,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1168,(R (R Z7548 u44 44) u108 108),Z1168,Z1168⟩,(R Z2487 u108 108),Z3689⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7064,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1470 u25 25),Z7647,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2762,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z775,Z7303,Z775,Z775⟩,⟨Z1655,(R (R Z7801 u44 44) u108 108),Z1655,Z1655⟩,Z3174,(R (R Z5174 u56 56) u120 120)⟩,⟨⟨Z992,Z7408,Z992,Z992⟩,(R u74 Z2152 74),Z3376,Z6792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6822 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R (R Z7454 u44 44) u108 108),Z1029,Z1029⟩,Z2342,Z3462⟩,⟨⟨(R u65 Z443 65),(R (R Z6965 u21 21) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1232,(R (R Z7584 u21 21) u85 85),Z1232,Z1232⟩,Z2577,Z3775⟩,⟨⟨(R u74 Z702 74),(R (R Z7097 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1538,(R (R Z7698 u44 44) u108 108),Z1538,Z1538⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7331 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u100 Z1850 100),(R (R Z7829 u44 44) u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z3234 u59 59),(R (R Z5676 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,(R (R Z7492 u21 21) u85 85),Z1109,Z1109⟩,Z2388,Z3550⟩,⟨⟨(R u27 Z522 27),(R (R Z6994 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7604 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2606,Z3833⟩,⟨⟨Z724,Z7125,Z724,Z724⟩,⟨(R u91 Z1586 91),(R (R Z7749 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2974 121),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z920,Z7351,Z920,Z920⟩,(R u103 (R u101 Z1986 101) 103),(R Z3285 u56 56),(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6882,Z141,Z141⟩,⟨Z1140,(R (R Z7524 u44 44) u108 108),Z1140,Z1140⟩,Z2450,Z3633⟩,⟨⟨(R u74 Z602 74),Z7023,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1404 27),(R (R Z7621 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2673 u36 36) u56 56),Z3885⟩,⟨⟨Z755,(R (R Z7157 u44 44) u108 108),Z755,Z755⟩,⟨Z1640,(R (R Z7776 u44 44) u108 108),Z1640,Z1640⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z7386,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u57 Z2067 57),Z3321,Z6765⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z6939 u44 44) u108 108),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1182,Z7552,Z1182,Z1182⟩,(R u121 Z2529 121),Z3694⟩,⟨⟨Z673,Z7071,Z673,Z673⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7660 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2778 u38 38),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z781,Z7310,Z781,Z781⟩,⟨Z1712,Z7807,Z1712,Z1712⟩,Z3193,(R (R Z5188 u56 56) u120 120)⟩,⟨⟨Z1002,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z1002,Z1002⟩,(R u74 Z2163 74),Z3384,Z6798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,(R (R Z7422 u21 21) u85 85),Z1009,Z1009⟩,(R (R Z2219 u108 108) u123 123),Z3403⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z6949,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1198 u85 85),(R (R Z7570 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2551,Z3718⟩,⟨⟨Z681,Z7078,Z681,Z681⟩,⟨Z1508,(R (R Z7671 u44 44) u108 108),Z1508,Z1508⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R (R Z7320 u21 21) u85 85),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u100 Z1752 100),(R (R Z7818 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z3201,(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R (R Z7468 u44 44) u108 108),Z1034,Z1034⟩,(R Z2353 u38 38),Z3477⟩,⟨⟨(R u74 Z498 74),(R (R Z6970 u21 21) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2586,Z3789⟩,⟨⟨Z707,(R (R Z7103 u21 21) u85 85),Z707,Z707⟩,⟨Z1552,(R (R Z7714 u44 44) u108 108),Z1552,Z1552⟩,(R u121 Z2940 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u65 Z872 65),Z7338,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u100 Z1860 100),Z7837,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z3263 u123 123),(R (R Z5811 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6866 u44 44) u108 108),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R Z7497 u21 21) u85 85),Z1114,Z1114⟩,(R Z2404 u39 39),Z3575⟩,⟨⟨(R u91 Z548 91),(R (R Z7002 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R (R Z7609 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2642 u123 123),Z3858⟩,⟨⟨Z733,Z7134,Z733,Z733⟩,⟨(R u91 Z1597 91),Z7754,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2979 121),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z930,Z7360,Z930,Z930⟩,(R u103 (R u101 Z1997 101) 103),Z3300,(R (R Z6724 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6896,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1145 u85 85),Z7533,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2476,Z3642⟩,⟨⟨Z618,(R (R Z7055 u21 21) u85 85),Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R Z7628 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u100 Z2693 100),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z763,Z7167,Z763,Z763⟩,⟨Z1647,(R (R Z7781 u44 44) u108 108),Z1647,Z1647⟩,(R u121 Z3132 121),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨(R u91 Z977 91),Z7395,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2117,Z3351,Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6810 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z7429,Z1018,Z1018⟩,(R u37 Z2281 37),Z3437⟩,⟨⟨(R u103 Z346 103),Z6957,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1202,(R (R Z7574 u21 21) u85 85),Z1202,Z1202⟩,Z2557,Z3743⟩,⟨⟨Z691,(R (R Z7088 u44 44) u108 108),Z691,Z691⟩,⟨Z1526,Z7675,Z1526,Z1526⟩,Z2819,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z813,(R (R Z7324 u21 21) u85 85),Z813,Z813⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R Z7822 u44 44) u108 108),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,Z3208,(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6840,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1039,Z7474,Z1039,Z1039⟩,(R (R Z2376 u102 102) u109 109),Z3512⟩,⟨⟨(R u74 Z506 74),Z6982,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7594 u21 21) u85 85),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2590,Z3811⟩,⟨⟨Z711,Z7108,Z711,Z711⟩,⟨(R u27 Z1565 27),Z7721,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2948 57),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z890,Z7343,Z890,Z890⟩,(R u100 Z1867 100),Z3270,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6871,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R (R Z7505 u44 44) u108 108),Z1133,Z1133⟩,Z2437,Z3589⟩,⟨⟨Z570,(R (R Z7016 u44 44) u108 108),Z570,Z570⟩,⟨(R u27 Z1395 27),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2647,Z3863⟩,⟨⟨Z744,Z7141,Z744,Z744⟩,⟨Z1620,Z7759,Z1620,Z1620⟩,Z3052,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z7377 u44 44) u108 108),Z934,Z934⟩,(R u103 Z2009 103),Z3309,Z6732⟩⟩,⟨⟨⟨Z247,(R (R Z6919 u21 21) u85 85),Z247,Z247⟩,⟨Z1157,Z7542,Z1157,Z1157⟩,(R Z2483 u108 108),Z3661⟩,⟨⟨(R Z640 u5 5),(R (R Z7061 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R (R Z7636 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u37 Z2712 37),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z772,Z7297,Z772,Z772⟩,⟨Z1652,(R (R Z7798 u44 44) u108 108),Z1652,Z1652⟩,Z3158,(R (R Z5134 u56 56) u120 120)⟩,⟨⟨Z985,Z7405,Z985,Z985⟩,(R (R Z2141 u10 10) u44 44),Z3372,Z6787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6815 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1026,Z7441,Z1026,Z1026⟩,Z2329,Z3449⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6962 u21 21) u85 85),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7579 u21 21) u85 85),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2563,Z3756⟩,⟨⟨Z699,Z7092,Z699,Z699⟩,⟨Z1531,Z7691,Z1531,Z1531⟩,(R (R Z2831 u39 39) u56 56),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z825 u72 72),(R (R Z7328 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u100 Z1845 100),(R (R Z7826 u44 44) u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3219,(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6849 u44 44) u108 108),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1106,(R (R Z7489 u21 21) u85 85),Z1106,Z1106⟩,(R Z2381 u102 102),Z3540⟩,⟨⟨(R u74 Z510 74),Z6988,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1352 74),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2594,Z3823⟩,⟨⟨(R u74 Z715 74),(R (R Z7121 u44 44) u108 108),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1580 91),Z7743,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2954 57),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z911,Z7348,Z911,Z911⟩,(R u37 Z1885 37),Z3277,(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z7520,Z1137,Z1137⟩,Z2444,Z3615⟩,⟨⟨(R u74 Z592 74),(R (R Z7020 u44 44) u108 108),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1401 27),(R (R Z7618 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2662,Z3880⟩,⟨⟨Z752,(R (R Z7154 u44 44) u108 108),Z752,Z752⟩,⟨Z1628,Z7765,Z1628,Z1628⟩,(R (R Z3076 u44 44) u59 59),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z941 27),(R (R Z7381 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R Z3316 u120 120),(R (R Z6741 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z6928,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1170 u21 21),(R (R Z7549 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u57 Z2490 57),Z3690⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7065,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1476,Z7650,Z1476,Z1476⟩,(R (R Z2774 u38 38) u56 56),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z777,Z7304,Z777,Z777⟩,⟨Z1656,(R (R Z7802 u44 44) u108 108),Z1656,Z1656⟩,Z3178,Z5177⟩,⟨⟨Z999,Z7410,Z999,Z999⟩,Z2160,Z3378,(R (R Z6793 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R (R Z7461 u44 44) u108 108),Z1030,Z1030⟩,Z2345,Z3463⟩,⟨⟨(R u65 Z450 65),(R (R Z6966 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,(R (R Z7585 u21 21) u85 85),Z1238,Z1238⟩,Z2579,Z3776⟩,⟨⟨(R u74 Z703 74),(R (R Z7099 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,Z7699,Z1539,Z1539⟩,(R u121 Z2931 121),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7332,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u100 Z1851 100),(R (R Z7832 u44 44) u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z3258 u123 123),(R (R Z5703 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R (R Z7493 u21 21) u85 85),Z1110,Z1110⟩,Z2389,Z3563⟩,⟨⟨(R u27 Z524 27),Z6995,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2616 u59 59),Z3835⟩,⟨⟨Z726,Z7126,Z726,Z726⟩,⟨(R u91 Z1590 91),(R (R Z7750 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2975 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z922,Z7353,Z922,Z922⟩,(R u103 (R u101 Z1987 101) 103),(R Z3288 u56 56),Z6717⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6887,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1141,Z7525,Z1141,Z1141⟩,Z2451,Z3635⟩,⟨⟨(R u74 Z603 74),Z7024,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1421 91),(R (R Z7622 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u100 Z2681 100),Z3886⟩,⟨⟨Z757,Z7158,Z757,Z757⟩,⟨Z1641,(R (R Z7777 u44 44) u108 108),Z1641,Z1641⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7387,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u57 Z2074 57),Z3322,(R (R Z6766 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6940,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1183,Z7554,Z1183,Z1183⟩,(R (R Z2537 u97 97) u117 117),Z3696⟩,⟨⟨Z674,Z7072,Z674,Z674⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7667 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z784,Z7311,Z784,Z784⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7808,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z3195,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1003,(R (R Z7417 u21 21) u85 85),Z1003,Z1003⟩,(R Z2164 u108 108),Z3385,(R (R Z6799 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20628 ok20628)
