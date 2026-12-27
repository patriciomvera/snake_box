import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s25433 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (node (lf 499757) (lf 8486285994806401679404) (lf 499757) (lf 499757)) (node (lf 8634058124478226382986) (lf 84671790792716) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131093)) (node (node (lf 1216014783430647814) (lf 1008900883859898412) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466531) (lf 1117024664285020272) (lf 1466531) (lf 1466531)) (node (lf 15101255893) (lf 9445669792535699652622) (lf 15101255893) (lf 15101255893)) (lf 9445872513900345131196)) (node (node (lf 1253525) (lf 126459139612774) (lf 1253525) (lf 1253525)) (node (lf 33539064504349) (lf 1153057304628690970) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 8707800036183045177370) (lf 69825364418591) (lf 69825364418591)) (lf 3416479)) (node (node (lf 87421577519247) (lf 136354475212896) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575613) (lf 7305577260705321746440) (lf 12953575613) (lf 12953575613)) (node (lf 893035) (lf 122060555403356) (lf 893035) (lf 893035)) (lf 3326269))) (node (node (node (lf 10000343173) (lf 1867971) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 1026943871886295084) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448463) (lf 108861046964236) (lf 14027448463) (lf 14027448463)) (lf 1040503)) (node (node (lf 14161191059) (lf 1080971125033140276) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 16577003528) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 8707556838504631844884) (lf 16711950537) (lf 16711950537)) (lf 70927023841401)) (node (node (lf 8043618171440365453450) (lf 131951596797976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 936857586157355078) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1585337444088905808) (lf 8707755012281399296048) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3244303)) (node (node (lf 1008911880251736216) (lf 6346391615862070296604) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 21743960136) (lf 8117360100739585015816) (lf 21743960136) (lf 21743960136)) (lf 139104396091565) (lf 3195211))) (node (node (node (lf 1122313) (lf 125357413040152) (lf 1122313) (lf 1122313)) (node (lf 96768768655502) (lf 9298059832039456702516) (lf 96768768655502) (lf 96768768655502)) (node (lf 1080978823360118984) (lf 6936642382528994508814) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8523833403)) (node (node (lf 117110136316053) (lf 1116998270033264704) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 1112518859862933518) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 108861583835156) (lf 14967087323) (lf 14967087323)) (lf 70926621089889)) (node (node (lf 14832345243) (lf 138549740404776) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697964) (lf 1062970470351863900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821457) (lf 8707755018878469062716) (lf 17248821457) (lf 17248821457)) (lf 3326235)) (node (node (lf 11745435815) (lf 1026915284315111464) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 114358336749576) (lf 5436416071) (lf 5436416071)) (lf 8657969201) (lf 3342685))) (node (node (node (lf 1155211) (lf 1080971123556745246) (lf 1155211) (lf 1155211)) (node (lf 132503030849705) (lf 9372026958916594040896) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785941) (lf 8191147080333092323342) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658288700)) (node (node (lf 7895918115861830975622) (lf 1117009268907638868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1062947928283119636) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 7674638252865355120666) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224686273)) (node (node (lf 8117414155484147122316) (lf 105565599039546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 8190984947447971807240) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 9445723866517553774662) (lf 127008828350631) (lf 127008828350631)) (lf 3178801)) (node (node (lf 101716705222793) (lf 1026943871617859624) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 78074720927756) (lf 876623) (lf 876623)) (lf 2007267) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 7822230229749414133804) (lf 7315365933) (lf 7315365933)) (node (lf 15906611405) (lf 8117360102938608271372) (lf 15906611405) (lf 15906611405)) (lf 7852433461)) (node (node (lf 783713206178758790) (lf 1116987274916986924) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9298276037806919712880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255881) (lf 9445723835731228196878) (lf 15101255881) (lf 15101255881)) (lf 9445872510601273245884)) (node (node (lf 1253513) (lf 139653279146110) (lf 1253513) (lf 1253513)) (node (lf 68723570860061) (lf 1112503468981616688) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 120956614574106) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 136355548954736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 8707529810309797806088) (lf 12953559225) (lf 12953559225)) (node (lf 16846266603) (lf 129757271130206) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 16913031292) (lf 1006706695) (lf 1006706695)) (node (lf 103365905588364) (lf 1117018063457157164) (lf 103365905588364) (lf 103365905588364)) (node (lf 999913480378695822) (lf 8707800028486463782924) (lf 999913480378695822) (lf 999913480378695822)) (lf 2089207)) (node (node (lf 29138736029715) (lf 864793392365174842) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 846775145632071692) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 7674638249566820237332) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023808625)) (node (node (lf 33537051025429) (lf 109961632350236) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399599773) (lf 13289021510) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 8707800048277673082928) (lf 15101321437) (lf 15101321437)) (lf 3227925)) (node (node (lf 3557138473) (lf 7379472334386467536924) (lf 3557138473) (lf 3557138473)) (node (lf 2654292) (lf 7305757404690416893960) (lf 2654292) (lf 2654292)) (lf 8855504637150434525356) (lf 3342667))) (node (node (node (lf 1188989885655097350) (lf 1144021517937393688) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1450033) (lf 8265006138411358617658) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8707529813608332689422) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 7822230220957885309074) (lf 1144019867797536832) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 806229005626982420) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 8707800032884510294036) (lf 14967070931) (lf 14967070931)) (lf 141304359002361)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592303) (lf 16577822828) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 120958896275516) (lf 15504023779) (lf 15504023779)) (lf 3178789)) (node (node (lf 15503515811) (lf 1026919682361688104) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 120955406614536) (lf 44535120453641) (lf 44535120453641)) (lf 141303419347121) (lf 3440993))) (node (node (node (lf 17985404941) (lf 878300894658461736) (lf 17985404941) (lf 17985404941)) (node (lf 132504104607917) (lf 1026943873765343304) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 8117414147233648443406) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180253)) (node (node (lf 1261021641035644936) (lf 1080981571400237142) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 138001394393243) (lf 1153019920830693396) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 96767358402586) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506747171700928)) (node (node (lf 52231030431759) (lf 131954281152576) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325167) (lf 5682236760618164142088) (lf 17114325167) (lf 17114325167)) (node (lf 135255433986214) (lf 129755660517446) (lf 135255433986214) (lf 135255433986214)) (lf 3391797)) (node (node (lf 828759099802173576) (lf 9371954888128416448552) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679555) (lf 7305577262904345001996) (lf 1679555) (lf 1679555)) (lf 2023651) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 1026922981165056044) (lf 7315267629) (lf 7315267629)) (node (lf 5436465223) (lf 7305757406889440149516) (lf 5436465223) (lf 5436465223)) (lf 16712114357)) (node (node (lf 7600842271574514024582) (lf 1144021519279570988) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925874) (lf 806221308240166920) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430052505) (lf 129751902421006) (lf 14430052505) (lf 14430052505)) (lf 141304358985951)) (node (node (lf 10404224882845128286226) (lf 1117024662070427760) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221912093) (lf 1062946277069520944) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 129752707727386) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765)) (node (node (lf 12953313433) (lf 139654620758136) (lf 12953313433) (lf 12953313433)) (node (lf 12953526449) (lf 6936669400828223897608) (lf 12953526449) (lf 12953526449)) (lf 1639371844329750572) (lf 3195205))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 1117018063591374894) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271052884099144) (lf 120955675049996) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 13872528070710259515448)) (node (node (lf 46732801155093) (lf 1116999922454822970) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 1062947927746248716) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 96766955749396) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023743041)) (node (node (lf 51131384569883) (lf 136349911810076) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 1112510068198965328) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321425) (lf 120958090969136) (lf 15101321425) (lf 15101321425)) (lf 3424537)) (node (node (lf 19596214312) (lf 7379535384781250838556) (lf 19596214312) (lf 19596214312)) (node (lf 12027736546106405347334) (lf 8117459179931387346952) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1974385) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 878304192388087836) (lf 110512261111941) (lf 110512261111941)) (node (lf 11215908654132681343016) (lf 1080989267377651770) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916691) (lf 6936669404126758780942) (lf 14295916691) (lf 14295916691)) (lf 16846250171)) (node (node (lf 2080579607) (lf 125357748936776) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 846775146168942612) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 120956211920916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358969537)) (node (node (lf 14832345237) (lf 131953073193006) (lf 14832345237) (lf 14832345237)) (node (lf 8523341883) (lf 17181892736) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 8117504250012521594950) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)) (node (node (lf 2751782921) (lf 8855301938875533361192) (lf 2751782921) (lf 2751782921)) (node (lf 598025) (lf 9445732839631948070920) (lf 598025) (lf 598025)) (lf 140753663525040) (lf 3178861))) (node (node (node (lf 774704907278172292) (lf 125357413171240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1080969475564880044) (lf 1117018065336205384) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419007622332438) (lf 8191246159524894654478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224719037)) (node (node (lf 1261038683667202056) (lf 125359359549536) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126003273486450842) (lf 936847139119169562) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811278492) (lf 103364428267546) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9482761497348356702400)) (node (node (lf 10671579279) (lf 123158724870216) (lf 10671579279) (lf 10671579279)) (node (lf 35738222010417) (lf 7674485120582419595272) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121016393) (lf 8707854109065387671632) (lf 8121016393) (lf 8121016393)) (lf 3424567)) (node (node (lf 163834346455084) (lf 1144039660952993832) (lf 163834346455084) (lf 163834346455084)) (node (lf 1695939) (lf 81373255860236) (lf 1695939) (lf 1695939)) (lf 2056403) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 4094009357) (lf 9298023798844391161900) (lf 4094009357) (lf 4094009357)) (node (lf 5302181903) (lf 7674737324360576057356) (lf 5302181903) (lf 5302181903)) (lf 16443547861)) (node (node (lf 5570207763) (lf 900827139937992756) (lf 5570207763) (lf 5570207763)) (node (lf 516153) (lf 1062924286098300936) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 6936669407425293664276) (lf 15101239449) (lf 15101239449)) (lf 9445881521099733975230)) (node (node (lf 102815008792731) (lf 1135043458626453624) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 990895284127760444) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329681) (lf 103365904662576) (lf 70925010329681) (lf 70925010329681)) (lf 3293453)) (node (node (lf 15101075613) (lf 7084324427007554584600) (lf 15101075613) (lf 15101075613)) (node (lf 9445602264933595545776) (lf 84671522357256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104396091627) (lf 3342661))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 8264979113515059462196) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579145) (lf 129751768203276) (lf 132505178579145) (lf 132505178579145)) (lf 2056315)) (node (node (lf 10182981059645553156114) (lf 1008913531800387648) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 2023591) (lf 806229005224329230) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 7674737328758622568468) (lf 6241869851) (lf 6241869851)) (lf 70926889590849)) (node (node (lf 51131384569869) (lf 109962437656616) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 13959299123) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843421) (lf 140749300564016) (lf 1843421) (lf 1843421)) (lf 3195163)) (node (node (lf 3154452519) (lf 8855193846986918133790) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 9445624753240890982408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 70926084186193) (lf 3490135))) (node (node (node (lf 900812293645844612) (lf 1144021518205829148) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 9371954901322555981888) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241820693) (lf 84671925010446) (lf 6241820693) (lf 6241820693)) (lf 70926889492573)) (node (node (lf 10671562903) (lf 963886881576763476) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 990873288056397844) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 9445795896623801139220) (lf 68725987057693) (lf 68725987057693)) (lf 141304224751857)) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 6493884492663606050824) (lf 12953575611) (lf 12953575611)) (node (lf 16376439010) (lf 9445669823322025230406) (lf 16376439010) (lf 16376439010)) (lf 3244331)) (node (node (lf 3825541129) (lf 8265042157312772997160) (lf 3825541129) (lf 3825541129)) (node (lf 13490512009) (lf 6493893502061884063756) (lf 13490512009) (lf 13490512009)) (lf 1007699) (lf 3309933))) (node (node (node (lf 7527046286980775231620) (lf 837764098019508268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 483379) (lf 9372026976508780085344) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 8117504219226196017166) (lf 14967038151) (lf 14967038151)) (lf 139104664527069)) (node (node (lf 10268893321) (lf 1135030260728823904) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 1112518860668239898) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 108861986488346) (lf 69825498701911) (lf 69825498701911)) (lf 3252619)) (node (node (lf 14966579351) (lf 15302557780) (lf 14966579351) (lf 14966579351)) (node (lf 11806492703664705601592) (lf 78074452492296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098281) (lf 122059750096976) (lf 8121098281) (lf 8121098281)) (lf 3178813)) (node (node (lf 401453) (lf 9298275998224501112872) (lf 401453) (lf 401453)) (node (lf 1794243) (lf 7305604284502109274124) (lf 1794243) (lf 1794243)) (lf 1728691) (lf 3359103))))) (node (node (node (node (node (lf 17314234374) (lf 13087506460) (lf 17314234374) (lf 17314234374)) (node (lf 368653) (lf 9150368781461153497132) (lf 368653) (lf 368653)) (node (lf 14832771277) (lf 6936768482219049484300) (lf 14832771277) (lf 14832771277)) (lf 8121131061)) (node (node (lf 1216014783430770703) (lf 1008913530458210348) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466515) (lf 1135039062794535024) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 8191345238716696985614) (lf 14430150857) (lf 14430150857)) (lf 9445872513900345000124)) (node (node (lf 101715094446217) (lf 131956697751664) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860085) (lf 846775148047990832) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 114359544709146) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 105014032031887) (lf 138553498501216) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575601) (lf 7674512142180183867400) (lf 12953575601) (lf 12953575601)) (node (lf 876643) (lf 129757136912476) (lf 876643) (lf 876643)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 15436636262) (lf 10000375941) (lf 10000375941)) (node (lf 130304812916909) (lf 9298167914032467279916) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966972615) (lf 9445624755439914237964) (lf 14966972615) (lf 14966972615)) (lf 974951)) (node (node (lf 10403111059) (lf 1116999922052169780) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 1153019920025387016) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 84672327663636) (lf 15101141145) (lf 15101141145)) (lf 70927023841393)) (node (node (lf 8043618172539877081226) (lf 94568469331996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 1112503470458011718) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321437) (lf 108863462883376) (lf 15101321437) (lf 15101321437)) (lf 3326223)) (node (node (lf 123158188507292) (lf 8855193845887406506012) (lf 123158188507292) (lf 123158188507292)) (node (lf 21743960136) (lf 8191147077034557440008) (lf 21743960136) (lf 21743960136)) (lf 139104127590573) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 1080971123154092056) (lf 22541666164743) (lf 22541666164743)) (node (lf 104465417232526) (lf 1080989266974998580) (lf 104465417232526) (lf 104465417232526)) (node (lf 1080987069898670284) (lf 7305577264003856629774) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114833147)) (node (node (lf 117110136348821) (lf 1116999922857476160) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 12013649934) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 9445624759837960749076) (lf 14832853203) (lf 14832853203)) (lf 70926621089857)) (node (node (lf 86322065875085) (lf 139649252048936) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808194401697948) (lf 14765416540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843409) (lf 108864268189756) (lf 1843409) (lf 1843409)) (lf 3359007)) (node (node (lf 11342766215) (lf 9150359772062875484200) (lf 11342766215) (lf 11342766215)) (node (lf 598087) (lf 9445669789237164769288) (lf 598087) (lf 598087)) (lf 7583965233) (lf 3162463))) (node (node (node (lf 1171595) (lf 1116999920575774750) (lf 1171595) (lf 1171595)) (node (lf 132504104607919) (lf 9298276011418640646208) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 8707655914397899292686) (lf 16443482325) (lf 16443482325)) (lf 141304224768237)) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 4094124059) (lf 1112518860265586708) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441811996) (lf 8117360110635189665818) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303956250817)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8707493781512778776584) (lf 12819325087) (lf 12819325087)) (node (lf 135255434215622) (lf 8707863110767084290118) (lf 135255434215622) (lf 135255434215622)) (lf 3211569)) (node (node (lf 101166882300070) (lf 8855446054063609479208) (lf 101166882300070) (lf 101166882300070)) (node (lf 876635) (lf 5682263784414951669772) (lf 876635) (lf 876635)) (lf 2007251) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (node (lf 7315234829) (lf 8264952087519248678956) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 8191147079233580695564) (lf 14832738445) (lf 14832738445)) (lf 16980582645)) (node (node (lf 927828394254614662) (lf 1116999921515298860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916265447573) (lf 9372063014101892137072) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950551) (lf 8707863079980758712334) (lf 16711950551) (lf 16711950551)) (lf 2089087)) (node (node (lf 1515673) (lf 1080990367493259366) (lf 1515673) (lf 1515673)) (node (lf 35738221977645) (lf 999895882286219312) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 9445723842328297963546) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529)) (node (node (lf 10671595673) (lf 138554572243056) (lf 10671595673) (lf 10671595673)) (node (lf 12953559217) (lf 81372987424776) (lf 12953559217) (lf 12953559217)) (node (lf 137454793089250) (lf 9445795937305731367006) (lf 137454793089250) (lf 137454793089250)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (node (lf 129754989985965) (lf 9372080991117006307372) (lf 129754989985965) (lf 129754989985965)) (node (lf 1712209) (lf 114358605185036) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 46730922074131) (lf 900827140340645946) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564851) (lf 891811141905858572) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 8117360107336654782484) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023808609)) (node (node (lf 51129237069845) (lf 123155772080156) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 16577511494) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321425) (lf 114361021104176) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 160532187676712) (lf 1026915283509805084) (lf 160532187676712) (lf 160532187676712)) (node (lf 1630279) (lf 8117414143935113560072) (lf 1630279) (lf 1630279)) (lf 9298240007368015970476) (lf 3178833))) (node (node (node (lf 1188989886728839174) (lf 878288799225069596) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 35737416622121) (lf 9371810782835944980538) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 81373390077966) (lf 5839167571) (lf 5839167571)) (lf 17114816747)) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 792714901700608020) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 114359142055956) (lf 16846151899) (lf 16846151899)) (lf 141304359002353)) (node (node (lf 121508719730843) (lf 15302230060) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592287) (lf 1153051258992459884) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 122058407919676) (lf 15369789603) (lf 15369789603)) (lf 3195173)) (node (node (lf 15503581351) (lf 8855247895680004816936) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 9445723832432693313544) (lf 4899528713) (lf 4899528713)) (lf 132507057660081) (lf 3490145))) (node (node (node (lf 17985536013) (lf 878304193193394216) (lf 17985536013) (lf 17985536013)) (node (lf 132504104607913) (lf 8855446071655795523656) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364884) (lf 103363622961166) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139105067049149)) (node (node (lf 1261038683667218452) (lf 1117010368419266646) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 855787295844221082) (lf 1153057304226037780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344076) (lf 7305757414586021543962) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770506747171569856)) (node (node (lf 10551960982613777399830) (lf 136352327729216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 6493893499862860808200) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 9445795924111591833670) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506485)) (node (node (lf 101166882300040) (lf 1035953269895905320) (lf 101166882300040) (lf 101166882300040)) (node (lf 1794253) (lf 7674512144379207122956) (lf 1794253) (lf 1794253)) (lf 2023635) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 9297996777246626889772) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 8117414146134136815628) (lf 6376005711) (lf 6376005711)) (lf 16980549861)) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 806241099449761800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 9445795893325266255886) (lf 16711868569) (lf 16711868569)) (lf 141304358756543)) (node (node (lf 10404368998033204142098) (lf 1135039060579942512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311917) (lf 12013928496) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 9445795899922336022554) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 15101075615) (lf 8855139800492854706200) (lf 15101075615) (lf 15101075615)) (node (lf 141300197695665) (lf 8117261021547782684680) (lf 141300197695665) (lf 141300197695665)) (lf 13429788193594314407980) (lf 3227973))) (node (node (node (lf 11208302727) (lf 878297595049787416) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 7084387492795500675124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1513271053890756686) (lf 9445723834631716569100) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17249018101)) (node (node (lf 46732801187861) (lf 1144021520219095098) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 12013633548) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 7305757411287486660628) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023611969)) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 999913478498795600) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821471) (lf 8707863098672456384560) (lf 17248821471) (lf 17248821471)) (lf 3490073)) (node (node (lf 19596214316) (lf 9298059818845317169180) (lf 19596214316) (lf 19596214316)) (node (lf 127008023060679) (lf 8191246156226359771144) (lf 127008023060679) (lf 127008023060679)) (lf 8657969261) (lf 3490133))) (node (node (node (lf 110512261243017) (lf 954870333855924252) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124826914795126824) (lf 9298194943326812946490) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1744981) (lf 7305604285601620901902) (lf 1744981) (lf 1744981)) (lf 16846119099)) (node (node (lf 5838675991) (lf 1080973874818842696) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 891811142442729492) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9445723839029763080212) (lf 1810525) (lf 1810525)) (lf 141304358904033)) (node (node (lf 12684861581) (lf 136351119769646) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 5239505895649074839560) (lf 4228243487) (lf 4228243487)) (node (lf 134156258156770) (lf 8191291226307494019142) (lf 134156258156770) (lf 134156258156770)) (lf 3326245)) (node (node (lf 26940786663433) (lf 9150449844055423057960) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416009) (lf 129751499767816) (lf 5436416009) (lf 5436416009)) (lf 132506990543024) (lf 3195245))) (node (node (node (lf 918820095354028164) (lf 1080971124227833896) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1080969475564880040) (lf 1135032465456332896) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248573974) (lf 8707754993589701623822) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224653533)) (node (node (lf 10268893333) (lf 1080987068958376032) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 1112503467505221658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298154428528259072156) (lf 7674737332057157451802) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162371)) (node (node (lf 12819095707) (lf 15302459464) (lf 12819095707) (lf 12819095707)) (node (lf 70922862567473) (lf 8117206978352254140424) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016361) (lf 120960238452816) (lf 8121016361) (lf 8121016361)) (lf 3506487)) (node (node (lf 1342130966965370924) (lf 9150666016837537234984) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794255) (lf 9445399575458545303564) (lf 1794255) (lf 1794255)) (lf 2056371) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 1026930677746565164) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 8117459182130410602508) (lf 6375989263) (lf 6375989263)) (lf 16443547829)) (node (node (lf 82814444134824463330082835) (lf 954870335466537012) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466967) (lf 1062947927477813256) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 7305604288900155785236) (lf 16711852233) (lf 16711852233)) (lf 1153061708849987774)) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 1112510066856788028) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313297) (lf 7674737344151785357360) (lf 70925010313297) (lf 70925010313297)) (lf 3326221)) (node (node (lf 15101075609) (lf 8264916047727113371672) (lf 15101075609) (lf 15101075609)) (node (lf 1630403) (lf 9445426594857286320136) (lf 1630403) (lf 1630403)) (lf 132507057873069) (lf 3162439))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 8486340042399976734772) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 9445795892225754628108) (lf 132506252353737) (lf 132506252353737)) (lf 8523849851)) (node (node (lf 10182981059645553180693) (lf 125357413367872) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 9076653869361316282518) (lf 846775145766289422) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 8117459186528457113620) (lf 6376087579) (lf 6376087579)) (lf 70926889525345)) (node (node (lf 10537361557) (lf 15302197288) (lf 10537361557) (lf 10537361557)) (node (lf 139100905971869) (lf 13960110160) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 7674737350748855124028) (lf 141302345474257) (lf 141302345474257)) (lf 3244315)) (node (node (lf 6912548903) (lf 6420241649148895789096) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 8117504215927661133832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 70926084186161) (lf 3195229))) (node (node (node (lf 7379454317793297612932) (lf 878300893987373086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783085) (lf 1135032463308849216) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 9445426598155821203470) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889492541)) (node (node (lf 14429659287) (lf 1008922877850550356) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 990890334245060628) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 140747421515796) (lf 68725718556701) (lf 68725718556701)) (lf 141304224751841)) (node (node (lf 121506572181645) (lf 15302295604) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 6936606350433440595976) (lf 12953575599) (lf 12953575599)) (node (lf 134156258156770) (lf 8191345269503022563398) (lf 134156258156770) (lf 134156258156770)) (lf 3260715)) (node (node (lf 335881) (lf 1026930677478129704) (lf 335881) (lf 335881)) (node (lf 14027399305) (lf 7305550241306580729868) (lf 14027399305) (lf 14027399305)) (lf 111830139851395718072385586) (lf 3342701))) (node (node (node (lf 1171471) (lf 878304193461829676) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 9372063005305799114848) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 8191291195521168441358) (lf 14967038103) (lf 14967038103)) (lf 139104664395965)) (node (node (lf 1253527) (lf 1135030264486920288) (lf 1253527) (lf 1253527)) (node (lf 35738222026781) (lf 12013748250) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 9445624763136495632410) (lf 53332690001951) (lf 53332690001951)) (lf 3293443)) (node (node (lf 12819095695) (lf 131955623329876) (lf 12819095695) (lf 12819095695)) (node (lf 11806492703664705601584) (lf 5682263782215928414216) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7583899689) (lf 129756331606096) (lf 7583899689) (lf 7583899689)) (lf 3244349)) (node (node (lf 4094042157) (lf 9372080988917983051816) (lf 4094042157) (lf 4094042157)) (node (lf 1925315) (lf 7674539165976971395084) (lf 1925315) (lf 1925315)) (lf 9224480056518695862450) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (node (lf 892973) (lf 6862999537914772619308) (lf 892973) (lf 892973)) (node (lf 15906513101) (lf 7305703363693911605260) (lf 15906513101) (lf 15906513101)) (lf 8389566549)) (node (node (lf 96217938911367) (lf 125357413204012) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 1135043460841046136) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8707854072781503954958) (lf 16711868629) (lf 16711868629)) (lf 9445872513899808129212)) (node (node (lf 10268876937) (lf 136354744262776) (lf 10268876937) (lf 10268876937)) (node (lf 33539064438813) (lf 891809487940640816) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 9445669799132769419290) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 122606218076303) (lf 16107995248) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744817) (lf 8117233999950018412552) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007723) (lf 9445795936206219739228) (lf 1007723) (lf 1007723)) (lf 3375425))) (node (node (node (lf 81373256810629) (lf 16107724912) (lf 81373256810629) (lf 81373256810629)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 8117504218126684389388) (lf 13893165199) (lf 13893165199)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 1135014320561684532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 1153057303420731400) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 9445426601454356086804) (lf 16711950489) (lf 16711950489)) (lf 70927023841377)) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 990900781685899334) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 8117504237917893689392) (lf 123710025212113) (lf 123710025212113)) (lf 3391763)) (node (node (lf 123158188507288) (lf 6641602571436743295004) (lf 123158188507288) (lf 123158188507288)) (node (lf 2654280) (lf 8707655911099364409352) (lf 2654280) (lf 2654280)) (lf 9298240007368016167116) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 1116999920173121560) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 1135032462503542836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080987069898670280) (lf 7674512145478718750734) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980599019)) (node (node (lf 6641530511650192507012) (lf 1135012668542779456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 16577052686) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 8117504222524730900500) (lf 16846135515) (lf 16846135515)) (lf 70926620958785)) (node (node (lf 121506572230805) (lf 98967589650476) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808193998979228) (lf 1153057309192093790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2105569) (lf 114361826410556) (lf 2105569) (lf 2105569)) (lf 3440927)) (node (node (lf 15503532199) (lf 9371720700947792756776) (lf 15503532199) (lf 15503532199)) (node (lf 4899528713) (lf 8191345235418162102280) (lf 4899528713) (lf 4899528713)) (lf 70926083956785) (lf 3318163))) (node (node (node (lf 1269899) (lf 1144021518340046878) (lf 1269899) (lf 1269899)) (node (lf 106114751766697) (lf 9372062987713613070400) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 96766553096206) (lf 14832803989) (lf 14832803989)) (lf 141304224768221)) (node (node (lf 13745439023113) (lf 1144030866671910996) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 12013699092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 8191147086930162090010) (lf 123709890977949) (lf 123709890977949)) (lf 141303419248833)) (node (node (lf 52228882915343) (lf 15302344762) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 76974940848136) (lf 17114325179) (lf 17114325179)) (node (lf 135255434215590) (lf 122059079008326) (lf 135255434215590) (lf 135255434215590)) (lf 3309873)) (node (node (lf 96768366002312) (lf 9150593959243499175976) (lf 96768366002312) (lf 96768366002312)) (node (lf 181426532859982) (lf 6493920523659648335884) (lf 181426532859982) (lf 181426532859982)) (lf 2007219) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (node (lf 4094042157) (lf 9297969755648862617644) (lf 4094042157) (lf 4094042157)) (node (lf 15906480269) (lf 8707655913298387664908) (lf 15906480269) (lf 15906480269)) (lf 16712114405)) (node (node (lf 927837190347636870) (lf 1135001673426501676) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702859460757) (lf 9372081028500401651824) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255833) (lf 122055320911886) (lf 15101255833) (lf 15101255833)) (lf 14093889002893577470014)) (node (node (lf 12416393353) (lf 1117019164512288870) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 1062946276330856496) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 8707863086577828479002) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913)) (node (node (lf 12953313437) (lf 139654083887216) (lf 12953313437) (lf 12953313437)) (node (lf 141300197728433) (lf 9445399573259522048008) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 140752387571806) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 878287699444989976) (lf 4764852231) (lf 4764852231)) (node (lf 129754184654988) (lf 1026930677880782894) (lf 129754184654988) (lf 129754184654988)) (node (lf 12396716473473078771784) (lf 9445669791436188024844) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2023639)) (node (node (lf 29139004497941) (lf 125357413318714) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466535) (lf 936847138179645452) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 8191147083631627206676) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023808577)) (node (node (lf 33537051025421) (lf 15302098972) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 1153057307581481030) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821471) (lf 8191345257408394657840) (lf 17248821471) (lf 17248821471)) (lf 3375385)) (node (node (lf 160532187676712) (lf 9297933718055750565916) (lf 160532187676712) (lf 160532187676712)) (node (lf 56630687899719) (lf 103363220307976) (lf 56630687899719) (lf 56630687899719)) (lf 9298226494919463764140) (lf 3211601))) (node (node (node (lf 9740205152083657170950) (lf 878296495806578716) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446959) (lf 9298059835337991585850) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 9445399576558056931342) (lf 5839151123) (lf 5839151123)) (lf 17114816731)) (node (node (lf 7822230220957683957892) (lf 963880284506996808) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 806241100255068180) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 9445669795834234535956) (lf 14967070875) (lf 14967070875)) (lf 141304359002305)) (node (node (lf 10537312397) (lf 139649520484396) (lf 10537312397) (lf 10537312397)) (node (lf 8523358271) (lf 1153057310131617900) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 129754989428796) (lf 15772475619) (lf 15772475619)) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 8855274917277769089064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 663625) (lf 8707863076682223829000) (lf 663625) (lf 663625)) (lf 141303419117745) (lf 3514795))) (node (node (node (lf 147337511141389) (lf 954870334661230632) (lf 147337511141389) (lf 147337511141389)) (node (lf 864788446912544936) (lf 1035953272043389000) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 7674737325460087685134) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 10330428896601853558792) (lf 1135024766928781398) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065261234) (lf 806241100657721370) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265136760400524181660) (lf 8117414153830718210074) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770506746634698944)) (node (node (lf 10551960982613777367054) (lf 138551351017536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 6936615357632695353352) (lf 1581121) (lf 1581121)) (node (lf 8121098343) (lf 140750776959046) (lf 8121098343) (lf 8121098343)) (lf 3359031)) (node (node (lf 7181131821) (lf 1080989266169692200) (lf 7181131821) (lf 7181131821)) (node (lf 1925325) (lf 8117234002149041668108) (lf 1925325) (lf 1925325)) (lf 2023603) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 13423370312) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 8265006130714777223212) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465167) (lf 8707709956493916209164) (lf 5436465167) (lf 5436465167)) (lf 16980549845)) (node (node (lf 1543675923) (lf 125357413220398) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 846775145363636232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101239497) (lf 140747018862606) (lf 15101239497) (lf 15101239497)) (lf 1153061709118619870)) (node (node (lf 10404369013426501156891) (lf 1144046259834699888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311901) (lf 11812134960) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 140747824168986) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 12953297049) (lf 9297861658262689251352) (lf 12953297049) (lf 12953297049)) (node (lf 17248559289) (lf 8191047997842755108872) (lf 17248559289) (lf 17248559289)) (lf 1639378441399517228) (lf 3260741))) (node (node (node (lf 13355786375) (lf 878300893584719896) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7379535397975390371892) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 8707863078881247084556) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17249018041)) (node (node (lf 10182836931263069331474) (lf 900827140743299136) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 2023615) (lf 16577036300) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 8117414150532183326740) (lf 1794139) (lf 1794139)) (lf 70926889590897)) (node (node (lf 51129237020685) (lf 95668786282536) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472877) (lf 1062963873282097232) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305041) (lf 122057602613296) (lf 15101305041) (lf 15101305041)) (lf 3522841)) (node (node (lf 160532187676712) (lf 9372062967922403770396) (lf 160532187676712) (lf 160532187676712)) (node (lf 8486466157489772093634) (lf 8707754990291166740488) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584194641) (lf 3359063))) (node (node (node (lf 756688309476966532) (lf 963877533110681628) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333678124) (lf 8855446067257749012544) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6241820755) (lf 7674539167076483022862) (lf 6241820755) (lf 6241820755)) (lf 9372081034554964132026)) (node (node (lf 2080563219) (lf 1117002671837872200) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 936847138716516372) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 122055723565076) (lf 68725987057749) (lf 68725987057749)) (lf 141304358904001)) (node (node (lf 14832345229) (lf 139649654702126) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 5460866824533992112136) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156770) (lf 8707800060372300988486) (lf 134156258156770) (lf 134156258156770)) (lf 3162411)) (node (node (lf 3288670217) (lf 9371810772940340330536) (lf 3288670217) (lf 3288670217)) (node (lf 14027399367) (lf 9445795890026731372552) (lf 14027399367) (lf 14027399367)) (lf 140753663295664) (lf 3244397))) (node (node (node (lf 918828891447050372) (lf 1135014319756378152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564863656) (lf 9150666047623862812768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967038163) (lf 108861181181966) (lf 14967038163) (lf 14967038163)) (lf 141304224653501)) (node (node (lf 84122774184073) (lf 1117015862219309152) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 990890334647713818) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 8191246166121964421146) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195139)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (node (lf 11806208975238779568176) (lf 8190993954647226564616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912811049) (lf 9445723872015111913552) (lf 6912811049) (lf 6912811049)) (lf 3359035)) (node (node (lf 163834346553388) (lf 9298239969427482083368) (lf 163834346553388) (lf 163834346553388)) (node (lf 1925327) (lf 6493947545257412608012) (lf 1925327) (lf 1925327)) (lf 1859795) (lf 3391869)))) (node (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 8265096202707324796972) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 8191246158425383026700) (lf 14027448519) (lf 14027448519)) (lf 16443416757)) (node (node (lf 10134659219) (lf 1008913530995081268) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 1062924286836965384) (lf 516119) (lf 516119)) (node (lf 14295834777) (lf 7674539170375017906196) (lf 14295834777) (lf 14295834777)) (lf 1148555360443547838)) (node (node (lf 8043492070650799079562) (lf 1144050657881211000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95507501207548606221221916) (lf 1062952878165819452) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1585337444088922204) (lf 8117459201921619902512) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162383)) (node (node (lf 105563720745112) (lf 6862999526919656341528) (lf 105563720745112) (lf 105563720745112)) (node (lf 1728707) (lf 7305703361494888349704) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 3211591))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 13355901063) (lf 13355901063)) (node (lf 855780697969049742) (lf 9371783757939645825076) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8855446076609906966728) (lf 140746884644876) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389615723)) (node (node (lf 99516339658901) (lf 1035935129564659776) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 936847138313863182) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 8191246162823429537812) (lf 6107586587) (lf 6107586587)) (lf 70926889525313)) (node (node (lf 10537361549) (lf 131952670539816) (lf 10537361549) (lf 10537361549)) (node (lf 139100905906333) (lf 13959618640) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101305041) (lf 8117459208518689669180) (lf 15101305041) (lf 15101305041)) (lf 3277083)) (node (node (lf 6912598055) (lf 7379472340983537303592) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 8191291192222633558024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129722499121) (lf 3277149))) (node (node (node (lf 900812294652502150) (lf 954870333990141982) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849709) (lf 9150666030031676768320) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 7305703364793423233038) (lf 14832804051) (lf 14832804051)) (lf 70926889361469)) (node (node (lf 10671546515) (lf 125358554243156) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 990873289868673044) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 6936768489915630878746) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224751809)) (node (node (lf 121508719730837) (lf 131953475846196) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575583) (lf 7305541231908302716936) (lf 12953575583) (lf 12953575583)) (node (lf 16376496357) (lf 8707854103567829532742) (lf 16376496357) (lf 16376496357)) (lf 3309867)) (node (node (lf 3288670217) (lf 9150485872852442087464) (lf 3288670217) (lf 3288670217)) (node (lf 114362699792520) (lf 7674485122781442850828) (lf 114362699792520) (lf 114362699792520)) (lf 2023669) (lf 3285391))) (node (node (node (lf 43433863667727) (lf 864785695783780396) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482931) (lf 1080990369707851878) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 8707800029585975410702) (lf 14430036119) (lf 14430036119)) (lf 139104127525053)) (node (node (lf 10268876937) (lf 1144037459983581280) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 16577151002) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 8117504225823265783834) (lf 69825498701855) (lf 69825498701855)) (lf 3318163)) (node (node (lf 14966579343) (lf 138552693194836) (lf 14966579343) (lf 14966579343)) (node (lf 11806492703664705568816) (lf 6493920521460625080328) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8120770601) (lf 9445795929609149972560) (lf 8120770601) (lf 8120770601)) (lf 3277117)) (node (node (lf 3288702989) (lf 6862972516317008347180) (lf 3288702989) (lf 3288702989)) (node (lf 1925339) (lf 8117261023746805940236) (lf 1925339) (lf 1925339)) (lf 2007157) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 7084360466799689891884) (lf 4094009357) (lf 4094009357)) (node (lf 14027432077) (lf 7674638245168773726220) (lf 14027432077) (lf 14027432077)) (lf 8389566517)) (node (node (lf 113811198828687) (lf 1035935128222482476) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074901) (lf 1144052859119059068) (lf 4094074901) (lf 4094074901)) (node (lf 14430150809) (lf 120955809267726) (lf 14430150809) (lf 14430150809)) (lf 9335178535360133824700)) (node (node (lf 12416393353) (lf 138553767518332) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 891809491229130800) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 8707854079378573721626) (lf 140202699579551) (lf 140202699579551)) (lf 3383707)) (node (node (lf 122606218043535) (lf 16913301628) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 8191020976244990836744) (lf 17248559295) (lf 17248559295)) (node (lf 15906726115) (lf 140752253354076) (lf 15906726115) (lf 15906726115)) (lf 3408193))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 1035953270164340780) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 8191291194421656813580) (lf 14966972559) (lf 14966972559)) (lf 2040055)) (node (node (lf 1220629) (lf 1144021519816441908) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 806241099718197260) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 7305703368091958116372) (lf 16711753881) (lf 16711753881)) (lf 70927023841345)) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 1062958375723958342) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 8191291214212866113584) (lf 141302345490653) (lf 141302345490653)) (lf 3178773)) (node (node (lf 123158188490904) (lf 6862963500321660567580) (lf 123158188490904) (lf 123158188490904)) (node (lf 21743960136) (lf 96766150443016) (lf 21743960136) (lf 21743960136)) (lf 9298240007368016167084) (lf 3293515))) (node (node (node (lf 1188972293469052934) (lf 1135014318682636312) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 104465350049934) (lf 7896071256936496496698) (lf 104465350049934) (lf 104465350049934)) (node (lf 1080987069898653896) (lf 8191020979543525720078) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 1135014321366990912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 1153057303823384590) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 8191291198819703324692) (lf 14832853147) (lf 14832853147)) (lf 70926084087873)) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592315) (lf 15839158380) (lf 4362592315) (lf 4362592315)) (node (lf 17248821457) (lf 8707854098070271393852) (lf 17248821457) (lf 17248821457)) (lf 3490079)) (node (node (lf 11745419427) (lf 1026916383826755624) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 8707854069482969071624) (lf 5436416071) (lf 5436416071)) (lf 141303419347153) (lf 3375457))) (node (node (node (lf 1155085) (lf 878296496611885096) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 9372081002112122585152) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 7305757407988951777294) (lf 16443416725) (lf 16443416725)) (lf 141304224768189)) (node (node (lf 31337759285257) (lf 125358688460886) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559963) (lf 16577101844) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 8707655920994969059354) (lf 139103053766813) (lf 139103053766813)) (lf 9482770506747171700960)) (node (node (lf 52228882882575) (lf 138550948364346) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 5460875831733246869512) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 9445732873716808532038) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375413)) (node (node (lf 101166412513416) (lf 9298167911833444024360) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695949) (lf 6936642381429482881036) (lf 1695949) (lf 1695949)) (lf 2056439) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 7084387488397454164012) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 96766418878476) (lf 1695823) (lf 1695823)) (lf 16712114389)) (node (node (lf 927837191354310794) (lf 1144008872681259052) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 846777897163571348) (lf 9372081032898448162936) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711868617) (lf 9445732842930482954254) (lf 16711868617) (lf 16711868617)) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 1062947930162167856) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 122056126218266) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326217)) (node (node (lf 15100797085) (lf 138555109113976) (lf 15100797085) (lf 15100797085)) (node (lf 17248559293) (lf 6493947543058389352456) (lf 17248559293) (lf 17248559293)) (node (lf 1639378441600868458) (lf 140753327095916) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 878288798956634136) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025420) (lf 1035953270298558510) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1513262256791076936) (lf 8707854071681992327180) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2039929)) (node (node (lf 46731190542357) (lf 1080971125435793466) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466519) (lf 1112503466565697548) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 8707655917696434176020) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023743073)) (node (node (lf 51129237069837) (lf 131951865233436) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 990906279244038224) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 8707854091473201627184) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 19596148776) (lf 7379508363183486566428) (lf 19596148776) (lf 19596148776)) (node (lf 12027664488512367419398) (lf 7674737322161552801800) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 9298240007367613317292) (lf 3244369))) (node (node (node (lf 1188989886728962057) (lf 878300893853155356) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 62126769446957) (lf 9298122885732774887482) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 6493947546356924235790) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 7822230220957885309060) (lf 1008916280780783688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 792714906264010772) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 8707854076080038838292) (lf 16846119067) (lf 16846119067)) (lf 141304358969585)) (node (node (lf 12684861589) (lf 123156980039726) (lf 12684861589) (lf 12684861589)) (node (lf 4228341791) (lf 17181335680) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 140750105870396) (lf 15504007331) (lf 15504007331)) (lf 3260709)) (node (node (lf 1384489) (lf 8265006128515753967656) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 122054918258696) (lf 5436416009) (lf 5436416009)) (lf 140753663525072) (lf 3539297))) (node (node (node (lf 147337511141389) (lf 1008913530189774888) (lf 147337511141389) (lf 147337511141389)) (node (lf 8855301943827497320616) (lf 1080989268317175880) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104422856248672278) (lf 8117459183229922230286) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224719069)) (node (node (lf 1261038683667218440) (lf 1144031966183538774) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150620029082) (lf 891811142845382682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 8707709964190497603610) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9482770504547611443392)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (node (lf 35738356260913) (lf 7305550239107557474312) (lf 35738356260913) (lf 35738356260913)) (node (lf 7584145449) (lf 8191345275000580702288) (lf 7584145449) (lf 7584145449)) (lf 3408183)) (node (node (lf 163831125229612) (lf 1117018063188721704) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679499) (lf 8707529812508821061644) (lf 1679499) (lf 1679499)) (lf 2056419) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 1026926279699988524) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 103363488743436) (lf 6375989319) (lf 6375989319)) (lf 16980549813)) (node (node (lf 1812111379) (lf 1080971124630487086) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574676) (lf 936847137911209992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950549) (lf 6493947549655459119124) (lf 16711950549) (lf 16711950549)) (lf 1153061709118619838)) (node (node (lf 10404369013426366930962) (lf 1135043454868357240) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810925) (lf 891816092325429308) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 8707709976285125509168) (lf 70925010329693) (lf 70925010329693)) (lf 3260685)) (node (node (lf 15100780697) (lf 1026913084218081304) (lf 15100780697) (lf 15100780697)) (node (lf 17248559281) (lf 8707556831907562078216) (lf 17248559281) (lf 17248559281)) (lf 1639378441600868396) (lf 3293509))) (node (node (node (lf 10134610055) (lf 878304192119652376) (lf 10134610055) (lf 10134610055)) (node (lf 3288719375) (lf 7896044232040197341236) (lf 3288719375) (lf 3288719375)) (node (lf 123709085556937) (lf 122055186694156) (lf 123709085556937) (lf 123709085556937)) (lf 1153058410315284664)) (node (node (lf 10182981046451145187346) (lf 1008911878976176192) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1368215) (lf 806225706689396750) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 103364025614356) (lf 6376104027) (lf 6376104027)) (lf 70926889590881)) (node (node (lf 51131384569877) (lf 98967321215016) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 1112518864292118608) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 129754184122416) (lf 17248821469) (lf 17248821469)) (lf 3162395)) (node (node (lf 1368103) (lf 7379454321087469649950) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 108860778528776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194609) (lf 3424599))) (node (node (node (lf 900803497552822404) (lf 125357413072924) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11216124835161333661736) (lf 9150593972437638709312) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7852499029) (lf 8707556835206096961550) (lf 7852499029) (lf 7852499029)) (lf 2072701)) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 1112503467102568468) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 129752305074196) (lf 53332555767837) (lf 53332555767837)) (lf 141304358772929)) (node (node (lf 14832607389) (lf 102266661453876) (lf 14832607389) (lf 14832607389)) (node (lf 8523341855) (lf 5682227753418909384712) (lf 8523341855) (lf 8523341855)) (node (lf 15839568098) (lf 114362497499206) (lf 15839568098) (lf 15839568098)) (lf 3195179)) (node (node (lf 401449) (lf 7822320299542938452008) (lf 401449) (lf 401449)) (node (lf 114912455614601) (lf 140746616209416) (lf 114912455614601) (lf 114912455614601)) (lf 1153054011597390000) (lf 3260781))) (node (node (node (lf 918828892453707914) (lf 878300894926897196) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 434227) (lf 9298240000213807661152) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 9445624756539425865742) (lf 14430134471) (lf 14430134471)) (lf 141304224522429)) (node (node (lf 10268893333) (lf 1117015865977405536) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 1062947928685772826) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 8707755000186771390490) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 10671546511) (lf 123159530176596) (lf 10671546511) (lf 10671546511)) (node (lf 96718788228421268288241712) (lf 8707502788712033533960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121098313) (lf 8707863116264642429008) (lf 8121098313) (lf 8121098313)) (lf 3506491)) (node (node (lf 1417261) (lf 9372026945722454507560) (lf 1417261) (lf 1417261)) (node (lf 1695883) (lf 6936669403027247153164) (lf 1695883) (lf 1695883)) (lf 1859763) (lf 3416479)))) (node (node (node (node (lf 9463472261) (lf 1867915) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 9298113870836938735660) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966989007) (lf 8707754992490189996044) (lf 14966989007) (lf 14966989007)) (lf 991351)) (node (node (lf 10403094675) (lf 125357413269556) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 12013600776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 8117261028144852451348) (lf 16711852185) (lf 16711852185)) (lf 2105473)) (node (node (lf 8043618172539944263818) (lf 1144052856904466556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714816837451367415836) (lf 12617932860) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1585337444088922192) (lf 8191246178216592326704) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3211535)) (node (node (lf 123155906789528) (lf 9297996766251510611992) (lf 123155906789528) (lf 123155906789528)) (node (lf 1859779) (lf 7674638242969750470664) (lf 1859779) (lf 1859779)) (lf 132507057823917) (lf 3162443))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 104465417232550) (lf 1026926280236859444) (lf 104465417232550) (lf 104465417232550)) (node (lf 1008921229322191048) (lf 6493920524759159963662) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389615675)) (node (node (lf 117108525703317) (lf 1080971125838446656) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 1062947927880466446) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 8707754996888236507156) (lf 8255135771) (lf 8255135771)) (lf 70926889394241)) (node (node (lf 12684861595) (lf 136350717116456) (lf 12684861595) (lf 12684861595)) (node (lf 7084401006900703232156) (lf 16577593424) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 8191246184813662093372) (lf 17248821469) (lf 17248821469)) (lf 3293467)) (node (node (lf 11342766243) (lf 8264916056523206393896) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 8707800026287440527368) (lf 1646665) (lf 1646665)) (lf 8657969233) (lf 3293533))) (node (node (node (lf 900812294652502148) (lf 125357413089310) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 106114751783081) (lf 9298239982621621616704) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916693) (lf 8117360104038119899150) (lf 14295916693) (lf 14295916693)) (lf 68726792364093)) (node (node (lf 14429708439) (lf 1080980471888609364) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 999897533499818004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 7305703371390492999706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224686305)) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 8117197971152999383048) (lf 17114341567) (lf 17114341567)) (node (lf 6913024071) (lf 120959567364166) (lf 6913024071) (lf 6913024071)) (lf 3326251)) (node (node (lf 97318121824393) (lf 1026937274547994664) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 8707502790911056789516) (lf 745551) (lf 745551)) (lf 2056437) (lf 3359091))) (node (node (node (lf 1216014782356905990) (lf 963877534184423468) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1532083) (lf 1117019166726881382) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 114358739402766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131228)) (node (node (lf 12416393365) (lf 1144037463741677664) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 1153019921233346586) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 8191291202118238208026) (lf 52232909938719) (lf 52232909938719)) (lf 3326211)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664571351088) (lf 6936642379230459625480) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925227) (lf 140751448047696) (lf 1925227) (lf 1925227)) (lf 3309885)) (node (node (lf 7315267629) (lf 7379481350381815316524) (lf 7315267629) (lf 7315267629)) (node (lf 1794187) (lf 8707556834106585333772) (lf 1794187) (lf 1794187)) (lf 8389599349) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x314c7498bdb00c21d14098812918de37946214745882a104c638817518a6058c1ef87449d6b038c0244e93825a01b2742ceb102c6104c0be81711a7e3a4c67a87d10fe21cdc75a8e8518393ad603183df05c6045409881291ab6379465e4e879d0e164a759c7f3046a1d8c12a4e879d0e1f42742c12d1d091eee3f987ba9d63105463a8d43081e3a7c5db80631d4a104c2078eb11d663a4c3e987f30ec6023c6eac2351ba93ac67528eb10856092434285d713153ace7528063081e14cc757808b011e00e401b823507c20f7c5958d69165239fc2c981a503461f443e987d501c604940a6813d0fe21fcc3f18cc119f21cdc3b18729012e02d412a82f7022d3ac62078ead1d5f35a46d28c209d5b018c74b800501153aae1f082351d530b8c0f94ea78982143a752c1fb03fe3502751c6150d013a6e0308e9a9d43027c3444e9f80c63a6a74ec1d504ad3a6e017808a9d33133408e4e9387c2358c7498d3e9d2f102c0318e9582aa01ca749c2150b2536961f08da49d2318b431485089d1f0ab42fb85649d1b055c0d34e8b83aa012a744c20b00d91cf63ee873c9d0f1fc439b874585c6045206ac115022e03543a2816c8ccf199c33885fa9d0b1f643e2871900d136966d2806a843f197c10f4e8387de0f9c045421f843e04e473d4e818a221efa73fc387072a0aea73ec2830502007273dc0691b4b36942c94e79839e095a73bc6330bf539d63e287649ce705dc0bd82ba9ce301bc737cda50b2114463e287d88a1b14441f9850c922f0fd41fe850a8edb18a41b2876c8d3318a434c40bd84fa02f4168829285d709fc17548f58a8a069a38ec71d0fe21c22462c101034d230646088c5122e23d2736c2a705460622735c52909e11ea63d483e49cd31e443d64e6780d610bc732c71b0f061ec2731c53909e10bae1b182ea8e1b1f8c3864e1f88a613aa3fcce1f0ff139863f987d28ed31da41444e5f896212ac3678e5d8c1e18da172c279021e0b9272dc27905c939663fd87f8918323144604e57897605940894e55812e044a729ce4500d5394638f87918fe61e42727c67d09e139360898dab0e21392e72380689c9311942764e478746391638d87830f31390e0ab84f09c8336bc03f4e3f820a015a71ec0b105111dd63fd87749c770a8c7144567838a159a380c701051138e62e285bb1af538de08480569c0f189c70343f787ee0fbc71ac3db087d38ce23c850a9c630f6c0f44e2f86d238b60e082469c5717c4341429184fa0b3c30b82909237189c16d8e06916f22dc48d4e298562078a31bc62705b618da713c6270c6d389608080c49193030427647b59c3e1ed23b8c16b0e8b0a7c3b88744916f22dc4644e23826e2ff2144c2770511388631486430d29387e3fd87e49c3b09fc32782f29c370184134822891fb168434248c991921b1447e47898f121fa63f587e8848718a41214e198c261a0a14bc27d052d38563148e14916f1aac35688b68d2f18a434b4e178c52190c70ac36b0d2d23e62d0822e918b231447c86b9116d231635b86c51189223644086b71119326664c812f19691e2e30b86828e0b1c143c54e138202031a708c10900a9383e29a84ec8e631fac39847878c4e18343c382a50c6d3836313861105a618da3efc0b101d51c1e38387df0bb5382e6fc872c8f0f15242b347698f0e1fdc3b4476d8c9e1a62397c7070eda0a7a380c7690e021cbc0754e09808a0f0c5c04db581d60a7c6da872c9c0f182c31b4e058be60aea399c61b05290dd63c283748e071c0c3994d9784fe365a701c27f0c52193c2fd4e0184fa0a4214ac27d052937fe082805a9bfb080c1028c0c9b2f193c6cb49178d7e245a6fdc20b0b02164a6fcc7fb0f69090e321869684830904158824293ab14e40808151034d1cae3ee872a8d13131c08e428f84fa0a3a342c6890bbe1a122aec27f05d5153e30a8686839318ac0e4854f0ac9155e2ab85e10ab9274e4ea89cf0d56274a53cca5914f21b0c53d4df785460ac40f34df594ba2a243538a8a8c3318642a946d78dae0d7c34c4df3829a37c6030802300e50e4e1c98385057537be23c83b69bdb16441d28deb8faa37a63f187929bcf0ac41cc44738c4a11ca6f2c40b0046056c03947718fd61dc21dcc39b0771246e48d88f50d6623022b4c2d505b206920f5c1c50ad107960f282a503d50236031808c9bc7072c2a485649bc3083c03582531bbf1c4c3f987629bbb018c045808d00b2015c06f836705b236626edc40700c2107401d843f00e6063c0454dd98b6e16426d1c0611b45375e3f887549bab07741294dd380d61be638a86f90f260e926e8c7171b9f1f743de4dcd83b606ba6e5c1db00951bf637e875c9b9303f40624dc78b96110a6e2c3a50366370e3cb87518f8a1d423abc7f30ead37066d687489b4f369c3ab4dbf9b4201aa6dec1d51b770f14015804a9b73075c0d7479b8fe21e6a6dbc5810b211d9e14f87671b6b1fec3b64db3805a02026d8c08107c207c26d7c7111b5b1fc438e40f981f20aea6d5c7f10e6d36a639c8da78fe61c7a6d2c7d90f8a1c626d1c40700e936860d78d9f8e2a1d363f1874c9b3b1084046444787da0fd421f4445888a0f9c22347cb8f9a1f2a6cdc44b08dd366631581c50575365e1b282f286fb0d2c1be4d95839615aa6c9c1c50ac9364623f80db09650dde15e82f706ed) (q (ReplayFast.packedGroup 6 0x377e26084ec9b4b05c47504d3f8c9a1a624fdc65f0b2527e60358ddf04ad1fae4fc89e70d5627ea3aac7eb0ea92cf61b4823e84ab01ac6ef8254967300bc3b2c02100a91cde75c84f085df09fc1b182ee8e4f09fc17740d58e6e02dc3f8872680fb01f42088d4500fa106420880d518fd1ca608481a486df0534080819e81ab01f420b841104920354394836f02fa05c467f8e6b026235ba394c0d500fa105c208824907c20f7c1b7816302fa05c46bb8cff1cd607ec6b7865f1d0d0dbe06a807d08220dba1b8c10b03490dbe031840f011600140078e9b011e08d475683e11af635cc68182150cbe3a9206ac0d500f9087e3f1879303a70f2c1d240d580c6105c20883e11af630ac6bc817d043e35cc06a8125025a04cc69f40d587c210446bd82151856103c20b8d7902fa3a7c5e0806b0e321f1438a87e30e521c4c3f9870b0e221fc439b87651b4a087c6b980631d3a105c2088d790a5200ac59c8b3d08320f7c1b6837105fa0dbc1878e7101aa045c0e98097008e332c0718151034139c668181410d12068469f809301c602d2724c5231c911d1e3e687469a7f340c7508cca8ef336ac3bc47d9878a0e8a3ebc2171ba51eee3dd87ac80fb01f46a147d38fa61fcc3d6475d8fa21fc43aa81f08e8b0f846f6407d9ad21d1403e865f1abd01f669f807d0fae1d14742875d1ce2196c3ec853b18ee106c6b34e7198e6106c6b147d98cae1f6272ac0291d151f6672a8e71098e1f6475d812d0836314a3ecc7d91ca939c62018ed69cab2f6c20d8c1c8ebb1f5c29a8e71183e018c74287d708061d1432b840f1d5e0efc75e84c719ee04b403787190e361c443e287830fe21d743cc87371d560e8c047845302c613d472a8151197d3af627884eb024a114c723ce4700dd39c63eb85350e8a3a143eb8ed9098e3af4738407d8fae100c3a286570a4a1304278815500f93a4e3e8859080fb3a4c3a286570fae149420184c109d6114c2788e851db631cc60f81251d0a01b438887f10e6e1c643e2876502a2050465f8cf7012e3954769807c9db714942608ed98806195c76bc4f1024a39c61f08e7118413b4e17e830f1da602e476ac7e30e513b4e1ef87150e7601b45fc8ed1812e045a760c7370fd71fc43c747b78fd61eda75bc1c1047d3a66241850a9d27103c3eb87450cae149420184c109d61304292817d0a16120c75742ed84fe0bb23ecc06d0e321f143ec83e10b2139ae2058ec08faf1d143eb8d5f0cbe35a26a0c02f01191f5e3eb8d3f80c209242058e9299eb13047354cbd8a6e13c23ebceb71d0a1d143eb8e991a7e3a1432b8413183a358c32d8d670a7e35042638ebb19ea01b438887f10e6e3b4465e815108ca13d2768c3df1d7f025c17181169a83195c1ef84f109d604940a8814108a601b465e8d4119e93a6632b84c10a5213c4275812502a205042298e851d31350604b87110e2a1fc43f187370e52350274ccc2100da1c4438a87f10fc61cdc39483df198233e404b8d41822e0c0c05c47d79d0a1f5c6a08d3f9aaa34fc60c4d419d0a0f842098c1d1a76358a3ebce8507c21f5c6aa8d3b183134fe1f08d3b9cde01aa3ebcd69082a31d429483eb07de103c0be808b1842003c3eb8125025a04cc0cf811d0202326a3ebc3e11d0a39c23dfcd570ec7104c6b2474584920f841ef87450ec61f5c6338d411a76106c69f8ebf1822101c6f98cb31d8234f422c8e9909c21efc3e287d91da13a666f98cb300c20494095807319d6001c0ba8e989da307fc2c947d7841a1f5a760c0611d253abe201853d087d1f5e7578ed11da6101c6f983e107be35a46af8cc10b2604dc3eb87dd0f7a3b02769c40700c20924749c1551d253b463a28d569d9f114c1d44ecd80321002765c0e3018d01f603e82549d9317842f786869d8f100c762c53d1c693ae632482ec9d670e7c2fd4e9b827a3a6c0394ea59d4a2ea42c94eb18a2e137a754c28503693a961f08ea89bab39fc0d24ba99bae1f423b1c0630e8a092475c8dd51a76101c7598dd51d721d1469d84071be632cc6a083e10ec6058c0b88ceb1caa3a943a085930f061f6a3b1c063081e0f8404580051b4607dc2c987d30fe61d8c5d44dd59d72018c3a28249081e37540928eb100c63b140b88cf3026204a46a88de519713b1609280631d5a022c6a8800f000a04c40398cf31d370fac08e4dd5841a0f846ea85931ad1375675c8745041a37540b181711d36101c6f987d10fe21cdc6608cf91cab0f7c72a4ec38a8e110a74dc3e107be35547438cf29bab1d1475c820d00c6103c1f083df1d363ab4045808f000a08d46ea840700e6053409e8ec30b2633dc65f80971d561d7417187c50e7e045a761c3df0fa61f5c3f987dd0ec61ef412981dd17022ec4760c45909c137562078ead041a0f841ef8d551baa35442c9836d0fa21f543eb87f10fc61f7439b87290f7a137c28981a3034a053409e80e3197233cc04b811705ee02d275cceb91a82304475fc2171b493af6610812d19f13aee60e812d19e93ae67428eae9d6f0f846b48c21043e357a759c1251d253ac62038e93845601da6eac20d00c6103c1f08e931aa92ea60318e9b011e37545d44e938b26023c75987d28efb1f743be4e85842a084c60f4c718f061c6a3a2c3e1082a3a947588e8518e6319c2c987d90f8a1c643e887f10e6e10542098c7102ea) (ReplayFast.packedGroup 6 0xe927d6cfad0d113f0627884ed0c2a19142fd43658c9e0d9434b4fbf82c63ae27dec36302413eee11280749f731c643a8820f1b713ede29184ea9f6b16046ec4ee581163b940464fb38df201ba7d8c4c11f5f148c2764ee586ce3b927d6c1830802048432882ec9f5713042754ea59d4a1c2a784c20b1e111e9629b84ea897f00dc01c82ba897b12f425f845b0bb71e942ed4dff804237fa7d4c03f05753e9e27981211f4b0d8c3c64fa3805201226d8c2371b613e8600f8072815307e40d580a90ded3e7e206822500ed3e7676a873a9f3705947264f99883605940414f97818a18740634f959e0a1e646388f869f27083c0eb8dbe9f2305f42138e9e9f1f083c6e94f8d8b12161c2fd4f83846e3e0c6d94f03818a3c0c0634f8b82ea04727c4c097024e395a7c3c2031e0d3aa62298ea901913e1674385fb0b1210027bbc029019f0f447bb40c9819e001c0644f838e3e3e063898f7f83fa01aa7bec1dd041e36fa7bdc03b084a1fdc04682391ce60e447bcc10b034d3dde0ed8eed9d1e3bb40254f758e263dce101806a9ee305c47884f6f86c21e327b6c20f1ed736f458dcb1b00d53da609a84591c95074e38f879103a53d9e3a48db89ecb1fec02a4f63881219cc2d24da19b4201ba7b0c459074536be6d787f289cf1bcc78744e589ce130426284e50d3a1bb27afc171011d36be6d7806e9ebb1bc437786430d393d6e1b2864f0d393d662a485649eaf01bc7aac7151bd23a3a7a9c3e707ea16a27a8ce730116023c01b823b05753d3e045803705753d3639580b88dff00ac1e286ff0f320e8a7a5c1dd07a2012c77683a2820f109c28740f9820e03e27a4cc7100d13d1e1df8e369e8b0ebc1d1879b0f1d3d0e11580709e833cbc79d4f3f8eba165279ec6fd03e13cee04b812b02250f9604b858107ca1ea43cf873d0ea637a408981b301660ea279ccdad00fd3cde0b981211e6b1e347314da79b4e07c2799c155081601da798c7bd1e093cbe7608f049e5b003c02b47f580521fd2795c03500391fd60ff87f49e5311e41da47f5846e1fd438f80808feb1d5c3fa4f278b021bfc3d44f258b021dca791ceed07493c861f380729e3f042402e4f1d8e4a1f4278dc00501153c6676d80549e2f16446f58f049e2b07c43af87a89e270e5c0d24f1182763bfa787c71100d93c3611d82ec9e171f6c784cc7100d53c1e09a806e9b7704ec6dd4f0588b20ea2737c5811cdd3c0e30e8e009e0312e43924eff813e0472770c3831dc11d9607e87649dfb16043924efb8976393275cc02900fd3a8610b806a81e703cc07f82ba9d330e5c0d14def805202026eec58103e136ee04f80c69b4b058c11b80829b37193c1b282ec9b23059472b800100fd1fee0ef81e105751fde212803b01150dc61c883708feb160411b81f08fe708dc6d947f180521f8e11b80808e6f09fc39b47e1884e3a623e6c02f1bb91f163168d908f87104475047bf882236ea3dcc1f91bf91a3e2118dee88df1894237468d8c4a366a318c61f0c6111c631284708c43188434743778c421a321a3c34706ed1ece09d8da48f1b09fc75c47838f7e1d8e20887628e6b1e3439a46ff8f061bfa3c0c7830f011d7e3c1875e8ea71e0c3a947418f061d02391c7830e451dce3f9877280071fcc001474b8fe61d2a3d3c7cd0f711e963e687b281371fdc04d47a38fee1fd23a1c7fb0e851dfe3e2877e8def1f8c37b47258fe21c92379c7f10de51e863f887c28bb71f842ed43e58f4a0f923cfc7a307c91dce3d083e48edf1e9c1f247258f3e0f9214fc773053d1bd63b7829e81371c9404d40038dea000a37fc6ff00051bee37d80028def1bdc00146f38de6000a77cc3d11bd93bde09e807307d604726d9c4191b650fde2a183f68acf18ac2b346d78c521b5a344c0650d11378e3158de283d718ac0f5411f80ca047a08dc065023504860328120824701940914e8f87a20e921dec39b07790ed61cd83b48113018c044409180c6024234ac6290d290bce13f82f285e309fc178469d8c521a7208ec065023901de030807680f3018403c407180c201c234dc6290d35029614180a4852709f41494d958c5636522b5c62b0ad5158e31585629b2718ac6c945658c5615921ddc39b07750ede1cd83b68aa30e7c2a8408f80c6023a045c063011536760318d9c80eb018403a407380c201ca23fc62d08fd17b62f68e8e9deb108474f4ef38db2246a6f2c0611bc93bc622984ec9c9b049c04b8e4d00dd3bbe01a80fd00420f6402b4eed8f221c2a743c4c51d0d05be0f081df02e605bc15d4eeb898214a4719c4231c6536960318da49dd30f9c1f984ec9dcf018c0b886890346003c051838307220224772c23905753b8e08481a69da703f47694ee187223b6a76fc21d1ba53b76385871f009201fc0718163033d3b6e018803305753b4e76980c69d2b01842058e949db3038c0cf47938f261f8c38a8e889daf1be40344ed3801e015275ec0610816055400f80728e3701a438d87830f323aee1e183a49d573aac218470f8f061c3a755c7ad1d4b1c4c0344ea1878e10c26ddc3c90861017e0ed8dba80bb0174002805e9d3b100c29d84429d37184c3434e8b859e0312743c4c30bf51efe3df84171af13a160f98e718dfa1cfa39cc7f30e71013e0ee804e96371c2c389c7f30e251f7658c8b1b05751ef63de87dd0f29))) (q (ReplayFast.packedGroup 6 0x143c23d803906d203ec15d81a5072208fa01eccd12152332c20783e115ca2b9c01e8cd50836312c01d8a6907ae3bd41dc83b71f9202340e580df003e08d41b382bb17e23d24086840519ae087403787190a2216542c886590b62336c6f0c5410889043620790a9199611042d8810d00ba073c0f08de1196129a6534803d19aa106c625803b2152332c20783d507720edc04684770953072c254856494d32e2c572803d19aa106c62587f7081e00ec04683672152332c1ea83b708fa2b9c1dc81cb057611dc66890b1091618d466d8de30a2e0f4453450b1a152332c5728ae70a8603ec1d94f49825e328c3e0c1710fed1a3e20383d7087d0ed626f8f490f8100f61cd90a91996103c5728ae708f20f5434783b5007e00f42b285f509531784235403d87aa0e6c34784790a5612a425582dd007a05fc28590af87d610fa856c39b0d1d42ae33a85a6a01f1304204900ea153104466084151896104c66a8fe582fa1fda3efc4091fc91a3615f87de81e3035c34640e981e20a6c07442c1858218c27d4c4071f4100f601e8fa8a14f1844852c2d31c01401e0a49006a147364438850a1883a107c23f509f8b6241ea84ec4c10846142284dc3cf0052105438887151b5a1c34040807f009642140688353037236d61648db4a13304b46c844a987aa12a284bc02b078a012200bc0170012032a254c4790951116e225845aa12b001c344471d8052105475c871d2109424e01d8425076d419e20c9066a12316fc21a4ecd9d9a0482847c3cf085d423614381db1391422e20f843ea113375c0f7508785f2256283ec419209541c620a842ea0df059475c4f398266305610c806e980710840454a1f8c0218c2509c50506d61a6a507c0291e72012a506c09720e2045a504ca0920fa3052504ca090416300a504cd17181918263048a1f0c0e2822304c6090c0a2832503c201140b281450c8a0d05ee284a502ca05141e0c0c5034a0585fa0c3c50240c1818241ba842c3cf0091420e20a8080a103055c83fc67709dd41f610b8d169b2336ac6d6841b1b2141ee38987ad086106d60eb8287036941e61e683a48e4f407439381a4a0ef391403750759d82044a839c3a51b8606d2838c73d0e2e01ba837c61d0529300e10d8c029a2f083c10c8d16982b08441068c1481bb037400e506d89f21a32835ce590f8d0c0618c8301149940c61098da8a03310542184e539cd210c2537d031086115de2bb8a6e9b67085c6d4ce5307452a0e014804a94a30f3c80c4a43950629441818a4294e336a472b457b957e36cc59345778aee29c42bd89ee94e32a042bbc5770afa27b2537c9db14de15e45385069800e00140705067882e322a1d9c47f076612ca832c1630a15418e00f80569f0f04d47c390619ba2137282fc7ad0f223d82771c3971dc5417624283b6a0b71c543898de90f5a0e8c21784530a2613ba27ac02d076113be27783eb09e941661b3823ea0af101c0395055803e16ba80fc421087d1f86047850f0fc2407c275505382be088403b5051800e01ca827c38b04e141360a08688a09700b41d74f3b89723cea824c7bd09c11e063c087c0a08f15141c781a68e831d043e0504582fe069207fc0ff0722069a821c3a320831ef426e503f81fa00841c1838b07223c0c76d809d1ec940f60b8808aa07705c477a50399cca10ca79bcf370239040e081828b018940de38c806aa06b16040fa503380560eba818ce69074540be09780689f7701a4790c7151bd20ea26a0c01f1e4235022d7c40d1f75169e2d383ed0b5d40b60e585648f9f07040f147358e6a1f3a323c4cd023d071e00e8e7d038e0aea322c6450c8e1002815c35506ed40a60bd808ea04f0f042175025881605542765023880614f4221472786b21c9a810c03b084a023271ec605058a0c3c71e448d806a0edc2468056a03f1b2c1b4824286f30d341bc40bd867602f280ec11905dd29b64ed8a710ae629b280dc6b9058e18c43c4c78906f140667478ef91bd20f843d78430a02f190c34c4eb1896e3ac280ac7231b65404e28a842ca0230dac34e500f8a6e3f92806c6570b553ff609e8ffc8b2713b427a84b50cae1c943e885929f7b0fd448bc9171c2a142277fcfbd1dfd402e0be81a49dcf050477350098282401e26384eca00b008c0ad8078a00711742318f8ca003050c77f4fff82aa3e7a07dc10b01f60aea7fec175033d3ce679c87089ff704ec0ba8efe9f1713347c544e78406139a7fcc42702fa022a7fbc235011d3fd60ba81a29fe70e5c0d34ff1872e09d23d8cf390f551c8e39187b09fdf1c943d54f27812e12e47934fed840a16d42c085911fd706bc3a9c7530fb51bd62da8fe681371c3c3d840038006026c37a4fe983b636fe1018dbe9fcf087c3e14fe58ce613aa10fc21f0f5d3f8e3e18fe19cca01aa083c17d020d1d866d687609fbf36e46e183a49fbb16dc6f64fdb801e016a7ecc61b1c013efe6d68fbe9fa33f441d24fd78b023f5a791c3c51e453f5e2db8ef89fab19243934b39820a2ce27e9c5811e293f466e181ae9f6b07fc7da4f239e4636f278ecf1d0b213f3e016841900fd3b2e1d1804908a63b2a7e6c3bf00b93926260815b1c913f2e2c081ff03e13e960908fa50239387e32b8e1e9f93109401a83b90f9a0eda7e3c03507360f643474fc5881605240394fc39d76370c6dc47558eaa) (q (ReplayFast.packedGroup 6 0xef28cec171023d410622c90411ec13cd61ec919896f704b40998b7a8d1305c426381410d12047c007919b1e6946660849198a33708ec0bd8088a333014402e4fe1897212dc5ca4fc99ec23b0479d4e45882636025e8c5150a362f420e4c2230cfa169a0c3ce451ec103de7f0843081bb00dc0c3847b013a03dc0704051a04208ec3fb8425005e078406e805107720edc2f680df1b3103760f09021047608e43fb8425073600bc0318e7d1f9245cc1de862b039203728cbc22321d53e162048f84a32b10242d283fd09d545b61f3916c8e4b104c25d8724a32710446af5191850609fc090518f8f1a048287ac3cd21e9463628c842ea1e301bc878831ca31705040b886892313003c0455187877e46162a1901ea30719f4202814b098e14d42785181805e38fa8bfce69086945f620e9022a2f740e40345179884e05f4047517787ce0fd42d65175827e0bca2f7c5df0bde15627a7ce731e9d45ce31680df057545c6204867d02ae33d206ec02f00c61fec02880dca2df10841ed91248f9b007c3e64f3f840a3cfa890c1f922413e6e25d8f9a941b049c5064d3b843a34ea761c4071d85026e2e1809aa1d314cc8744fd783fe3f5a081c021020544f616d87cea207103489e4641869a440a27ac41909e90d461a88640a10314fc84050538816414a883c40700ed39262058e48a00b102c80242d18662441a060c2d1018102f630b80bca2db0fd42d54f759eea4062875c40921d545ae1c58274a2d31bcc384804aa2cf14d42225165883e14c46e35163898e050427851618e7a1c5c03451458cfa451281bc277040640dc0d9515f8fa21652281c4b70a05449e1ea9126a2bb0e240d3515b8c36154a8acc3cd22af42d4800515582e60e0c0d15153883a0f5c75751519e4201aa8a7c53902123a326ffc3d91bfd42ce2da90b295cf0e8c5738068a29b007c038514b804605340385149805642121d8c41107920ec28a3c4030a6a407a7dbc4c11f6d4516263814b09e5450e734842ca28304fc1738173023544fe0ba84cd027e047289ec22700e93d262018f48a24b1014892513b9dea41648644e459c8a3c1a7b9c6f91ee53b4e0108ed2a27310741db5137803e38de0178e36a26b0f346a2513387820e92898c11d225f0fcc045512d8e9a1d62895cf250f59371e2028dc69dbb00a476e5001882614542174fad87a21f5a7d3c4011d670e747594f0d84163d540354eed87a207747764ddb87aa376a765c149098e101c030842120ae001c0058fac82b7102c0ad809f098e3e9c80041438286027c76544cf899e023c78691169fdb076c7f64ffb899a3fea894cdad0fc5449e20e8440a24b172c22050078816401a891c479095501e60118078a2431c246d6870b0eae36c288fc41f088544762a184449edf16d43e1432b86563dba88dc40d00f1446682b84211e35445e04f811aa22b04d40998baaa22713ec07851118596287a887c0df031144362a18442a06f1d4481b510b893e0312884cc97025e2f92144c6070511441e16691058c2e3802301c15721f10b0630182c0a2071a9c880c63b0c4143fe1b082f29ecb05e40bf8f6486ef39641bb501b8bfe406a87ec6670dd543ee29481a09d9f3b3c27950f98cee13c2320c6410c413a960148ea5009543de1678732a1eb170c21850f385a60a4a878c77d0e2d43be11a8272a1db172433a85aa87df0ffc1f78e0ea1d719f42d54e4f82ae393a6d7c1fd1b5d1e7e6f4879e9037207440d801c9d0705c409e8ef700e6003c7414e3f804238fa874c69302fe143a873c60d0c6d405611b9014a177007c85d5015a02a1f0a7c0cf810f59026e20a802903ba026a872c67b0bf5438e260841f21c5095e0ea820f04ad438e292850e9be3050c6f8506f883641ba870c4071be53fde25c82e31fed1cde39b8120a1bf00e411f50dd884a00ec3fb83b702c611b428150db880e1a3a86bc42721ad436637081a6a1af05f47564253846e094a86ac2d1051d3ca62118f28a13b11e484e50d388da0ef285fc097212b12e485f47bb8f76137a6f7d0951d2936d66f781b9005201fc02480d106a636d27f7cfef0859434620e83d7219f00d41dc50cd8a86069a726c2031c991f8620e87e09eeb3dd43d650cb81c6144c0d2409b87a610c404d804aa19300bc6ce50c7803e368a862c02f03c2077c73980889d1b0e2c74650c38dfa07d2860c153044201c285fc2e30262045a85ec2cf051d42ee0a980709ba3374403650b9831e1fda85bc38f0716175285ac7ad1d9b1e441d242e980ca133c1748ecca097106482547298a861ca2859c3cd1ca7394c83c476f8b020824171876f21631bf481a508b881a089c03b468f8a56422a246c3db003e1074246868e9fef36ac6eb811503de058c7fb5065879e0e8a825c79b1b5a00b4825807f08da4192854c23b047203ec73981a49e93107429a87e187aa10fa1d8c02b076100f67a490a9199600f429e8403081e0f546608419082e312c66a8443098205f43f04f49a152332c01e840f1d5d3bc6292843e95cf0494778410d8116069401b80391cfd00f6086803d1982105c66a8419189642a4665840f15ca2b9c295843f08860f6c0be808b011e00e47a4823b04c603ec0d24f4997163c8c6584a698f2e14442c7410d807a330420b8cd50832312c8548ccb081e2b9457383eb0a5605f4285808b011e) (ReplayFast.packedGroup 6 0xea4229924681771e5439580baa4a30efc1e783c51a8a35fc63f8d570cb63c2c014806b0b2a1c6438887150e2e0f841f187511b5a37a46e7807f0752058c2299251020248846b981391d62137c6bc8513224549466a28ccb249f0a1c0d94011812e1bca004c0110012015a926cdcf09c1492e2298657248d23162a188c4a49314f420184f0a1df160487785b11bd9315621d85ce988b31540938c44a48f14e490351058202054423291052449463e003918ea48b130482552438a621112877c1f121de06ba8e7d1cf074949060718e8ca47704cc0374da1843a3b7c91d83bf072e1514084805d034e073c0928da0a47f189c31486eea47b105407b523b9e123b7c1df83d124722f0206cc1a701b2068a91cc5cd1bc148de20a90b29e1341e47848798a46b35cc919c1871995377603587190dfa3772918c45314dd48be0b18f12a11340440d04f0f85c604b48448f0ea1df073c877522d87e20fa4221522b88b23c84783414b898e052c2785229878635b28efc3c3176d46f666d84591b0d41fe5c5845917913eae20185251f5505760ae84ee838b057483f404f809e477c0e28d29041648a48ef81c5009e48ac654803b1ba60efc71f91bca45748a48ef81c5009e109401d8dd3077e46f48568e9f1a4e058c0b88efb19c148a68ef81c51a52013c10591df038a346c909804e838b013c90781c4a44f151437651af828246ba8dfc38f027e06820e2d1df009e07148df8f8ea44b14e423284ee864f0d64193878ca44705442775221820214e40a884ef0342487e16880c8a33b0504263919ca3ef040423291f6a43304d432c8e7a8f9b33f477d8d6e815702ac02441c5a3be3e4490c8eef07b21fdc0b8810900ba109401783b9038a078c15085570fee058c212804f0f9a487c10b894aa43f35dc6648d0103fa3bea90ec3c3197148660279219042e155c033921b845a252a90cd1df1aaa013c90bc3c31f1d48566388ea0a4270f0c6e9521184fa032a907cea1236f46dc38c520d8786355a834c47b20d1477e1e691dea41714e40cf520984162942903c15709dd43f61c790fc9f033e0421851f58bba17ac313846b095d477e02780670f72374a8eec7ad21e9475e2da8dec9e833dfc792ce6521e91e7e25c8f40809f3c941df879f226e013c5e083c51aae434e01d8425077240840e58dd89d07434c7414f259e4a013c8e98d2aa39716c43ae512b820205340624f25809e35ea740c42702fa02423cfcc2b009f0f340274741a40a1d0479d479d9d02165a027d1f52256013c8e5879d000a434c7fc85811a6a104c3cf8ce88f3b472c02791dd1d06472c02791d719d234d425c817d1fca14bc7fc91791a4600e4208823f1e4a0da43ce91df0a19475e74b8d30a3973f5c027c04f1a6d44c628a87bd9ec21ef4902404f8b86013a75ac38f0a0712740d3404f9d6a00147fc8d89009e140a869c005000e05c409e9130809f3ad40028ff91b12104c21887ad0f22419422987af0e1a3ccc29c8155045613bc19a81a701c6013a75ace971d6a170c281c41308621eac3d08d830a2a434c01d8502a1a7475c6b44503884a1fdc8108dd902c6072c86985029d6b36242e1817d1fca14bc7fc91792396009c01c823f08620d6c3d781a50e1a3ad28eed1f31d2e3a0c67185810e4a4772902c4b908b204ac26e4dd58a8a3752901c1dd23f147ee11a8754a25747d48fd8ba723ea47ec69b8f91003e3af471b83d9225547362ab8984a25747342da8d31225634d28fdd1fb23a62f4c00f8e3707b235a2900d0b50d9947fe31686290a19276e0eb89daa3fb1eb480051fb875647ec1ee85c30ba625d28fdc02f0212007c02a81cf23f307e47e851f5879a47d4607479f89761e7c1d244358a3610d28fbc151018d47d63dc8fdea25712dc89586cca3e7104c809c4b722564002366c4132025090e3668242a3e305c48265143a2863d828f7c14f07120a2c0d3849501911f4e3e98596a3db45cc8f5c6270961441688280c8a3d30d6c11f51e7874a47966f58594813b027400e51e38cae13ba8f0c35f0d35477e23690329fef04c47fb51dd8f1e3a3a528c5b514a1476e20990b2a3b304a476844bd95ba2b6425e8c9e8bb700ec23c83bc88b7112c2ed845a815702ac3794773882242ca27fc4ff0ee5475e85a87bea3ab12ec3b747558eaa07c28e9d1b9074947460fc8fdea39f1e5c28885969e7f160479f4e859d0a0442251c4a3093a13aa8e6c4110826347a7a6c795050e025c7a651cb882235a28e4c15900e1471e2e187c38f8639a475d51c581b20aea07ac0f5013a03820f8c581040a07c23a2c5bd04221d148594fcb89721dba5d4cfb517523f2a8e1c361047d470628386eaa33f10948cf5189884e06148c48122a37f0f445df51bd87a22e7a8ddc1ff1b6d30661e68c18a3731e5c8dbc5111f6946d61e18b20a36716040d790598ea616523bdced50ef5056e232815a8ebb08442c0875d20b146c62888594a35f131c08f5059842216427e0cfc1080137663fb905920412ebe1e183d1175d30661e18c189b7308142c08dd90ea636e23e6c03b07720edc3e6822c8cf746b4276867b1d0d46b627884ef08c63a1a8d5c12f1ba212e409784dea3530e6c1ee8814a34f0e2c1a251a587d60ff42d54f519ea20adc772c0391dc9468e11d808ea34300ec3fb81771dc9467e315862d0076)))) (q (q (ReplayFast.packedGroup 6 0x6746d587251fa204940f681168147077c0f0802f233605c4045808904b209846d08f5322da0a0c051861305763cd62f4855889cb00bc8cd8f9120aa021c8548e9f02e23cd40848f1f0f06306427250a9805e466c7c89055010e103c21281091e3e306470880071b4213966158c37074a37a43d7918d187a42a42724da187ea0fcc1f3802f233605c40448123224a17bc324917704ba169204ec02107e239f40f0825904c20272591c413186d28a62df8c3c9423435402e40878406021c0178a1107b638fa508d0e516463b7c5088da0944f289c4e08573145146f62d585a70b0e1562676c12719d943968b780869423021c2a5c3db228d021e101854b04062c8c76f8a11010e3682508c203229e021c2ab802f23362c8c76f8067046239a42ae8d111a9a0b8c5084da199ae061c6c1478d968e2d2415d4087810e080c2a5cb39039e2c8c7e8408784062c8c043854b229e48d22a5c087164600bc6a2854b074a1e647e88c71039e01bc7088139025a001c8f8454b964635140998fb2810f3e4479a878321ca00bc8cd8b2324a2021c1c5854b19b6368466a40879f223cd43c18109164600bc93b8171011647d41f38689010e06940ce8513024a01bc38a87131bd21eb41d1842d0b7e46f2043c02f02e20224045919b04c6096c12f916d1c221e340038086a4ef49445918cb719463dee7bd83a4a4a33e4479a878321ca00bc8cd8b23030e49441c5914f0a9649da7f5c1711fd549de6c08d871b430e942df8da08a9717242a552519646061c017925102e2022c1f3868923da3522928cb231f6604cc0938cf089cb17241cb84e4a3eb04242a28f129c57178c71547df8c5a12b2272c545034e3d740b084e509361f7a8f8ccc523e2327264cc3970a7e069a374cc99025a04e464f454b8cea42ac2f7869d0dda1284374409d87e23d4c8b686130ab217a42a5809d057542a611190a8810f0fcc04381228bd7088c2e485eaa3db0a1c6e250e584064392892c123023a04fc17650e596463c7c0e78fd0a1531724928466b8cd64392702c5e71c0940ee34085e10b1540e681c806a96470efc033802f095e466c81d91f5079a0f0c8cc8d5516422c8c89281091e3e431429c81e103be097c0d291ed2151449678f81df03c238dc0038109005e38fc8cd9125011602241f383f307ea098412c825f0b5606743c69275824605828fad14f040640ec1df802f1c7e0f341e191991aa248ac65c51259ce645cc8fa503b877e00bc71f84af1dea1084892903b02c63abc8cc83c3197e35743cf8cf696f72dec5c8812716fd351e0a7867d2449341e08a83e303e933be677812d0272341a677ccef025e351a939c5bf1a9d49c61ea90ac838b11940e24e0f8806131c2328e0ea4df0f548915205829e2312865cf610f2a373c39584591f92025c9028163219602da89cc5351b8d0f5e01a83d72271409e2089026816b150c6e340438356000402180b484df09bc92fc2a524bd49b620491a524aa13c2935c2071a8949a67e38d6aa4cf1e4405783a2a2cf0f6c8b352658a86498e1ed8444a4c318dc259443d883a10f2922c41f0a4a491292fc2a3048d496e04f813b02412f465e88bc50a322f2a7d7c4c102a23eba6e8c1391ba2496a92ec14f0716069a92dc65d1d61448e2979122a4b319cc29f86eca157088c855525787fa13ca271c65d09c549560928ed69bbf14946ef5253813e04ec06248c5871623128bfd17f074937fe01a8dfea4230a0c9085251871a09d2914c1631f9d41de1ed868e97071eb480c4a178b9a3a7221ec3d5087917ae1c68270895f285c76f83bf20ee40845c1802f1c7e43248cd808902ee46d40848f1f0ff618b42ee85eb0c4e12bc258853908d52e0e50b907720423b7c1df8b83079a2ebc91c9228978749446ac83c5178549461e083cf177146d61e691b4a4530f448efc3c3177141de11a820b1bb9402e0f8912d035d3fae09f819c9ef704b483b4e7b827204b467e4e69a3160f9c3444db7872e17341384b83942e2e0c2108db7077e3abc734802f1c7e466410583c31abe48ac6604e698416285c5c184211b6e0efc75783d10b66477c5508a9f179216042a186591ef6049473d4db784160e943cb85111b6d36867348da09c3f45e411d852f02fa47fc7fc8039084e03ec7a783912015368628c842c942f387c76f8a1704163684915922919b60f447778bd69c3f494476f8a171b42361c7a49228944305d47194a17a4a23b7c1df8543088a16c41058a851dbe0efc10592510a8611142c685570b62387c0848f1f04ce09ac0d3812500de1c642888a1714421afc2cb4e1f9dbe0efc10592510a86387c1e88bc89c3f11142d884031d5e0fcc7f5812500de1c6438a85111bd20ea470f8596950b19645dd4a7394e62a143628a5a9fd70fcc9248f0b8cae2eea784cafb15fa0aea132c265034d2e0e1058b83039e3fac1058db78b6636da5c1cf091dbe0efc6d08f0d1e3e2f0c784820b0b662e0c6a2865b17773c2c2cb4b839e1216cc2c6855704163b7c6d08b8307521e5c2888db6970716cc2298bbb0b2e1f543ed874d18e201bc0929253170602cc0d9525388a604040648ea91c1a15f4514833915092eee32b8659248e2eea928c20b1dbe0efc6d08f091afe16049288bc1021201742d98591039e3faa928cd7f24a23c2c03585950e2a195c32c8de91ae6) (q (ReplayFast.packedGroup 6 0xa641bd4379857a1da41bc44a994be37d42548a60a2d308146a643c980560f248b44e8180763a021cac5450729297e3458a5e997b102465e4b19a0a62c62910c46524412ebe1e68bae964f467c59352258a5249e219fc153067d3bfe04f8efe9de3100c77850ab8b9242aa07ac151244900c601880f4966b020459a40cf8056033a943c64b08014a1611e90c8a5070efc7b9528187a23da293fc5430fc149f61e18f72a4f704f482b4f4b80523d2a897c02f02e244bc7b85279898240926ddc0231b751ec620a80290f62423a93bc4fb1a95494611b841b1fa52c762988b1c9ef33cb47814395872a3de266eccdd00a23142913c397244d48d685a90188ec307dc3b0522f877e3c7a908c4151b930f346e443b18ade0ec2901c3cf240547ee2409092a3e30fd42d24e7986da39e28e4c3bf1ed144a67bf91290e2146861df8513087d4666210918a9de73bcc25851958cb2197c6a74f2d800e3cb2830c459026a4184783518f81fa053c0ce51558272305287cc3690d2d345e10e8d1686b70d6c1b381a4951f12a46fa8a6389522a3a52fca631bea12a452f4a638d521ac43518a62a1530d9c1224a8f8d7a2a3a254c6c30d5a12a252fc6a90d42297a254c6b9151909861b39172847b04241ed854300ba43e415382db096612c422790a11d5e08f47c8802f1c7e11fc25483b8847b150c1ed810900ba111413081c1215208f2790cf2100dd44ae1e18fc8a1f304241ed805d0a861f3c22250a986b60d9c39447cf84c21f3a2a6c40d1599094611b82510fc500fe01f854ca0bb131c0a284ec997b19cc65e42d193aa05442bd82d12449377610b82371bb91ea60fa87a8a06b00e48e1808e9de3107c7784bf79f9e04249174185830a143a52cc1012245295e52c8bf714ae1ac453d4bf78d5e1b1c5324a598d861b043548a5897cf304c5f3812b17ed3cae2c385509cab126c82e4dc9a16a43d250bc421142d34ee046836701152d060a68fa0964f10948d04b1d880e447a58cc149098e102c29c8e9509e245548c74b0f8a6e43e257dc42108851d7e1f5910c83eb1d7c0fa47d18fa2375c81a4af5810216d410e8d3b07c203da39cc03b084a0ee22bdc151020215ea089c73902252b8613e82831c492aee0108dc88af711940644081879a02042bd8f7315752afe266827f0506465227ac79b09e92aee5598f9f029a054c09e8ae5163e3cac57d4ab98cfa481a549c27d0506008c895493b881a37ca2bdc57b0bee179415682a103d215645558a9303b624ea555c3cd23a1276e0a9908a8af70204877857a92cb05042b2457b8af62a9c2fb85e5055a0a841e6896507b215640f189da92cb25945534987a1523dfa4b2d1c71f1e2aaa2bdcebd003e103414091031be601cc03a813d03ee25941e0898715722aec2bd8af516323cac56d4abb881a007c55d4987803e018415682a1005e39f41f88e9f0316078c02a4965962e2b4c7958aee8af710448ee87570f223d845688ac9046e0b8c0f74081885609f4141808115362bdc55f90ef15623af400f828116822c9c1e08965161e08dc2bd871f0f223d84570814d1b9125960408a9b21de2ac475e801f0bee17cc2f2827f04fa43042ad8b1d0d0e25944ad8303130d2bde028804e810302045588aed879e3dca040c27f01022c3c72a8abf1d062bdc576833f163a3cac1718ae1124a37940988b40867f09fc13e8221067d2bb615682ab05420abc0a6815315da07b272ac081161e10540148e550f1e1e646f48dad0e1e1ebc03f9085211e058c0718513034a067c1cb8155233139561e783a481030f3c2158249009e2afc20a8029046e0204390870d1ca92bb67958b1c959b04f47d04abb9f42440c6f9813d15992ae655d8ab71e562ae2566cb03159a3cac57651999696146c5a0493583aa24d219fc38b067d46560ba81229b970f4c6e5518984fe0a0c0b8813f02353cae13f827d1e55416e11b89508ec33b5c035812520b509463b08250a2df08dc5615125846e1d724acc95912c20c0c4b650158b86405288dc303206943be1e68f728503018414050e5871a1a1a140c01f0501431603590a98e2a37a483c4f2b850e0b8c4ab428185020a0c1cd8f2aa01713348c44f3b804204149084e71844e446a2b2c4c72321035606a8f3a8a9b15342b24da187263d72392c0230e4903e628a80f8963708044a240bb81760e8a48bc3f50a4611d448b4049963601226a0c5370ce610248ca90030b49139e04b84e684bf3bec679408789361b9a028c05104be021a392c2212391139610281ae84bf008459c814d1a82096403841119ce20442028c051005e021c7c88ebd1d06097c2728725074a1e5c3a886fd0eaa081411a90ef1a82063404447259af6335c6c18d8922623442272c3bf226d097e00f802f218e3ea48648ef504b2062c02a41ed95c62b8415d40f9896e410a043c051010e00bc61c8ab51566466c12f90c9046a08e48fd80f903d9097e0438c2b04be0efc8cc8c1884bf021c7c88c3700a230e401783a50f1e47ec04481711802160439241ed877e017408bc1cf014708148054051a2de014204ecbf118023f246184051805e466c82a808700c6014459c81e103be2ad455990c5013a3d3a028c02f23363e4482a808709ca073c0f081df00a230640518bf118562ad45598c371802025c86280f91ce60e9425d825f0f1e) (ReplayFast.packedGroup 6 0xa8415789530fba08148f6495388b225e2133c9bf162601444a989d3095e02045998abd0406099c56a82831e7604942298f2084cf3e6c915826692a717cc589833f0bca415400f8e950d0e17dc2ad8b35152609f44a98d4515aa2cbc143865f1489254e5899055166a17cc19f85e5003e3a543438a930bee156c140824504fe09f48da8953074a1e5c3a889e113de104c15682ab05420abc80987dc93df16d452149e195be493c6a549d3955a02044e3c581040a475a4e2cb13095e2ab24e1caad05022c824dfc24524c926f6298911e8aeb12e420880811e4e1dbc56845558ada2092272ca5f151e299a122c245040613942aa824503f2080458144e589ca276c2aa824503f22a9a272c4e50aab09144de85cb0aaa15d41028ab08aeb080c1224555848a08144de85cb0bca17dc2aa824503ee0ab415090c703ce173471382ab0be61a5c2f68a9b1696076c2ba89ef087627c435589e0937b09144de858d0102080c1008aad067e35124dec24512a7081459a494b843a0824554478d884e14a40be8ea684cf2bc44b28b2e848b09142fb85e50f1a2cec040858d137a2a7c4a982670aaa252a4dec78d16763fb404049538f1a2cec04082450b62254c5598ebd05020cfc5a18b29163e197c1e091ce92a748bc57a478d848a179415085cb0b9a389c3c689530bda17dc2f2855507b615d24a9c2450bda1e348688b2904ce431c93e8ab28f1b09142e682a10bca389c2e585ed0bee1e3462a89530aaa15d24a9c2ad0542079a3c6ca9f05420ab40f381db048a17345a782a10bca389c15585f30d2e172c3c68269137e271435589c28f1b2d3c15585f30d2e0abc15682a10f1a255432b91b2848b4b141558245055a254c4e38b29258a13942e382a10bca389c2f68b13055a2a7c0f481dd079626f421d89d2937b15d42cf89bc93a72c4c96284e5153e077415082ad03d2171c5a785e51c4e0aac2f986970bda17dc2ac8a2713c227bc2d08a6c938f091481082ad055608fa4aac9d30fd61a9c35c86bf14f513965a38b130b62075c2724953847e43224a7c3d50e71091658982ad0556091496285f30bca0a8415785ed22de271c3c685c70d2e389c5a789ff0876253c4a986ab12a9271e55d82ad055609142c685e50bee15540eb916f138d27fe5008a0313fe167c5164a038ae2280c2cf8a30940328042cf8a2e95770ab415081e2850709f41418abaa58b2cec040858d0ba54b0e385874b1b990ece23583b2a3af0f348eb5279883249e24b3c95f05ee259a8f1c71922a2144422991e30b2d4b061a980d10e5d45b62e5916d1b8d4afe5d08b59026a2df295ec39d07d213c423552bb8caa3aca4a1c6a112852f9e1018be6a573080c61552b7884e215a92bc12b17e93c3e0ff8dfc9dcb07e469440a5898e130c0524e3583fa37f2711c1650e810ae62028e34838f0ae477240398072071a676c1db16b12fce676812f02562fca676cc33024e334a5f3c1f91811071e15882b9038d2f8e1f483fb0b59071e03181c70119215e01c808a903f0f3c07b42e5869e0b921abc4fd06ae440200ec857103e00725d5cd1903fe35324dace5906a125de35b86a513691fe63fc8350877304944bb83b896bf2e4c5af812d17552a1e68c813902622fd2540c3e707d6143a53fcd4f1a9614646a249eb840e3c3a374c1010a0327ac28086e9026a33b2280c9eb17cd0fb61f6925681e3140407846e78c4e18a43734a7d8b3a154a536c6ab0d6e2a1a4f5c9eb14da2f8c0988bec94db04a471149eb82661ba22bec6a113d115d6536857d0ae215d44f7457d93d615f453f49ed93da2a0453e8a7e9d4b136c26c88da92ef136c26c897698070d64176497d8072300a26bc039047202221dcc93312fa135c4c141c389220ee423f41bf838606fa6dac41b1d4a3da46da80689d9b3b3476e4db58e2a1c343888dad1b694ad672f85089ef312dc28a8f869e5f3cbc72b4e8b80ba3cb47458f78a567042401a83d920c54ac632c8eb0a55f19cc07a5245878a4912956cf55205d4aae2109022a553076c1e88fd082b3131c0ac52a78842371a952c4150f1e37a46d6879b0f5e3f3c83e84fb085d06fe0df801ca547192c34a500f88121304339900f09e2114c0928e4a887b171c21e4f8788b23e1a8b9c1c1048941a62d7840d044a01dc00284211b8e063c0454ee18256432a0f0c1091e3e07840ef8ee102fe05e48b991eb0ff53b8678f810923fe0694770838300ae41a43fd52a18d260d9c287529f83ae076c5d0529d8b0207d42ca51bb9bee09ca53ec56f13dd05661cd815893db46ec4f6857314f946ee2bc856d13d5056620e840080f3056403c47f588361fd2776c0291dd907d60fa87da89cb13943a991baa537101c83b4fa78cd2166433c8fa6a53311947d7529787a2392a94ac51508264a4e1e79291a16a423a6edc0231bb54a3e70684b2a51b04ec0cf528b82a204042bd80f50a7227540cf8331059a42161ae8398802300b40084a218a5e133451043c983b60f22838c029079e10543c787991bd236b438787af00fe4214838816301c6144c0cf520b82e23056084920a8df31be460a528987860e8a7dbc4631f6d49e60168f2680f310341138078a27b04c47a6cf6108b23d32851d02f025e428a839c28720e537d60ed84e48ed3142c28684cb21f10dfe12c913c84c30704130437b86fe))) (q (q (ReplayFast.packedGroup 6 0x12cc22790a11d5e10fc501846b07d2101c23f80a7004238fc27b817521d2141c0df8edb1cfe0e54375814f054208cc2a7863914121ffc4a6862106a20d544fe47ff8ffa1ffc39887cb01d2147c4cd4a2f81be150c1ed8445048a042402e86370966113c85082b9140611fc0f085d09407454c777846a93f7150c46282b105560ad415981a51baa0d7c4e489fb0bc6113c93049fb88fe428428749c989563974258472986b20d8c39449c58c5a47aa4dfc2b703c523161f990ae8b4b00942d288c5095e0b4465048c5804a04942578ca1118a33ba2d2c5a51ee519ee2a192a68b4b172c1df911c86cf07041b34127879a16fc8bf40c182fa0682024c41520710096012812700922e62052c21d177501264ff8039024e04cc0248d45014a33840608d01137e085c2db87190e2a14446f489e0818300e40248127024a27fc0998d45014a19f492384530a72102427883fd07e62bcc578867b13922714679803507b2433c72a85611eb216942ea90b701821baa4e2c3c31b51030665e84c522e242041c786770a7e40447ad81a101820d0a4dfcce11d423402052c133007201246a2914f13fd0126024812713fe04cc0928249229e337420a89bf1a9e0f344e24049814a1e240938049014a00e40278c5713f3170c1e689f1882a3e024f7c41514dd27861d4924b0b2d277e34e86ea814b012401c812719ce2bdc4f7404993fe049c09981250092029468c4049814a01222a5c45322a102961e689f080930f342e1804913f6352a024cf9113be2e0c6284039804a049c09a80a700ce049401c8501172604241ed854300ba069c22281cf06da0e2c2d88ce3041e27e201cc025024e04945cc84030a7a04241ed8c150a9641dc762805d034e11141f9835d2492443c7794025824e04cc053812513fe01244f08cf1004a00e462b8fad095e313a01cc53d228e4aac01c80a481b33d3c07d915c814b280c2e88eb5240d00e695582450a7a10841c58e8d03460364085817b038e3c22012c53d0cfa49241f98dc7240e114c0128c4f041e28c2012c53d0cfa481c92483f307f201040339147093a067c0d381770712029457e81772556091473980250071278602489ff15da049c09980a7024a31146a2853913c219f49038453145e2724518c3d11b5128be29c8a2d8cfa481c11191a701823a324f0cd01095e013a024c9ff15da049c09980a7024a01246a289e119c228b46808ea10e32144451792472102195c68285bb1bf528be2298f4a945b00a48b88cff083644a24f0c53915e62bc403d838b095e3404204867d044645c433d9207234e178414a80c113c119ee8d6867b08ba19aa024c9ff024e28b401482031b5202bc0244a2d945a0f1467c4a2d877e10747574a279d0e3f02501c67d0cee1742500c4af1a9927fe09a81271a1127ee2098f8093e345c433e84090a72481c278845307fa36a40e185b114de104c1078ce493df48dc62749e19cda06824efc7910e26102429484c115cd274e16c82db096127261078ce0938b16fc72949c38b0208142c849a78786474a2c7c6630cda3aca270c7951b9e1e5c28881370cbe13841f1858e9343185c14947778c8a3a8a3a3c9a105d6269a0e1d0eb03ee374a06dc0db038505ae1a78e5b02d61d1c3bb49c18692406a4dfc1091931180e260860289bb116479884dc932f108474a92ab1e6625e6002825d0119252e266811c876300ac1d8804a8f3b19643ce92b083c314bc0f0476184223462368c6730ec249b2267cf7102e204ec1f984ce8d2f1b4434b42e58c7e0b923eeca7120dd044e83781650976025c089871e8faf0f043c78de920961ebc28990268993107c26484008f6b149c807478b846e2ea23c4c3cd0fad190632f91ce8c03160410489fa8bef146c84845e58cbe0ed2078c60101e21ed431845758d8a15d22bbc2d71c4d15d61638789143d0cfe27c8641067e11ca1b3c367238915ae305833d0b463b242a9447186761e2a224c72d1bf211c4224846a8897034c077433f8f4e1ffa196c61121e50b4e08c82ea855f1844169829481db034c22580b108e2382c07642a1865a3f520afc15f21150a0620a8be083db0cdc34141e7850207b459a8081055e2ab45898225081a099c12285f70bca0ab4150855903ce46f42f689ed04ea1b7471342af9fd215aa0f6c56b048a150c22283bf03da3dcc55941ed96260a0413382450bee179415682ab05420abc13e90e1080e0cfc2ac81e7088615d40f6908d1a9915d61128f528ad7099c54f428184ce2a7c13385750fba438420382ad0542079c2fb85e50b1a156c12291270ad60a044f6849b094e09f457281db1392277c05889968503091414085768fbb1f7458984af0bca16342fb855304ce2a445898245055a0a840f3916b03b6252c4e047dd83ee099c58984af25522a422bac7dd0aea3514589833f138915d63ee821b04ce2a5c1e8857492a708242ba47dd962612bc5598b13067e099c2fc8fed152917e610283cd0aeb16041d291e71b8a1e5c18190b0850309142f282a11bc2389a133c267010226fc59d426784ce091414083db24850a061338abf0502271c4e24281962612bc028801f05022a4c19f8e950aea2af44e18af115aa49e459745758bca17e423585f70b1a156c5898051236a15d45698aef162e44f459245758fba2adc56d8ac9005a15d23eec2ad0556) (ReplayFast.packedGroup 6 0x2f2c5528aa3026a04bc5c68b9b08ce0ba4759469788a64a5c34b8e4a8c131c043048d4e8e03114c092929700122f5a34bc0090736477a346cf4d1a9d191e30985528c13200c00ac2f507f20fc400c839b026604b409c80150c12191c08e81630d1a358401684190d2e34e425780b51b091a5e1098e4100d51a3600c83f9026604b409c8647024246441f4800b249214f432484ed0c2a3acc8fb8aea8c8f002c00c8d0b23ee329200ac139025a0fe41f4801500260fc481e8b011a162bfc9248eaf204614f41df8fa709da344c22984af206234e2304c3f907d200646448c4d18b614f477f87368c0f08148d945f597f62fac0958c248ad3147439a80e88ac314ac95345519bd21ebc813454f82ea191a271c51b09c5151e29c84ea8a0f10142e3854715f51336209918c87a716fc69c43b187a60ec43df44bf9a9e084c69c43678b421b6434242d985b20d9a258c6430c161b24340429d89f239646fc9101053a41b2246c9ff24ae302223ac0b1057111ce324868688db18342a94185899a109c0c2445f81a20d2c397444f8bfe1adc3184449857e02b430383190e01111e36e857687ef034c34643d78b463a6a1bcc4e90a9d0d5608c836305410d4619c8290867f00847454337898213c2036d07b00d90cbe3078576853f189414f87a708e50ca60ee8a0e85a7327c0128bfc82d7043c0b54091897e024215cc2bf05110ac626d8c9e852702cc05788348467188c119423d8d2e177c2bb4233837a4b020ffc2cd065e0e620dfc5ef202105160a28e0e82e726d43e34033a192070489d400982e604242a183db138a01740048569088a09140df89fb1db6418c0d2826b03fe00cc6fe8e35183e0f0c8e841ff82120f6c02e8543001215a422281a504d606fc4fd81e3056e067c20282b90b8e1a3c4e4839908fe0ccc19b85e30bea15648bb403382120f6c02e8543001215a422281a504d6271412281bf13f63b6c831803282e704242a183db138a01740048569088a09140df89fb1db6418c0d2826b0b1a3c3c0b941bf8a860f6c222810900ba00240d2826b0ad20de20b9c543021200241ed844500ba06941358569048a27144fd8edb20c61634019c557243500262a183db088a0914462810900ba271494281730956274c25889c908a6183c36c86e30b8e48e40d38125047a26fc00481e3056200cc0c49063027e3c3c0df8f21182d00261ed810900ba150c0b9844513920f5c0f585c7088e00240ff82330aae15420ffc1090a860f6c02e844502e623140ff823d883e4ad20ffc54307b61114084805d02e627242e383d709621b8c0d3812502a6055c09f814f047a48e4255845302c607fc03787151bd20e8c1e18354847b0ca460f42338a860f6c222810900ba05cc1eb89c903d648e42e384b10dc61b64255860f1cbe274c1228447118a27140208d4d037e1ca40bf86550bf6117422f8553052608cc4af8a5b05ee0af45278a53149a267c22583ad01a61122119c233047a0bf451f423d946e28d45198a39133a28f451d83ad01a60cfa119c303061e292c5248a4709f236220dfc1a71db63804831823305a6281a0b9c1630a860f6c222810901be05cc2f185e121423abc21f82b9080e0d440df822d047a11fc0ba85070ba218cc259861d0c2a119c375818d071e28246a685010e8e26b418189a4847b04241ed805d02e6178411e43518a860f6c2228245021201740f0823d08fd06fe2a183db0212271402e8445048a05cc2f180df21420ae42f08e3b037e0d4423f85070ba218cc87e435181be150c1ed8445048a042402e928521a23f1c6cc910f05aa04fc0d341bf82e604241ed805d0bc206fc11ecd9321a106fe2a180df02e6178c85082b907b604242228557087e101c1168f0f1d5e11fc0ba85d10c6612cc233850102c226aa0b9c54307b611142d88109250a28bc2e39239037e18d436c86e3034e049411e83f702e6113c68b83511cde01ba227c10907b601741bcd0d11b2615840f143519a9a019c08481a7024a037c236847f0be240741178d17140a01bc19687111c7e1e6c01383791ad105ce1fb854307b6111451785c701be48e40df8635090a1b64371823d118a0d440b9822b218e30e21a8c4030f4905ce08483db1e5a05cc01090a7019505ce0848543034e0f6c222824500ba113c0b9813d1b3208bc50490d11842155c1a8444f8a860f6c22285b1250a0584863848d080e07dc21f840f089e34242c08f171945113e227858108ea356c6378d1d0976494223acf011d25113e22784b90ede3f4c68c823718d5113e1e191d31a610fde11e81090a8628bc1ed8445037e1b8c0d386352472037c02e9285027e38a40c4435586aa33da1bcd06707860eba1aacd631df632fa1a8c3c3143507fe0848543034e04940b18351184207fc194cc2f17fe0ca45f741ff83fe30245fa832917c90d4610581fd195e34bc673912b1a410ca61e190ca847b04242a18a2f07b611140df86e3034e1b3c36c84850c6a48e42e3869f048a111c462800900ba2714215804109ee107c86d8fc71de205d4874847503d63b6c2ab8e3f0aa20a540b085fb05ea18e432a83290f7218244a6823d0a3e1f243e387311cb2188414c829d069a03bc4cc423d9336282c50a8a1d01620de20dfc3db145e48e42a184450b8e1a7c06f8245118a042402e8f2d138a08f41fb842b0082)) (q (ReplayFast.packedGroup 6 0x65a076c0150d46016c058849703760e6c450848b0942129447488d31086240c15f90e70f0e21cc4858045808a0eb407641bb91c61a8c46f40b181621a8c35288f28163244c35788fa80b718644838619048a02b434580150d4a23c424b8197094a186444f84a1092e002c00c80cb092e237442080b1057e234424588e700b61efc1d683d101d9016e00580130736073c02d8e08832f189c1fd83f90016006425286111d6619541918199018e0cb2056c0570c3222ea02bc01500ae1a2c353886d0c32241a02bc829002a1afc46380ad00ae231c30c84a1110e2424245836921f2284c34d85df0c9e13dc252863711a2217c1a588711202210447388ad058606ec06983ad04f20a7a02bc8c700ae065c50986191211065e00a86bf0159015e46380150d7e015c056c61911e1015e463839f0736186424b80571c1a159c25288dd112a217c480889f10820d2431181bd04ee0af471e80d10ecd015e0568057118e1864706876f10e102b646380150d7a0e7c1ce8727112e2184245834911d2189448190e70c1a21cc2528e03058606e41258843115e09e417e845f06e9015e05688c70036002c009801900ae213400e859f08d9015e46384a10016004c0cb8057073620542a18bae84670b141cf839b08be08cc0dc88230ace201a056c0ad024a002c00c828905ca383488542e58512029c18a80150d720e7c1ce886910da119c24c84811c06211447588b1058a034c075872d0eea0b9443588628513049400580191c2502b609280150d7e1ae435e836d07f20fa41cd80ad05121c04434886d0a0a0fdc27988e109b6181445e8ad919762b7439a83c30abe1cc421d8cc50912104425e88eb1fde18f422d43f7802a1ae443485390c3a1204451849911d62114069844885131dac0568e0d024a247c1cd83f709420a241e183d1079a2fa45c08fa919710fde70681251222247c18a80150d7e0db47528cb507ee0d0a3b5c0ad1c1a0494488891f062a005435f836d0736219c65d8cb506860f0c14484a107ef00541cf839d10ee380c30688f085130c5400a86bf119e226446584a5057a0a24245883b0ed6233438183f690cf04941cd8ea509b604bc47284a10a0a232c1e18c9a815b02b470688c68c3b0e7430e846a815b049400a86bf015a247c14984a5113a02cc46d40ad8d720db443488a3015a02cc433849911c10a4e149889b015a20f248fc4970c1d246688580cc92230fe41f484f1092e13ca282c3f900320484282811c90db21b435c86ad123d190e3148643048a3aca486c85b0166217246ac39f22b5231e00a86b9104d11b61cf846c8c1f0fe430792bc8edb0fa400580748a0b14143b648bf87d20fc491684a1088122f61cf839b0ac522d633588229117140440144bf9c2212fa443c39f0736365243bc877123e1acc47d48778d7e1a9c47f486f9b2e0d0a434c86912321b1447d486d923a1a9c48c486b802a21a435c86a714262472434c6b90d7e23da433c8450d7220e23ffc2a51bcd1efe1cf839b1202159c43847a78c52190c75947a59236209a3b7c1a9113d1d1e41486a1104d19ae33588068c330e7c30c4737894e015236bc52f0dad1cd639a890e8ae7222c443857310cd1cd648686b911791cc645a88d50d72235a380c7011226244435c88be8e5f0fe400c818b24e91ca608080ca8e4f1c9c35886bd123d1c9e48a86a712251c0638088c70d6a230a380c6c30d7a246234bc2e31a0d1a362b388228cd715cc41346198c1a1562304c61d052d159617c82f710ed00e62bc8826802b00e469c83e9001600543048e951be601cc860813d1a9e159466d4609987a00547b945a5878644f200ac01507362f0c00580131e8d0ba61cd84be807300541cd803905d212fe5d791a885d300541f4839b05d230b46ac8ebd159a3e845a083c31aea341409281530d1a3332174c00b002638440e783cd23f100e600a839b130e485c6ac4015802a150c1f483f1250610fa00ac3e907e2150c21f83bf0016005469c8dc7187a49ec74a81d31a9e155c01c4015987a0fa41f88543088610fc12485d1077e0054004800b21c249ec74a8da303a616846a781e505d20774436886f10ea13546c340158a8600541f4839f00160fc425f8d391b8e10fc30c83bf187a49ec74a81d31a9e00e601c85659a2a44f46c344bf802a30f4124800907d2002c1ce83f121c2415c93d8e951b46074c21f844308d623f46a783bf093a177c30e872703ca0ba40ee886910ea0c0c43542e9971a2e6c89e8bca83a7054c82b40398016438474a8cd319b21a148ca8906802b114c0e98019001647dc01c8d4f002a00241cd82e9097e4a5c0378bb90e2a37a49444015824a0052174c54307e2371c2578d8e80730fe41cf839d02ae492433e80391a72079c2578b4d0cd500e61fc8157249219f4004839f073a0e6c01c866b165a2a945a683c51b6500e60ab80090aca2a8c5748039252d074e304806708a600241fc801307e200641cd8697024a1c040e98d61078a0e8c3c78dad05d22fcc685811d207a058c7e78c8885d30e6c6b0854302023db492e8d3883a704941cd8135025e074c67d85a51eda34e20e9c45307f60fe41f4801307e200641cd9191023a40f4174816303a6330c62683c51f9e39441d141d3803244fc1cd84671d662cb45a28ac70056105c0e9807e8e0304941fd83e907e2) (ReplayFast.packedGroup 6 0x2c1ce8019031a01cc27881191d2217ec7cb888a823300741c7818d039a0e1c21580df045e05ac75b8bab1a9621fc08c883081bf0e741cd80df08fd04861fc80190246063409040eb803a01141c7838705da09e40ff801d008a0b5407586d507d20fc421f85c7073e0e6c1ce85df0aa6098414e81e911cd0a761fc83f102ea143a130c01d008a0e1c1c7855c83d311fc15b8e3081d700740ff85c7008a1b8c0e6838704f23adc07541cd873e17f42ff8553120903ae00e81ff008a1b5421586e301d6062608c884909f220fa08cc189003a1a7c08c87e50fda39643e581cd11fe224c31d902a839b007434f84f909f6148443284d9031a21620c4c91d09f223da075c3f10026023400e80450daa1b8c0ff842b0d3e09e4069c82701a6212414e883e81a7034c0758119859618c2075c7e50fda39646fc87cb08de147c2ec88ff2056224a022c01d03fe10ac1cf824504f20e7400981a502321bac314836b008a13dc7fc869102ea45cc2fd85fd05e6007434f81e9039a209c31887ed0f96147c40e404584f207fc215801d02321bac0d280451032171c1cf8f5b2022177c31c8553031207a40e680eb0bfe24120e6c2cb058a230a075c1e9003a1a7c0758631104d03ae06981a5008a007434f827900160e743f387ed0f461c0c3e580eb014e12b423584d31d2a07342908661045e22e4189888283d320e4422883710660bf44e0418983822cf208cc1ff003a091413c83fb07f20e7c1ce86270d9e046432a8e76823306940d3836302320bcc16d83e907e210fc1fc83db091e07a428482b7031107fe00e869f0036002c0098019053e1a2c13082b10a8a1bac24d848f1036205c40c84f903fd062600983f11c0a06240e0808c83ff13540ff87c70a390ac61cd80af1029098600e839f0736159c37182b3003a1b9437182d5053e18ec34f839b048a006c005801300320f7415a8041104e206c40082cb089e1f943f68e590e06064c8158805101a09842258818853b007434f839f053a1ff43f482c1106a210430d8558853b18ec00e869f032620bc815829d10650a7e00e829f05610ad61cd805307b90ac6158882b003a0e6c36786d31c5e0ad41ee80530082006c00580130032209c409881b101a200416389c1089e0bd418787ed101e1c0c167828f014e03a215ac01d0d9e0e7c1cd85670567208c40a8571104d0ac613c83f1002602340e08b3d10550a7e36a882a853b07048544045808a0e741cd80df08fe14b48e0427987360e7c13c8567104620a400e8289104a15b441382938c322082144c5c90aae208213cc829003a09e4413805905d2173445f40598016004c02c42798c5e0e7c1cd85631169016639b8058835306a44078fd91041092e2a0922c819b130c066424387fa3ef211ec283207d07fe352829c8067014401941bd82ae2c3a0dbc39d099106d611190ec8337149c301419780a22eb20cac4050879031e35880c683271a941ab4191884240f208ec4031bbd043e305844681db0d7c121401d8cae0072054c74d015103861f9875e81a308141f240cd8be2245a063c5b114c502be1e6920c815b04048f7405b841a06d202bc9651dcd007600e804580ae204a00ec0ad07f20fa400e8497033213cc02d8045015e17cc36b4045808a20aa057c38105ea066400c849703360fe40c9811d05ae189c009848b01c20aec0db8e1d1022383400c800b018e0fe408e80cd10b620d4427889b021e02bc15840cd84f2006400580c707d201cc1fc811d01da0a4c0c884db107a217446c82bf01a20ae41a780cc83230b4c087880481db09e4429884b105a21541a782bf01a211d4066c6250ecd016e0cc80190016066c06383e900e60fe40c9811d0a2614040cb401d815a01141fc839d07e20e6c00e82b305560d7c1ae835900b60e0447f88b310ca143c308847f114e23bc1819276803b033405682d70732002c00c8195037a0ccc0ff891906660334005801d1ce2074c2eb401d866602b43078019064a0fe40908619039a033400d800b002603b400e81f70b620fa41f8839b09b20b4c11e843f049600941498c25183606441e0890d021e22aa125ccbb17da3f8c662423d8736129c1498cbb1f8632aa0e6c3f907d2390a0dec0ad019a1db430c8be303771ee44424195815a00542bb860d11e21aec48140cd802a01140668195070608f40564195922a1aec47f40cd8492079c1c58383015a0b5c313804507f20fa400d800b0026006430c826904c609ac5f1876d214e03340ca818d037622f46cd81cd02460aec0708485019613ac0b041bb9122229c18b9168832b0fe41f4800b003213c478181951b36224442c831b22d106561fc8019024205ac0dd40cd815a18641c58269214e1db45f183830322065405683f907d2002c00c811d033e13c42ae849f02d603340ddd1690a0221320b5c16b109a0c2443d416b86360c1c42840ad80ae204c00a88270d6e011400d800b0026006440d80150d6e065c09283f90032064c0cd811d100a20ac400816b015a20420b5c0d10c7e0c240b584f723c1065e0768199100503b600d800b0026006440d40b186b20b341918398815b0d7c70e4045802a01143a3405b87f60fe415a8359257501163458015015a016c05884970376065c07688a50736122c25084a511da235c42382bf120e439c3c38875008a243a0cbc49704fa))))) (q (q (q (ReplayFast.packedGroup 6 0xaba00dc01b07820f3c5d9401b81d6354a00cc1471ce1005600a83c507822efa00acbb5079e3552009c38f0de1002e149801d0016184c410400b8242002c0098015003a0e7c00c86ad14fa241200cc00b048a043c00e400b802600540058039003a204c41280190d86209c30587a7055614bc80b40198026005401c8813104a1ac441540138032004c005801d0dbe155200cc00b003a1b6c4134013917a208a005c0391026014c00e801b0016004c00c881b008a005433980bc808b00740f486c5008902f6029801d01a613a440b839f073a00543378665017a203c15e80c305ee204413f83551c0617ec402882b0c5a189c40c80f1104d030e00e80530cca19bc33b80c281a7014c00e83f907d2200c2768615045e005433b86650ce602f4407830d018705ac6a6824503ce48b441285bd1a8902f600e80530cca19bc33b839f073a09f42fd82a9134202f423280bf8c4e1f7a05ec3f907d202f446440759ec211642704053803a002c1f480bf00ea01cc19e803907f2006c1ce801307e200641cd88131036034c06d85a106ce092c413869f0d96187c061880f00a609dc160864906aa0cac3f28379100a143c4068df9102e444c1198819100212443e240c3817e034c06d801d07d2002c039807504961b2c415803910260cf41b388270d3e168400d80190026206c30b80bd01861a1c40088170c72093c88840db803600640058013103600e440983e900ea01cc00e922d104a1b1c00a923f01b6203c05e835100aa0ba206dc039102620943638015003a002c1f4807500e60cf406f80db0c16046206fc01d00160fa403a8073067a037c17b81231a89046601c8813003a0e7c1ce81e71a3217ec17b86491021034e01c8813003a002c1f480bf00ea01cc19e82490b5e046485386850962182c407869f105611cc343834d102218e406940bf807200741cf839d017e092440981190c4e182c11780150d9220ac0f3834d0bf6199c31c86491022034c852880e8233006c00c800b0026206c01c88130492007441386c5002a036c407827d0c2e1e9c14486ee81b700e44098827058e1b1400e82c10fde1c141be8347100a20441aa8803061a0dea069c34706ee1e1205fc039102600e40c48015017e48fc9168119003a034c19e80db1a32351441281238b7a3534040858e81b7046406980db003a0cf4408864907ae208206fc01d10222094195824d1019036e01c8189002a02fc91f801d05ee036c2c7827d101d036e17b880f11aa2082069c0390312005405f923f003a0e7c1ce81ff03ce199c2c780d30c2e11cc0e640d3817e07fc1ce80390312005491f801d073e079c3338d190b1e159406d860b08da11cc069887a81b707fc1ce8039002a48fc00e839f03ce199c68c86ef0f4e184c44280d38616227a05fc189002a046400e839f07361b64365812101a6159c06f8039003a0fe41ce801307e2014c1aa81a50a1e02fc06d88271056201440b81231031014e00d800b0026006440d882710562044029880f0ff20b0206fc01d06760a42069c2610312007408c80d30676007430b8015048a380413c82a90b1e06ea069c18904c2005400e86d9048a037c06986130cda06ea091c2c701e1037e00a839f073a19d433387b90c5615ca069c1190312098406981a90016005400e86cb0db2004c1cd8161053a037c23985c7097d037e08c816107f20064397812301be12b20d4c00b00321ca2069c015003a1b6401c861501a602fc0a782df035109e61cf8a7c8353202c0d4880684c3007408c833d11f1030e06180d2849f0d343f28e5900a618820c4c039049e204c0c4881c849f0074305822e84970cf447e422f83d220720ffc80b049e20920e6cd1910160be44084119807204640d341218072204a08cc121003a0fe400d800b00260064401881b039a07a400a8675023209140f39191104a48b459a8ae10b7a17d40128ad48233006c00c800b0026206c0e681e9002a00e440982f5003a0e7c1ce86670f4e189c4158827069a15d440b81010c3a04620f4c0391026007436386b3104a190c41541cd8072204c00e86710c1600540c4c6c5104d048600e83f900323e94090416b803600640058013103600741fc839f073a0fc43d385fb10563a440298d4a82431ba4401411980160e7400c8e2508d5043e3d3882a817f02fc30a80d281d70f145de40d3873a13a423540458c16209a01cc01d01da00e400a801d1056034c41286a90089034e00e839f1042184c53e4045821e209a01cc045003a1b8436e80391049014e08c80ea808b007440380ed00a620ac4118045104a048436e80d28243007400a86a90f49011600e826b0dc201144104059840e3462022c59d0ba10076022800b0026384402c839f073620a400e82e90b8e158c41180450cd611b4410411989ee13e406f881880b3209408c8059104d04660228579100d03ae27e880480b320a4022801d049601641744045808a0e7c1cd88210c322094413856d0d19034e2b6882680a70e7c1cd8566808b20a400e81ff0a820fa40ff83f1087e09e4022805303c9011613c81ff07d20fc421f804505aa0fe400e86d501d6143c08c83870026022c8b985c70dc6034c2ab88e681a7073400e842b0d3e06240694119873a0e6c0f440eb84f2011400e838f01d6048436a83fb07f2195437183e903fe0fc42e3839f048a) (q (ReplayFast.packedGroup 6 0xfa632e87bb07cb146c2df842c87af44f468c43c98f9a331218bc2e3040208f404b8316878f131c79b43b1826e0dcc32e8eb104fb1e0413e438389760e0a1d6c40925310e7e0988bfa873b058c17091ae80b7370c02d439b804a04b464e432d8a960cb21ccc53901ea15ec08084650ce64a3a1c1c2e3141902a60b880de808f07543f191210e4202a4023437d804a139a1bdc1391dad0de60a98f9e86ef49ac7d9437587ba26a21b3cca907863da21abc16301bd00b60eb802d08321f8c1ab871e86bf075c49e435d83ae34621accc1923a10d5e3a581ae86ab076c0eb8b9e86a311641e190491ec10d3e2df8d8e869b2dfc09c8b8486972e640978b5e869304bc5cc434783fa2e9216cc1a305b2069a19ec1391a310ce67b48c3e865b10248a240cfa0961c246de405f819e49f402f8b65067249f402f8ebb0f860cb419e878f0b7e144c6d68bf718790ce693e805f06720cf2196c5511d75035e93e805f16ca1f0c2df832d005a0f1c2088ebb0f1e37a49528dad0f361ebc7e7907d085e035c28e87c90f6e11bc22686f2865b49f402f832d067b49f402f87c30677170c607433996ca0cb60288be085ab1024232905d05a90c8e2a28ff2859715147714105820a0e3c0a788f480b307f402c42bd857a321a163c6910cc6489a144c097025202e2117c24903d3079c70f410382063b6a08fc223209d03ae29c897080ff39948004049841e171428d804880bf01fc0758b190782017a03fc3c700be3a0c8e38c6501d6017c0f490150292131c65e8d3900fe34d40a484c7197a102c2948cf5244a45c40ba8669023e0d94601850d090e068203fc07b01d6017c263840b00c210ac1d584f70a3210a4125857f204e00b420887ad0f5636b43cd807f09fe41f20f4c0eb1d7a07a48e38f77174907a637a82c6828f013c64240eb878e017c0f4822f05960a2482a8051028e32146348f6f043603aa144c22f03d2017c74180cf16e508be16581e900be08bc741813d06463e7c0a385570ee624b41448c488647017c09e8f9f1d0608bc1968b7718923d843cc8de90e1e1ebc8a490272002038c289851b06450cb602f813d1d0644cc3e187991bd216e438787af204e4004289832301c6425c5bc4323833e069c0ba8397191d0b2e0f4805f1d0610446e48c64843f335c82a8b8a83d3017c117813d03d23e7c2ab8773043e360c66b8bd3125a051c144c1371a99087e2ab842b0756010414441e98ee63ddc02f822f202a2e9c566854d07ce0fac6578d2f1ec24a943eb8d32831311640c4405f8ee60b2c191821f03d208bc7ff8ca103b6017c38590530e96353414382cf840206aa165c21f0596339c19189db059e3462191c21f059607a4162cebd02aa2e3c7cf8b96843f087c0f4842b07563af4148c58d05210abe29c80d8843f07a41d581551d7a10ac1ee8323043e0cb4195421f83d23af4165842b0672346419d82c502aa08bc7f3821f0b6216fc8138d390a2619dc1c786ed0de20abc43742c593b60b1219dc2cb06723464191809703d23af4165833b07922e9219dc1e91d7a0b2c8b883a50f1e1e646f492a50f361c3c3d783b117450ce6191842b03d23af41d583dd02aa0cb6094892886470b2c0f4822f06460cb4167c201059d0cb616581e90656346411789db195d0cae8298fff1a990c960278c6286473af45be8fff17110b2e0f4842b1d7a0eac1ee824905950c6e094892e862f1bec1f190c283f300b40fc83e304790c560cb8b6c862703ec086430d8b6a34da0f4c77303d106a632f8215035108f6094809705c61bdc39d8ed083d3033c0f4823d179241546c1423d83d2020411e8f610f1e37a46d687af204e4004289851b060e0c3470f8b9920aa042462b8d1324523c4a186cb9520aa3432183d13d1dc20e5c1c58d4e847b07a4117823d05e3415466b423d845e2e2a0f4d1c7047a33a417881e9227a3b8428d8d19071e34e2178c22f19610ba682f900085cb07dc52842dfa00a102c2bd80f506720b5694c92211cda4412169c13d1f1508be1e3822e859f00ac9618dca859707940eb8938847b10446e48d30845f0b2c167822f05a605343b9810508562bdc56087c3047a16fc0d3854519250b4e11782cb059e10442158af71b9242cc631422f859605348a681f7045d0b3e165840d16810b2e49d842b07560a42163c4111b9242cc5d242c5809e2daa161c95317590afe4a98c6a857b01445e441f983f21fca15cc9531a950ad633986e71a810ace2c3827685631a9c4c6429fa00613aa14ec6791f6d0a4e166828e806311ec01841f983f208dc6d341478442051c8a642918aae0a261ee897284ff001c7ed427d841a0a1c32e832084f7170c1e680f68017002c513427980161dda13bc00b1f0909860058e7c849f002c322424b80161002119d0bd142108be1e087c303ff0e947e8878f0ade13d2090c58104020482075c0eb0f5906a62de81a883d30f043de41cd88b20f3453741bb8e4640020d4c7d321e905ae171816a831304dc07c416b812e3a12091c65305e1048682c924e81571eb43d587af0f221c3405583a2822704a408941198402493a087c5370da103c62dc843481d71604730874b0eae165488d81b281bf04ec88b40db9b361bba069c27b0de5030e1e685f6817b013c6304053801634fc9438698808b0094037403984361d8200ed0a7029e) (ReplayFast.packedGroup 6 0x55c1078ccb047a482c022423d93b63ee4615419988e6020c4ed8c2b00ae083c6b984b703322f04830847b199506664ed8f7d1855015e04184731a5601445e081991a8a080411e8c2b024e0c440288bc1167e010c681853900ad08f6741893b1a06010c6654199810601445e089db033102ce1e78e6680870a1c10084bb047a0b8c0948ed10e7e010c39d4083866635e40418333016634ac63f841b065a3af44ed8bc11a8a00a40ea8373041a0942196cc7f083610346b989db1a8a0dcc10683b119962d045e0802903aa094212ac21304a9020e19980b31a5631fc615841b041e3dfc3888dad06ae0cb46a28f7f0e2236b438c86fd041e08dc4f581ef01060e74681432d846e3e641968d0286af3dfc3888dad0e321bf41078d730a3a12dc7c38ccb083608dc0f78f9901060b841ab8d02869b0f3c7294333816611cc69a92111919070e0e1845307d90cbe02f8eef1a4502ce059840d1ffe3e7c6f9813d065e35e46b9851d18fe340c7118cca865f02cc2068f9f027a37cc82a83791ffe11cc181cd4b05ab2f3c6c08cd51a1e0f3c89e40b3816630ac0598473186d09be29c82d4816702cc13780c71a8a086463f8f7717820c0c7d9813306230b44665430384320efc0578eef1e3e332c0e782b1850e3ce46cf81ac84df02cc06384731a9616fc10c83cd1f6648f409982d1188d031e204867d02ae088c8d28e62816702cc1378c2a816709bc1588d6f018e02cc6a2813904323ecc91583c3198e3bbc6a942ff8a2e0b5e32e84f4856309bc6b984fd01663512137c26f186e4564618426f818e1a7c059826f05610af628d844a8563111c646426f80821a7c1378447057909be28c805f096e3e1c27e8d431dde32da059c24903ce1a7c05941278a1e35ca063c0c704de2f02063c69f018e049a06bc2a50546091c13940b3816638841c580d7060509be1e881db1eee3f441018bdc83333fa461540d78716088c13780b2818f2f4428c851b1eee320a059c0c701660bfc8f084a7060902ce0cc8041018e189c1db8e0d0622129c158898b131a25742bb82d7065e0e0419986a50c1a042476d80c912f624bc4bf830f069a136c0598cc501ae32ea1a2cd7308b2332a188ce0d0b4e17bc3068e270aee0a8c1a091750689066606381e5097e0bfc8f0819909aa0c441aa929f07a6262c24b84db12f512fe0f283b7097e129c158898b092e24f44bd8333253e136c49744bf8b4e18342bb84a70561031e111838b0b4e17bc34a80c70c1a12fa254ca570952149c36286b31515149e2548a5714c21aac52e44a787a6129a290c207186d09be48d826f1c0d14766b985171af1125e4c5898d0d421a944c4849712fd143e6e88d788a0b355c6158f8318fd129e2e08d2a8917129c2ae8065049507460e8898a876f1a6c34a82a30bbe389a1a6c48b09420eda187c3e723e107464b4830f12b906660cc81d08697019c1a542c7a22a0d3215ac5c9058d0ab629b82b4838f0ab40e3429d88120a720cac54103290576232815c8a0309147d342b7840a4a720e3c2b7038d13fe36386af12dd13e6276813909f113f61038dd089f304c45fc44f582720ed2279c2131ba513b66088ceb025e34f2274cc111a7a3da4659433d980a0cf468e44e7944a28543538a2289cb139427344c9984634e40fe84c889cf34640fe8c1089cb07ec1038c04899335646118d67091234e225fc57721ce09d217fc2ff097e1af4361898e897f25ac35a896c85f70bec28b851b1a4d0c4649989310d6a24ba17dcd2d0a3234920e8c2fb03a10c164c4898d0d42262a17dc2fb131a1a944c542fb8d821abc4c841d183a2260a158c9690562262a17cc2f905f60c44182896085f7251c17d894885f3249449182f9124d0c0e26483030d861ac44c84309897e3512181c9890d5a263217fc98b13121ae44b442f785fe0bda180c303060228d41848a40860726cc4d88303135d13660cf9085034d13564a08943127d13363f5857d13c9119e499897712550c2e23380c885ff0c2c17f90868617255c1858960899325a44b586a912dd0ef601d83bd0e710bf64ac896705fa0c3c4ab439f873e3512240c481092a0eda25fc4bf184a04dc5f544bf827204cc66244bd831a09d21cfce7b073e3092254ca5714f229d43568a54818f297c27284a9018e1ad453244b187a24742256c12912490ef624183bc894f194c17640038156000a252c3bf01f112661e6917e80871d4476a804287c30f844e743e9826e410217bc945128e0bdc4a443e193ce1a9c4f441d984024aa20e8c97f0d6a26020b4c20300d6399c38c83e11e79059e25c813107d102ae0b285150f61000e1e780290a2a40043d887ad0f5e02ac0b381690f221c348328a8308aa07640e8800288f711ec8e84489882609ea242ceef17c911ee1df918080b7016c782407f80fe01a200cc01f003111d628b84b71f0d06be3a881ae88e70f3485a84cc888f111c862445f879a3da422f446d826a0fea22fcf8f187d116e5f3827a889f04b437c444d842609ea225c13922f5112609986f8888f0f3420a821924e6394a1e9c5c307a510f63c89078886b08a42d3442f879a41e47c78ed71bd2347409a812f0f5e329c66f90011ff6347a200cbdb242230121fdc517096e41021fcc109208d05e625d9074806305e401843f78bba3cd21e3c141078d0fc614382011b89))) (q (q (ReplayFast.packedGroup 6 0x151400b83d91dde09846c08cd504fb0f347b442618826049c13d8515042635220f5cd2b185615141ec810902f6102433980890732458c6a281eb04bf0f6481087391bc610d20f5c39b042601bc3888c7f1a0642646bc417b9dde35cc7ca8cca802f05ec00b805f099105ee11e817b002d078e68f8ca71a3a44c466f417b83c605ec084808900be10bc60241e382f619d42a2838f0de218d431986ed1eb604240448783020a0284092813f017e306402f8be9183630748988bf882f705ec2a284090ce6458c07a81e318322fc460b8c37180212ec09483a50f1e36ac75f41e38a8a1e0c1e686d082f705ec0c6c05f1a4505ee0bd818980be30820bdc78300be0074065836b02ef35940578cc10312350a065c01d09f202fe7928068803b113469e4017847a35fc0848017003a02262048545037a0e3c0ab84c52112496200ec0171a5635146158545081219cc8b180f502120e6c1098fb3077e00740178f21245e114c27584b307e646941bf808c803b0f0c06540178a8a042400b801d017e0e3c33a86f10dda18cc31a817b02ee02220bdcc19184a2fec7708bea82ef042405f8f5b014204940bd8109034a058c0bb90110be211fc23584ab077e06340fe83c8831b3da4665417b8e36032e636839d1aa502fe0b08d45033e058c06580bf1a36349467085a51951032e60c8c2517f644f45f540bf9a8a084c1e480bf1aa6097c65c40bf878648ca00ec0170a8a042400e838f027e19d413e86ed0c6618d47ad80a1852a0d0a00ec01706123514615801d0113346c1b38d24803b084c00e8d511f2a32e200ec3c3068a391a00bc54502120dac00e80171a4e309c6a98d6f19fe04bc1e1820f1f6500765578af316622c2437380bf138a04bc33a8453077e35141098e46802f04141b580210a8a04246a2839f05060ec459c8e37005e07ac04481a502f63d7400e849b002e17bc80882ef0dda15ac17b4089870e063475b8088802f0084031802f04c22ce42a28109034a05ec7ae801d0c6618d40f180cb002e07040508f2b011a17ec331830e850715140848283034e0e541c38edb1c7e0efc1bb8c2a87630e7c63f8c2b073b01a43888d911a050dae04f813b0042042482383951e0508f6016823d1a6d0d5e5d28d29161a2c440018324867f053407e833e84af054c1fc4013a1020d5c009423d847a476c12b435f8202053c0d343579caa0f9c1f981bc865318ac1dd429f8252025c83c8ec11cad09fe1e78edc84af00b46954253a3c601aa0d6d1631f4a001c74a41a1835a165a016c02d04a608f20a3c05f079a307c2e1827b0426095c537409b828241340d08e7904fd00b611e804f053e31f420d802d028e3af45df809b1a020594194409b809e0a7c016823d1afa051c75e8bbf02aa102c29f8c7d0836131c8039163037a026c0b1832987a20ca204dc6650a7e46bc04d8327093e0682199c3d1141d0cb605c877b063d051e7c98c2881b746e41d4409b9806036a016c29f005a051c6b8832d01362f1a196c41500be35749598f41185d0c8620991dc857b170c15e425388263722016c23d22b200b2093c5c3024d00b614f8253009e31f40168f77177d00b60278c7d1dca4acc0168d5484a70a7c614804f18fa3dfc38a8de91d1e2efc7c18d55006a083c7c783bf2456094a18dc68513150c4675483a885ab16dc4c58ec90c8e261215ec3cd12e90a7e2db91cc84fb1bbc7ae836b0341094638c8e7504a1094e71f8cc884a307f412940138a7e19dc009423d847a09444e38d32807300e4320425184a208f42e1829e84a308f402f827d057a094213ec23d05aa30d42e1827c85ab08f415ec5bd23990a7e0f2835e84fb013c1e689f11915002e23484610015095e22990811a9909469598d62835b1d4c0d641c58a6e071211ecd771a4e013c3c58c7a838708041018c168333081c34b4169881219f41119197234a0a7a093c3cd14d5031e8cf8b2a81674a8c34a864d0495020e204806b00d207dc09291a51d9d01160228d79010602cc022817100be1fdc6b240b381660114063812702d217146a58c371a1e24ec0aa831b19a905a602280b3018e34d47ff8c36824f276c61b40c7808a020c0638d4b1a1e27ac11a805f20423592063c0b3008a020c093805f02ae031c6b28f7f0e2a37a40b48057179d05a633e83cf03864192093c0b3018e011469a40b3808a35e404181691d06011461b8083008a05a40938d4b1b02146c32e81390166171415e83df076902ce28d8e831a6a01443e08521179e1e0c0594169808a35e402281691a96066411e8373186e3604687893b0a36197409884b919aa09f426f423d810601140b481991a9634d461b805112760b520cccd4b00ce3604687851b0cba14848d54169808a276c61b8127808a049c7bf87130f5a030c6c04127808a020c69a8d8100a2047c28d8bcf046a0f3c0b4405787b2434a022c08300ae11cc0228d4506e608340938c2b1d0624ec6818ccb097604a414382e31da21de418e41279a8a08341b982490d3e049c2048199178201ac38c8e75094e095a0cccd450332332c3d991811a060efc7bd419982663ce414387190e2a43c43bf8ed505c20c848ce86571a063bec04b816301723a7c22983f30a8d011623980570106011428e8198808b276c615820f1efa2f040228b392302073c1df8fd0808b276c6158f7d1782) (ReplayFast.packedGroup 6 0x105422d40a3814601c40bc80130b620a040e68bf082f301c405189f908bd028e0518013020a1752051c0711dde004c02f85b1031213941e6923d04ed01c6051807102f2013a093c1c1204101c603880a3003e10345a09103024e35120bdc6df21b1029600985d504ae0a0a038c0130baa028c00f85b12566095c6a2822b03f601c40a680a51ae2449463c40a580b6332490e864080bb3e44084801307b2408484987391dde01743e7902d08ee11f42ea86350bc215141d940a3985605ec03a408384a201aa036c5d30027020c03680131f8e011204dc37304a9020e041818d1a56020e0368013008a3e4404185c500be09044a8823718e9020e041806d002601147c8801f081a15348818b411a8a31fc6ab8d0303f2332a041cc2b00eb02bc7c7406d80da01d4041805f1a42004c7e384731a65020e4e3806c80eb01b400985c5239901b6009806d1a5201d475e8d250cb2020c85d81f70b02181c8f38595039e0efc3ea805d1bd203f47828ca8810701b469480130b6601d40368d2900263af46928659013501d60368d29002616cc0368d29180e082c0368d290146020c0098c071952029403a8d24814b16cc22c820b026a196478392190e2e0f8c92640a380da004c6038d29041616cc5428d251e1603d2041c06d002634a42d9801300da34a46a2865b014a301a036c06d0106085405190ba84a7144c0b18740842b01b475e80831ae2004c34f8d450cba170475e831a814707dc9598fc31aa9026e34f831a8107004c2dd91cc80eb055c29c825280db01b40278c7e80db004c03a8fc7010630a46bb8eef00da33246b885c10136340401291611f11026e10785391f8e35dc20d83d9021201ac38c87111cea36b46d2809a8107004c2dd912480eb01d46ee8c2a80eb30a47c18d5480db30a46bb84751991004e009806d00ea4acc0414013802614cc0368ebd00ea3e4495981091ffa095c051840d1682090410a83cd051b321c07bc0f718b1085610a85c320b503de625913d18d5028e0098f9100ea01b49598ebd014603dc1e682570a6604247fe805f18a631bc621913d18cd03de009806d1d7a028c03a853302123ff495980f7042b0f340a3c05f1a3a337c653913d1dc20e3c68c40f7a42201d2036c075002601b47e3808380be35b2036c07500be01b40098fc71a4501b60098fc700ea01b40098f9100be1002036c07500be01b40098f91051a0a540a385c301063da43da8c6e8107105402f81090a66085407b901902ea46fc10987ad09d21c4c3c8867301050a5602f8cc0851b004c7fd807500da3e440a382770b86085213bc05f18e9085620a90190f5a1c4c02f8cf9021e40bc6af4147879a01d2036c075002601b414a827700db01d4009806d042a017c7c88fc71ad6051c6ae406d80da01d4009821500be3f1c65f827d183d01b6036807500260a3414ac05f1f8e3482146c06d04ef004c03a805f1f223f1c91b8c5c838b0e241c082ba80db01b403a805f002649a403a806d0026017c7c88fc71846377463b406d80ea017c036801304ee0a347e381c51ab90a3602f87891f8e071460d4277802601d402f8215055a017c7fd8f911f8e33dc63983cd025e10542e18eaa842b0854009807500be3f1c61042158f1201d2036c277002601d4146806d04290a3602f9268842b01d4009827700be08547e38c22842b09dc03a80131ff603f427b80411f8e353c10a806b0e261eb42de805f014e33ec03e8d61025a10cc0a88569132509de03680130a6601d427b85c301fa029c02089210ad225fa036c0131ff601d4146805f04ee134c6a6821700be16f47e384ed00fa44d4036428d802601d4146805f052a0ab67e38c1e852b017c7c882131f8e31cc13dc41504f50a3632f84d305a909de7e38c10828f31cc20a814680eb01d469540a38a6603f40a681a7071e0a0a03ac27702f209dc00980751d7a35d46be80a3199a036e22c80da81473e446408d7d01fa08dc0518755039e3f3203ac27704ae09dc75e80131f220a0c03a8d710f1631e203ad2b31a8a01d46aa8cb90b6e11642708f0480eb14cc0848ffd1a8a0a341e1913d1a0216dc03a428d9992085432f85b70786473a141c01f029a3d0a13bcd2b00263f1c7c8850484bf05d40f5c13f034505de146830a8027004c9598176838300d412087f71bb2062c0e0805482ef08f40f58013081a3e840a98ebd168205dc02f8d5e82ef017c0bb41eb9a5608f40098179881a3e840a98b411a8a3af4093cd7300b6332a044d1630049005e20a8c8c8027004c69c801707b20af46bf40138a8a005c1ec8109047a16340f580810026049c605833b079a29ac28a8c09081219cc0448399055a458c12f8d1917ca09dc5fa8bd908a6059404b812902f20ea2093c58d03d602040848545024e0ab413b8453164609861e683a11bd21ebc87a412783d615141ec8c37186214540934013847a163400b81eb01020f640848545138a004c14181eb065e02866588d351ef234c2009c23d002e07ac2a2803504c20e3c33a80130de21bb431986351eb63bbc050812500d21c546f482951b0233541e68f60852b01a4389832084c308f400b81eb0b1a02041ec81090a8a27141308283881219cc156827708a611742318f8d0b5607dc8a842778ce610241ec89c509d612cc1f983ff098618cc867854904ed098611e801703d6)) (q (ReplayFast.packedGroup 6 0x1fc02f803d02fa14cc69180a1884e11e474085db0a1a072c59e407f807a0f3c0b3807f071e15141af810f079e02b409f80a101d501fe0b3805f079e346403f80b11a3a30145838b051a3e0cf46da407f98be2f64630813900fd02c668c83cf016240dc6988f69027201a4389909b0f5a400458540b1879e30246058515096e049c3d883e917ea058c0588be482cf017c1e781671a3a301462e8b07160a3da4653909b1ff640bc66f41678a660f3c0b3838f04be0d7c075818918be313c7708c3e83130f3c92a80ac82cf319451083cf1a622a1c60790371ed201a458a909a821f317c19c8bd881d730245fa8ee117c902b60d181f9034d00f6056803d1ffe079c056810f007a062486b8de520a63a0c0f18f3303ee0554829840b079e059c1f9853909e2195c07585b9239d059e74a800523363ccc046823904ba09640b3862b0bba17a4313855b13d906b620584c7029206b20c4c1e7015a043c01e90d71bca414c2058e9502aa3a0c799853f072e001464c81f7233606241f98ee909e2114c32b90650f2e144424f8f5d0b62165c0f1cd4d1b12335c0218d108313466c1cb808d04ba48fc7ae82dd1ea1059e0aa8f3301f614e412d81a681d7363c4a98d4e807b043c05681e702ce387c21583cf007a1e0c0c4805f01ee0f746b68d650a3203aa0c4c03d031106ee11d9028807b387c2048063084a078c0dd80b300760f3c21587c1164e466c16887f7054a0e44085853902c607a40d3812500d21c6438887130dfa36ac3d6803d211e10c453f84ff033234520fdc3cf0da2144c94841e39c3e06ec5148b23069906ee01d919f164e466c0dd4167821e02b40f3816703c607ec02f8d6883f7078c21583cf0521078e0f182d1084a00ec215918b164e466c152839103d23534118855d04a107a60ab8425233e0aba0f1d209164642ca0b3c1e9021f02b40fd8fff03c6043c0fd80ad08160f3c79981f7044237cc58c816704aa2944195804318ad095615c8c8a82cf059c62441e383f602b40aa83cf20e20e92087c0ad03f60f3c7ff905302aa4894294845320ca1e4408782bf1921043e20a827e81ef172408740f183b6086c83940ad83ce02b407880f703c6387c12a805f252a359212ac0f103ce2c9c01d919b233e02b407b81e31c3e0f3c12a81bb216a030a12ad1591b11094601d919b0fee0bdc17c90bd052e185c85c84bd00e2173a0f1c1e306f2360a0f1ce831c3e360c6848d491b0224ec0218cd081ef02b407883cf03ce3a0c70f81e301ee1c941c591f31a1e3b8466a40f783ce02b40788e1f03c63a0c07b83cf23e60c0a0f1ce452165059e4a98c4081ef0b948a540f182ce02b41e78f7701e2005c85980f681e30f3c07880f799223e7c1bc893b027a03da078c3cf03c6312c7b08de90f5e03c464a8307072e14cc62c8247827a3fd20f1c725057d050e38680230285059e7bb8c86818f11cc61e40ad9fd202b2061d00101863632056c1e703c607ec6188c3900be0f3c0638c2100763f943e08b270fee466c5918c371802058c28a84b7200202743d581bb0f4230f486e80ad02ce305a0ddc2a5054e151431a81ba842b0d6c12341fb95da3ddc5f041f982c6038c38e41e383c648240c441e383c648248598fe51645078e9048281216506ce18c81b2839b055c7d841c18a46427201ec3df082600f47268d0e837717246d041a982ea46ba0d0c62d065105e6111838d0bd605e487f834082f343dc399925f04d902c609d81011e22037c0cf819d07e61514058925301920014240414789a612348844127837641ba079c05f176d028e2da8b6281070bb4328848a80eb37dc716406d871605c47f584d701f6466c007914080bb0a1c0d0405785ce03ca01cc65f075200e43cb83e3236100e682483a8803b3bf43888e88802701b401c801d0026007c206854d12763e840938d2b1d7a3e4489b83bf00be078a009c0570072020c02e810900ea007400985d5079a42dc0828feb028d020e041805780ae00e2041c01d181e01d41e68083003a346400985d50a8a01b4339840922c603d4224844f192d020e04180748073028c00e80391d7a303a01cc03900ea004c2ea801d02f20f34206854d16824acc0a3417980ea007405183cd0502302400985b100be10c460287ad0f223d842424039807201d405180130baa007412b8178807301d4051801d00723af40bc403980ea007468c80130b620f341d28de90f5e10c420a83250072317a0bccbd9246e3032065c20b064902fe91e8c64814b105463240a3802616c400e8075079a3dd4632408380be10ba03ac01d1a55005e2098016803b007475e8075155630aa03ac98700ea015c00985b103fa31fc0eb808280eb007475e807506b101f61df8fb280e30a5c853828f059a177c4ef405d8026055c1fc85d4803b007402e8f91003e01c4027840d1f42049c3b18dc880bb0074959807100ba464c6e4405d8026007400f80710b620174206854d22062d0403e8459079a27bc146407d807a372202ec01d014a004c03885d50b62095c03e81cd00be32cc0d48cbe803b028c02e80130baa028c7c8807101963914618805f003a0fe409280be8197028c02e80cb1832004c05180711f2216c49008c368197028c02e80a300e2004c2ea80cb00be0f347b48cc081973e443b1805f225e041406540a3814630c403880a3190e) (ReplayFast.packedGroup 6 0x484402b4003800e10ac02b8249009e000c5bb83cd0e89002e0a48dee800f000c079800300162de490880068017002c4ed800b1d06000c212800b173201245d68b9905c6055449d8ead17160bac256404980062eb40388249179204c40018bc900163f9449d8bcf21a641fc252400b80ae000c024800b0cfa45c45e78413248e114c130400b80062d9402b8bad0426028c02b824900062d94024800b09122f3a024c00316ca015c5e4809101422de4024827d171501260a78101208e01245eb40a1879a000c5e48b6500ae02845e784130a2a083c73340a180ae09240be852f0141028e13d8b7881230f3402b800316ca13cc5d64003a406000a02bc007000603ca01ec1571459005e02b80de800f01c401e800301220f3486080070e4a414c1bc838b01461f0489f801721662f4a051cb9917923b845c5409180060f347b98b6480e744b408c4071807a000c038807301462c641e680a51ee602444a98b62814b102434484c7028232f4052847317ad02965b0844716e9028e0398071007a000c0518de5014a2e446a5832b062a2dfc25d8413008902961e6803d00e2028c79981f71bca3ffc4a9800323da2e22051c003175a000c5b283cd0df2021e0968b9880e701c4294808700e605040ba81a91b362a04286900922c6121c19390fa810f000c5d6407380e2000c039808708163a540aa8de519ea001432b82c3077e0f0485681211701021e01e8073000612bc1048b5705c616042c680a30fa21642039c071007a000c0398fff1e66102c0aa9225058a37940fb8cf508a62e2432b8129012e0a1c171832c80e701c4001807321de2d8a039c3ad00e60f3437c8b6480e72dec5ab812916a901c60018bad00e2021c01e800300e6029405589c7178d02ae5e9865f015602b420984b70436197c2c08efd22bd02b60908b86815737cc1f5925b05c20ada052c0a5178a2e4c5e3841323a902962fc8fe1179a2e5c2098515079a04c454c8a9d227a2e248a5814d03ee0b8c82187a908ae11542c2858302021c1c191872d0d0a2f54074865d132901ce03880a5027a05d42a7894b000e01cc6cd852f150102961e68003010e01c40528953178d02962fc83cd172e04c489e8b89029a0b8c297836f05d62492048ca0116b502262578bd2810f00f40018071010e2f247cf812512760f34044408780e2000c5d6803d00062f242d78005010e0efc1e090ad176d021e7cf813d127616345cc913d043d01c600183cd00e22d945e4808722b2352a043c139010d02265e7907f01f101c60388b6506961be45d6408780d21c4c5e491fd179d01c602f8ffb00e228845ae4071858e41fc725404582ca034201ec003174d002e069878c800700f4005809100060f4c05e834c80071a7c01e842b0016000c0228071017a039c11e40718856013c1e7922508a602941868a6e808b000c29f869f007a10ac005804f079e01c405e823d0b6229bc21884530f5a42043898d1901121b840558087015a2f64022881e810f10ac02780868157275400140898856013c91184ef010f04940a0806918162f645f2829f17e901fe0a8810102f501c601e800300161304215853f009e0f3c0528c0f031a0c3421880bf0f5638cc7df804581962f62005c0dd001600f421580ab0111002e0018673001600f405580b1079e055474b8e831276276c29f8cbd000a346427783f3098a022c69d8453024640440388a6f060216c4043400b807a02ac001800b0856022406080b1081214fc3399163008a302c5f28bd900fe2fd2022c045024a0392060c42b255e0222005c03d00160632022c3cf0a7e19cc0fd84ef0b6248c2005c03d085602ac0588003181e002c6588539008a02260608d38808b1024339808901c9002e01e80ab085602c400183cf03ce002c69c804501cf16c41a640e5879e07ec84f806880170544212919f00c6102429f8673197a488c1fe83bd08a6002c53785490b623d8a055c003007a02ac260842b079e055491290d7197a114c0528d39094e29ba055c0030982102402f803d079e14a48b88d190156303c6588d230f6a04cc725845309d619a40e08e151dd5034e2138e8106d208fc0e585da815745c468c8409079e3ebc7fd8453181e33a40968e4a80ff0f3c837809702ca1c7c3ee92670e39000e001803d1a61000e048803d000602f4859842b06ae34ca001c09100fe00f41e780b101d6043c09380290156000c7b0878f0f3237a46d680d30e1e1ebc75c90831f462a0c80081b906a6039c0728b0b0ee1000e6568acf1596000a055c0ab1a69049e63082e9187d043e01e83cf18ca00a469a9001024e1eb43d78791028633a2075ce831276276c68c80eb08b204dc89e80f919c903ae8ac8cac812300f404880dd807a3ddc632409180be3f94691407f807a10ac03f8d3901220bec06e9293017b10ac20a84130179037601e842b00fe34e404880c18baa0112048c03d00fe02446048d390a360f4c24c4091807a34c401e807f1a72146c1e78f6900be14bc01e8091014a423c3d687130f2240bc03483a3024a04e42298d19077203046538a21192d0306080921f06bd02461e78f69007a32c401e852f02fa03ac68c91ff084e017c0f3810101ba053c06081c507020e2404881cb0bb6348a075c51b00be0b5c25a8e331a4501fe01e8d31007a01fc1e791571a6902c62098d3480ff)))) (q (q (ReplayFast.packedGroup 6 0x36856800d1e5242b401f8090806b3ddc01a41959b5e2e9a099c5cb2239026e0dc84050a861f841e18b9c806b00d404d8257032a00248a780f702661be41df8f1f039e08641584195832a002491580c084af00240dc41958012019c081409b806a079c0618ba70a8612bc5e984050b9645946e387e1088a2f3c1fa8bb7077e026c5e48187026a12dc0fb900d06a1026e0618543095e2f4c2e58445077e2a840b48449175900d612482551f2a00245508bc90a86095c0fe82371f062edc8be8195083a16c45eb803501362e645d68f9b22e22f3a12cc4531f75095e12482550012483c5e942558026030a0cec7ff23d1005e0b884d7099e04ec1c580170339094609a812f017908f602180f68473160478e421f82ca0cca10ac009002505ce1e88bb082a305cc074411d82a2119408e421383ae33b20ffc71f0e961e4418841fb9b8206aa0fcc407221907a62299122819f0f2c06740afa27a3b841c580f6808b106c02280ae83c7046407b4189878606220efc3c312a5072e203927e838f2f245c580ab1759052632f8148838b430409141bf82c6050a0dcc013013906c62d9879c83430b8c10480970252395c0ccd0b10e7d063632f859480cb0194263824a82b301940ac41898b0208140ff8dec82ff076c5d141799cda13620b7c15302cf088488341618752086c8f2402d8b6238e4016415b971244f45cb414983b6181a084c41f021100d620480348073086c01c406da31201b20a1c12d033100b6124802c827f01e40ad4131854a071a093c9eb01ed0486202812082473f2c07b41218b8e26f208fc5c71d39043e29283368213149408e8279066d0086010850a800300041cf410580020d52081c001257103f60008d7a81f3000459b40f780023512079c001185503be0008c2881d7000459f40e98002147a073c001177d03960008cc881bf000469540dd800235c206bc001198d034e0008cca81a3000466640cb80022b5a063c0011af1030e0008bc0818300046b940bf800235fa05ec001193902ee0008d008173000468140b1800233fa057c00119f902b60008cf2814b00046ab40a1800232e204ec001173d02660008c7e812b00045b84093800231f2048c4230982092a040c5cd1d85017e1e880f0806b0194263850122c5008670b85088007171c65e83f320450006215800300ae008401a8c870002017c00180211f8e3bbc6468f791895017e215802118ea10440018013006a321c1e6800120f237a43d783e5192a495416540358856000c0098021079a00048a782d118d6112462540018856000c02b8021085600040018be120aa004a018c5c91fe100860108035006210ac001801300be0f342df90791dae37a409287af0596361c6b68fc7018500c62158003002610548a78030806b0f3491a4031888e14e42158003002600042e4839701ee48fc0188fc7015d008601085b108560004001801320aa00d451483970a8a0b2c91f8125006230c461b84b70a2a0f3426e8bf11dde041461081c303fd00d600180010856004c82a807b1f8e306455a8c210b7e30f40ff82b523ea070c0ba8091215619d40bc4021804201ec00080030856004c82a8095006a024c1ec8eef03423c7c04c80c7000610ac00981df0212000482a858d010217242a291f5059608540b7811f02c1026621580030026000482a8c36806310ac0018013000216340408030812b10ac0018001002641540498c31186e02bc900409380060004215801320aa16340408c37156a11cc61e80318b9235041cb91f5037e4962010c003000210ac00990550b1a020408481e10a5e0efc010838b229e497412f81a502c60272010c093000600042c680810856004c0f083bf0212415420a807b012a00840188c31156a0e946f487af07ca30f42e4839700921fec06b8f18812b024c00180010b1a0204215801303c20efc82a841518622fc460b9143227a146c60080a11879024e03d800104de000c2c680810856004c0f083bf20aa2fc41f88c16800343bc00040498a5e4112000c04900060004056800308562bdc4e38bdf229e105461783cd074a37a43d783e5187647d4165810502c604fc5f78fc917fd000602489c70006353405892b30212029405e80010126000c4e3814d05960d3a049c9c705e2000a000c9c7079a000c00f842b15ee01041438f6108b204dc89e80bb0f2e1e3c3ca87510f361cac05c80930002026404a81b1059203bc3968df901820fa41ef84b708de02fc1d78ef702ea358a060c9c70a26145402f8d631ffa33da052c9c71a9a000c2158af725660f3405e80c1014a10f43d6842d0822105463a40a5800604244e3851305e2000c00f833f029a452c13280a48183271c00192b3079a007c2158af700820a1c22c81371ec244f405d87970f1e1e546f487510f361cac6e787af0172138c3668093013202540d882c901de1cb46fc846f017e04f477b82cb02ea362a05fccf720fa315a05ec9c7079a000c75e801f1a9a0e943cb8751040204647e88ccf039e0cfc0a680a48163271c61c40ad803e4302022c4bb008902ae10d8459026e00e2052c00301fa3b4c3b28495001e03fc781405d84360172051c36915010246124826700420242050c17523e902461c5918f029e03f40bf8f65001e040a038c7531385015e0288012809310ac0098002800f174c11e40038006) (q (ReplayFast.packedGroup 6 0x1ee0018c8680f3000c62e405d8006324202bc00316cd01560018c92809b000c562404980060252023c003012500d60018ac28067015c017c003013100a61df8754803310840be85310d1e45e442b8769047e47a4248804880233bd40178fa9003e062c01980548017108420384428007002c3c58002801b011c125400b8022002c01a800d186e03cc20180190112308200cc035001630dc079840320ee2d9474792450f1d0036008800b001a037c03c8d34801b00440268f49009a004420580610016031c29184c10846024423c81c1001a00a400c8242809b00440058003009a359482981df1a9501360088e49009a034c05283c3074a1e5c3a8905303c5013603c80118016004401a80c11862360494d8f77179101168f283a88017011400590e1002203046f2800a808b004401a8c3105a2002a016c53b037a411c840849d118900a60aa8c99093a4092005c00b005200b479981f702aa14f4203841b000601142d8858100990116022800b005200b40aa853d083611141df8ecc809b000c0268592808b002c01480450059013622985911bd60ea2022cebd0396000c0c48bb68017002c01680111a6200247768bc8801700a4016800b008a013491c83bf02de000c00880f11a9101360058045005200b4001801103b6361c0b785b31a92196c02e4045805a0024067402d805a037c0148045009a002c82980f7017206840014045801601340088045000500b603d80030b1a13dc0168249009a002c12a80b920de1c7c0898e610f2203dc10889e0809b000c08e804d005101ee00880c0809b00440264075840a3be2026cb19018100a601a80f30052085401a8b651dda303a014c011006a30c400580350a6a00245b280031d1e1e6438783d1005200d40ed80f1009a490460b403187b608ca005c0030022034c6688f4903123302001c0310016033403a807b0a6a3ffc4ed807902aa3ccc0d6800301aa038c24e8445118a168492440e39e66055481284ef0b42038206ac179033d00c603a80090062033e0088bc88063010400580cd00ea004403d8031048234c411b81e51269002e0088d83019a01d40e5800b00ea00245e9400b9ad2035469b80750a6a002c20f80ce8017075420c80cd1b120f14507816302ca002c68840cf8982033a06ac0111b0601d4066816f1a9a00248708b1917a6335c6888029062d03360668035187103360088035186201d4066803501aa172c8b38b65230614d4202813320120efc22981db074e1e5c0e181ae81ab0334124807503ce172c8b3853500f6038c8b2826f01a9038e0e483f702d1033603a80cd01c6460c8b88009006a084c5b28c01186e106c10f40e3802200d461840d5806a305c5b28bf11802044c61b40cd80f6035403a8009006a084c0f28c17041a08dc12080cc81ab00d460740cd845226ea03ac03501e603f400880c100ea03164ed80f680eb3ffc03d80df04aa01d4106802903aa034c14381ab0e9236b46eb8db0813f03340db408987aa003203cc4c10a56101c20f868f163a0554912810f090612740bd802080eb04fc16f40478486142400cc4cb0c96092a008c019002100e609b8039027a24b2008cf77008e004487084d300f601d44ed803117162eb402d8ba680eb01d425b80470022072c8708b8b176e2f4c03c8bad026e197c1a8407982de269c5d34075808e02245e7403193b6150c11285cb1b8e3d4c8b686130bde1a0c01880751b6d011e0a2801080330024008c03501e6004405c80e3018e106c06a80fd013e01e400c80d3018600a4023837901bd027e06a80fd01c6031c20d8011017200d407980f7027a15347cf80c301be075410681230046027c08080c50fe20a140fd412381aa03f401a80f3002202e409e8f9f01be1534061802901c6031c20d804701a5035607180c7096e106c01a80f30b02081409180d504423c5411c82350b62413a06ac581002202e401a80f301ee035432f81011b76114c0b0412381c6031c08ec0df0fea0952008c11d0022031c0b2841b006a03cc011812301fa071401a80f3029a040406f825504223ae40ea81fe8247047401a893b01e50476069812b012e038c79780c681c700d404480f281ab034c05580f680230224008803501e502be095809702a60e2c0d181a702c6038c06a408982ba079c008852f01be047405284190246034c0dc8089015e02e2044c175027a02242a7803f06ca2a020dcc3bf078a078406141239ff624ec39280b9024603f208ec01102ba037c7e380c30372034c49d8725023a03f20dcca2101723f1c06183d1015d0576124821502ba0046004814521b6072c20383bf007e3ddc0dc8f610f1e2e640088bb6837343845c5403988b244f409b80391a2105167bb8009006a2d9208ec14901ed02261cb8246807f04f482882d2806b3fa40a281cf007e00d45c5811d17923fec1a481b901122edc0cac25914b102260e781451fd200fc01a8b8b023a2f247fd841f0a5602241a48194837305147f481cf007e00d45c5811d17923fec20f852b01120d241ea81b88113371c04441cf828a05767bb80c2828b002401a80d3028a37fc0e78dbe828b002405280670206484a09dc5350cfa057201fcf77018600d45c58bcf0202150c01f814502762f2425b8f93174e49741918bad05fe2f5a0dcc195176d00fe01a8b8b179e2e6485182d11791) (ReplayFast.packedGroup 6 0x128a009c031083e408c13485291de20464006809f003206940a888c10025054670b88b7002503b62948ef10232006407688888233100c20f84c10936123c01084ea81db220400986c50d56223443e80ed111d0436082820b001a027c033822d1011041e24383ee801b14a40188403013e1a3c20f84c1001a092c086858b0bc2041c340848303990436201841f049e041e2418faa820b006404f81190061028e0048002813f00c420f852909823a4404f9171003204fc01885290032107c6e39171014606a410380910126048c1b982e3115221e470d90228147100c20f836501060d8c871409f853a00e4201841f0982092c04f82b2806300bc00cc22f006245e4298810502fa0434051801881d30f147a2403182fa109c018822f10ae2cf48bc4031820a08bc2ea822f01be1e342978185017205f42868479014a030408280bf020e132c540822f1f22030c27b81d51eda03cc0188df31c72034c09581e51372278c4d189f702da27d423889cb032603a40a887c9139a1fa415082c10546381c4f941938d561acc4f989d10c1607b20b6c6a5032641ac0744105820a079c12482ab021b05f4213819e820b06dc11781bd08f206e4299869f1f2205f427b810d020a07941ee8baf13ba26dc4ec89d701d21f243e387e90e86287c14c829b02d904360de817d0a6647fc2138493021906f60be853323fe109c086817d0a661434349842723fe215c07d41b982fa14cc8ff842722f204340de92a106d206e428641bd8a6605f48ff897d084e0c4a0dcc491118906de0db848702fa14cc8ff8427021906de1178ff90a6605f4286869321be45e20dac53d1c9d06b621081f883571084886419f811e4adc11f4187a0160d940c240cf9f3e16bc0c78f1a80ab007c067403983ce09142a1803524c6002c2f6894f16522a7c7b68ab2802f0efc2ab816f21c204fc01c8098802712bc02a40078a260f9c1fa81ad000e108400b80130b9611140488139877e06d400f80d506f604fa009c421083a051421080cb0026024a00bc0070842005c09c410f8012043a09cc007083a10840a280931e46032e0048174802f017425780d521c205bc00ac099015604fa009c01f1eda0352000c1010066030c92e80f70002086c7ab80f2800f00bc0038013035a0f9c212801701de37cc74180e5017600cc00a8307009d005e07983e7081e3a0c00b80f702a601dc110804e802f3f2c05c4007805e001c21280a4800f0eac00981ab035a103c2898429000e005c00ec4b7018d005e07e820b003a3bf409c871101ee0e2c1af8f0700de032c03682508027005c06f80170026030c017842507ce00c407981fd1ed602920a1c3c51ed100c66f98030802f067c0618249018a079c0178425035606b41fa83e7081e03cc06380eb017e02940da83c501ee04e4103806f030e1c6438880d30dfa36ac3cd8017206602e427d8142835f082c06a41ad8a2e06ac0d68421012906b628b80c70357109c20f802e82f7139c50c86b31455057e171817a805b055c201802d0ba1046693e8fe902d2454c00140c5927600c2030c09708b242547ce82888063034c0088031003e018486b8ebd018a02e2030c0d30062004400f806103ce037c05c80511c3e03160618043018d018614382490026030c0ea82cf0e9236ac06090bf0171004600f840d00c203142c489db01ee108412781190b5a089468c801109622eb208cc5ef018b031408c815f01ed0466062801f084244e400f80c508423b1c062801f02be108408f8d4f02323a5c9558ead1e663abc29e8155000a079480885a11b3a0d74277819d0936255208cd0d7003d031600f840d018a04648b28507003104664ed801f018a04641fa81ab1a9200446a583f5035a07941ae801f07ea141c0fc85431a9e166c2cc85171b460f84002819d011906b62e581f88357404434e8369011d0466062840d003e1084030824b023206dc4ed81ad1a9206bc22081ab001506be6a585e30b8e38ac6a780110d2a07941ae85170a8613342bb83e0835b1034030801f0842092c2e580e08023004400f4119881a018400f84210496276c08c85430886171c00f840d1d06006426841ab8876038208cc01f0842103411285cb1b8e16a42d585411c3100c6741801f8062007c0d680a713b604f40aa813f0c120a3c14b812300f60a8c2ef82e308b20bcc4b14031803e06b4053802f13b60a4c86a90cc803f007c4ed813e803f06b4143801f0126089458d401f803e05d40ea8249035a0a1c0f28936803f06b401790c71f5241540fb8227024a024c09f82870062007c0d782e103ae06ac3a4874f1bae1df40f7831d063e09341b9865703a2171c048401f86da00bc8638227027e06b41438fa9024a07dc00f81190e9e1d443be8797063a3c14171807b1f8a048a018c0a7006106be4ad85a305f906b601790e101310686030806301a9067e028802e831743840b78161029a025c22c86ff039601e20c4c009005d01a67aa806882f716040fa860082f32ebc1ba400380062dda0bac00316f105b6001816c82d3000c63941658006318a0b0c00316d505760018c48829b000c61f4145800631d209fc00318d5048e0018c58823b000c627411380062da2087c00316dd03c60018b6c81ab000c5f040cf80062d4a066c00318ad02660018c4a812b000c646409380063192048c0031929))) (q (q (ReplayFast.packedGroup 6 0x150c20282d1036a04fc103809924761c546f482f50012025400783830245003e0268035078e4024228845308c63e343ec8159028900367be8003801e003400180131b720582006c0c3002600ec010800f17a60034013803f0692160400c806f0e3214440c680131f6a3462006c03f004e0d2401d814f004e00640068013001e08b4491403f807e004c0078ba1178e46dc013801900d500ee0078bd30076009c01f80190026011403787190a223ed49158ba0808b160401d8027007e0064009800d026a009495f81711fba269c3fb81728077009c01f80190186004c5c28b7d0b0201144d3859117021f6c01d8c711d1206441a44045802616dc5be403f807e16040619147077e14d42018421088616c401f8027003237b201fc00f17a500ce0b881ea80431084054819102e240d200cc013001e082c1a34013801e2f4c00684af16c9003e0068b650186003c009867b02e9003e00c80c30492083c0ba8bc9001e01bc38a8de902ea10148c383a4803305d40068b650186101401081b507e602d400c4021818614f4010800d01e22d6c95380198032004a010c0c302ea0084013c00d16c900862108021016a004a010c021077e10148c24021874a00643cc8bc918e24552007c421024a0d240b88191011e215c00791c30235006610791990032021c0128bad1a8e2e2a00cc07d228d004e00c801302c2027421081710322023c42b800f228208fa00cc0191742004c0b0809d084210140068b591a320164010900b1746141c6e88d388043020c0c18361011d0066009816123320272009c01900422e8404e801302762df2009c09d02c2108408f8d39001a2d64012867d0842047c0318405001214f48a381570166004c55c4021813600345ac83491dad00665c78161013a10840068b591a320164043801780de27ac38c8711046a1bf46d581bf011d00360068175002e00cc203842100422e9400880271742080400c8b7d1be22e3c7fb878f1bb63aec5ce4019801a00840ba8017174a004414380271742018400c4027801a005c0198021174a05d400882f5084237947658b7d171e04a404b82e3062e0804013808d011608d40b1811103dd00ce00b80c501cd00c606792a68043030c0ba8421002e030c05a8bd2802f00345d38175001a030c010816f002d008601080c321c20bd40e3402182ea265c06140199d062e3a00bc1971a3100360068bd302ea006400b800d0492451c0274019877e474a00bc0c3001a438400b8bc90032000c06d805680334384203800d08423a0c00c8b89172e35340a9911902c63f248d0874080332eb4741842121c2074c0a98005223202340b18235003200848e58ec280432e6c3cf8b8c803316ec3ae401781862f24870800d002e000c0558056802f101c12482f5001a08ac03b813d1b46001487084211b3a022c11a818f0016407c2d883bf0eba056a006c24900ce003402a40138936119a006c011002600345e48b99081a37c41068fdf0786016c1df90d31701004e008800d018a10841068bc91fee3d9a006c0c5041a451c1df8fde80130064010801f01aa005c019800d0026015c7fd8349001200c490b810f07aa0652019c0130032008400f80d5001200c400680991ff6048c81787150e1a07741e892170096051401392708027003400c8021003e035401884050a62107c8e4843e80130064010801f01aa00c4009800d001205841e880331ed20532019c01900260084018800902c2007c06a800d1ff60474097801f00d20352010c0210032004c018800902c200cc03c81cb01aa0f4401f40338042004c00c803100120584019811d001a0f1402280d521c2062c1eb814c808b00840098019006200240b083c5007f0084009801902ca0034019811d041604bc7d94033801a004c00c802102ca00c47fd8033029a035422c803f1e0e1c546f48009144205843ec8078807f006401981ae80430064010803301aa3fec018800d00122884022803f02b9011602292150f3101167478f0500ad00fe051814302d100ce0188407007d00860188019004203347eb80090225008602280190062008487080d51f5a00ca022c0190062008487080d50066085c006812f00de1c546f481011f663aec79083bf03d2043a019c019006200cc1e880a28067006400680310042438406a812f0066114c05181011eda49bc0b44033a1c2392c06a4021806214c400680190042057422c812b012e00cc06a90db077e3d8489e8fc90f2a35340b1872b02a63b6405b403380620064010800d02ba4a0405140219fae00c400c80210012015a010c0db0019004e009801902ea005e0048030802700c48b2800d00323fa406a801721b5003600c804500420354009800d008a006401080d50816066c00f841f010239aa010c045001a00640238033080600840494033803200cc7f48048808f022402380190195022604f8045008e100c0fe80191f5a3dac0448168808f006404f804700663eb4024409f803200bc090800c808b006403d40218b9a26f2006c01900f600642608529001a068406a801f204a102c0aa84f11e66004c86d8109066a140a009c019098214a481284531e6607dc205815509e2195c00f80470b020112006c031013e0414006810d0026082c07640138a5200c4778841f001a027c03384c100260464010810702ae08c208cc4030982) (ReplayFast.packedGroup 6 0x4691401b8002347a00ccd9d001900560b8800c80270004607400f80023012005c4210019001e00a80b28003002c101800b095e0034005805100063d5c0068001084204c42a180b5003609240f3800b000e0494012800f1a9a04b457c8ca101fe3d3a007c00d0016001c0128125000210840988543016a006c12481e7240a2b8c06c4001801a000481082350016001c05c8127001a002406380010fee058c12481e7164e042c1c8800f01a60d7c0a7828b005e0322007c00b000e02e403381031df5000600680510006001c05c80a50056000400980d28003003400780f7029e0004111800b000e02e400c80c1025e0144033810302f1003e0058019018208648aa87190ea2003a00cc00d00a2000c00380b90012031c000853905a200f400e40018012002c03380070172031c05280fd043a006406982d1018204bc0d880bf0a8a000200ec23d01a50066006800700a2000c01580b90027002c003837c801f00340288dcd0005002e0058019186e003400785610032002c0098009186900660058013001e00640048d88803341a4006400b801a003c210801d0062003400e800f21c2101c009842100a2000c00c800b087e00e41df81630046007c01080051b4608846a6804319ad0086006800f1b3a08d44cb80208047001c6884019801a00740078421004600640c780388047003400781ad003b0034009800f084202d461c4013801a003c2c0801b002616c402880750005006e00684210375004e006800f03560034007824903ce1084098840700262ad47a74013801e150c006800f0026367411a80290889004e1c88013021600340078273010a150c0d24013801a003c1548421026209240f38391054e101c00482db0a8600fc34d84a91879003e0068013003a001c00d800f0176037401180f70e4a08840a990c101ca01dc002845907ce022c12980ae801f0074009800f0036030400380b9040a16c401380f70e4a08840a989230256034a00dc00d0012414c00d8e96802700340288003001e00742d88012804f08240af400f803a03cc00790c101ee008e006805103b2000a007c00d001209240f38007000a008c00d90530716054c110827104ea01dc1f3808b02c6003c07c80bb01ca037416c85130e81006e07e800d004e03dc01180510006081401a8033006e006a019c00d000e01440018033015900de17184bb0332476201ac0a100670f144a94027801a408411a87f702c603dc01180070b0208140138033017a01cc0f840338b020b8c25d81f30eb21d6c3a6873d022a06cc79f40278162035c094816a8037006c4a9401d818a03ca003c033001a007401b80271cd201443e08baf001203dc003803b006a034201dcf390e2a37a47b080c0806f003400e84ce806700cc0064035818213f40634013802603ba019c0271d0603ca017c00d092a47ea00ec00d004e03ac0364007801a001c29b817102823a62003c00d004e00742e4800902e20e5c2a281a30066049407b800701f90076006824903ce05c41cb854509ae48fc0d2802f01f5001e0068045004e05c41cb8545034a0304013801d001a05c401380f3001a135c12481e70bca03ac00391a301f500be006805104760e148dd4027801a009c50b8046804f00340139147008a00d4017803a804f003401d8035008a0efc01b804f0872009c2108051000600bc032814b0afe195c2d88a691d1d00be0068051005e000a01bc00d00a2000c29a802f9e1a30c2013c00d002a011401a803b084200bc013804d006e14ac29a84a1087610dc342804900a616cc1824037802a003402683bf008a00d401d8421005e013c21c80370d0a093c81d8064809f003421090231dbe30c201bc00d08423d7c02683bf008a00ec01b8edf182d00de0068037004e1a6c022803500764664131804f009101360068045006a00ec210802f004e451c00486850a861114024804d0d3605c40478263009f196c12e820902f50136006805100063c346094049801a01440018f0d18650116741800c806b0034741803480730034210808b011e001412e8da2806b150c00684d3008e002401d8039084200d4017802702620144001869b0092011470282bb0bba17a4313867f0aa6013432c804f04d6076c3f5404f8cb2189c539404d801a01440018f0d187901262698009004e011c34d803b005e01242ee85e70cfe189c5a885b30cb22a2453b86ab151901260068421006a04c401c8027008a0aea023c00d001200e42108035005e009c09885cd0a8200fc2ee85e7247e43943734045801a05c42a18370807f0aec1c986351eb900ee0068039005e009c210813102e2150c1b88b491e9d00de006852b030d00d600680370302022a017c67b0019009e00684210476060c04740218eaa360a00cc00d080e006200fcfc919ad006682b897900ed005e0068207002d0056031800d83120032009c0711be9003e11a8116801b003c00680d50006004c03d801502a604fa00ac01f02920172009c00d01aa003c03d80130126007c6dc805c8027007c02e802f21c2059c00a400f8006003406a800f0132004c049801f1fae0172009c01f00ba414c02f813e801f003406a90e1005d00360178003001a0024786805d080a025404983d1016a04cc1fa800f00f604e4048846d0132481427e813e801f0034049802f00063c3402e85cb01c2)) (q (ReplayFast.packedGroup 4 0xc400b84050a8604040068015003200c42a18101002a002c024803f0a2e12dc0048405000e410c229801b001e008200dc101029e0d7c0bb80c90aee0cc4233400f8062002c0074017802200c42a18101002a005c01992ad003d005e01885430202005400b802e802b00549464017806e005c00cc12f0041005e3c98eba802300c4023805100fe03d2007c043025a005a002c0090051000600e8005002600040178031078a00f40128ed6800b00040188005005e011c018802d00a90016018804913b600bc01c853d1d2a05540718005093a006402781a6800311640208009001e006c1e2802b0fb21e6438780010095003e018800f080e01140088033001a04ac89e8ee107f6010c1c7803e8023003c02284b7001211641e2802b082e1f64074878f0022410427d8fc90041003e00781430025003e940800e8023029c026812b026e00cc01a8011082e12dc77e8022800300040bf402d800200b2006d187001901560008e6a80a7000410a405180024a2a027c0010339013600081468093141c0064047a5560032021c0011a3100fe0008d38807b4664006403b8002434c0064039a28e003201bc0011a6d00d60008ce48067000466f40318002037a017c0011a6100a60008d34804f000465840238002339a010c00119d1007e0008d1c803b) (ReplayFast.packedGroup 1 0x60f448e880008007014c0014001800200c41ea803a800300c400290e10001001600280128003000401340058002009c0028011005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25433 : (runProg 6 (evenMask 217) (s25433,get4 s25433 0) p25433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h55 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25433 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3976 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z5426,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1904 101),(R (R Z6930 u55 55) u119 119),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4342,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5857 u50 50),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2250 108),Z7151,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3206⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4676 u50 50),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1506,Z6292,Z1506,Z1506⟩,⟨Z2401,Z7374,Z2401,Z2401⟩,Z3331⟩,⟨⟨Z761,(R (R Z4886 u8 8) u72 72),Z761,Z761⟩,⟨(R u80 Z1635 80),Z6755,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7835 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4028 u8 8) u50 50) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,(R Z5488 u50 50),Z1135,Z1135⟩,⟨(R u101 Z1988 101),(R (R Z7007 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z441 65),Z4456,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R (R Z6024 u55 55) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z7185,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3265⟩,⟨⟨Z669,(R (R Z4747 u8 8) u72 72),Z669,Z669⟩,⟨Z1526,Z6570,Z1526,Z1526⟩,⟨(R (R Z2461 u16 16) u44 44),Z7657,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3385⟩,⟨⟨(R u80 Z826 80),Z5058,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),Z6823,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,Z2794,Z3663⟩⟩,⟨⟨⟨Z141,(R Z4100 u50 50),Z141,Z141⟩,⟨(R (R Z1197 u85 85) u119 119),Z5615,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2060 u72 72),Z7042,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z3118 57)⟩,⟨⟨Z501,Z4542,Z501,Z501⟩,⟨(R u27 Z1398 27),Z6160,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R (R Z7263 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3281⟩,⟨⟨(R u80 Z701 80),(R (R Z4797 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1548,Z6662,Z1548,Z1548⟩,⟨(R u108 Z2478 108),Z7702,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3449⟩,⟨⟨(R u91 Z967 91),(R Z5321 u50 50),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1819 34),(R (R Z6861 u55 55) u119 119),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u52 Z2877 52),Z3749⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4240,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1234,Z5749,Z1234,Z1234⟩,⟨Z2150,Z7113,Z2150,Z2150⟩,Z3181⟩,⟨⟨Z560,Z4612,Z560,Z560⟩,⟨Z1447,Z6222,Z1447,Z1447⟩,⟨(R Z2354 u38 38),Z7335,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3305⟩,⟨⟨Z722,(R (R Z4838 u8 8) u72 72),Z722,Z722⟩,⟨(R u91 Z1590 91),Z6726,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2636,Z7786,Z2636,Z2636⟩,Z3545⟩,⟨⟨Z1032,(R Z5397 u50 50),Z1032,Z1032⟩,⟨(R u37 Z1880 37),(R (R Z6899 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3990 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1104 21),Z5434,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1939 101),Z6976,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z347 u72 72),Z4358,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,Z5869,Z1330,Z1330⟩,⟨(R u108 Z2254 108),Z7162,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3210⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4692 u50 50),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1510,Z6464,Z1510,Z1510⟩,⟨Z2429,(R (R Z7386 u55 55) u119 119),Z2429,Z2429⟩,Z3351⟩,⟨⟨Z776,(R (R Z4898 u8 8) u72 72),Z776,Z776⟩,⟨(R u80 Z1644 80),Z6761,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2734 101),(R (R Z7846 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4044 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z5496 u50 50),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2009 u119 119),Z7013,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z462,Z4470,Z462,Z462⟩,⟨(R u91 Z1382 91),Z6058,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),Z7230,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3269⟩,⟨⟨Z677,(R (R Z4758 u8 8) u72 72),Z677,Z677⟩,⟨Z1534,(R (R Z6594 u55 55) u119 119),Z1534,Z1534⟩,⟨(R u80 Z2465 80),Z7664,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3415⟩,⟨⟨(R u18 Z894 18),Z5092,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),Z6830,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,Z2802,Z3670⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z4120,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1201,Z5656,Z1201,Z1201⟩,⟨Z2064,Z7050,Z2064,Z2064⟩,(R u121 Z3138 121)⟩,⟨⟨Z508,Z4550,Z508,Z508⟩,⟨(R u27 Z1402 27),Z6170,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z7269,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3291⟩,⟨⟨Z706,(R (R Z4802 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1558 27),(R (R Z6704 u55 55) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R (R Z7721 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3488⟩,⟨⟨(R u91 Z977 91),(R Z5346 u50 50),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1825,(R (R Z6872 u55 55) u119 119),Z1825,Z1825⟩,Z2900,Z3760⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4264,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1242,(R Z5768 u50 50),Z1242,Z1242⟩,⟨Z2162,Z7122,Z2162,Z2162⟩,Z3192⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4636,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1483,Z6230,Z1483,Z1483⟩,⟨Z2374,(R (R Z7341 u55 55) u119 119),Z2374,Z2374⟩,Z3312⟩,⟨⟨Z744,(R (R Z4855 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1597 91),Z6732,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z7794 u55 55) u119 119),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3564⟩,⟨⟨(R Z1040 u116 116),Z5402,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1890 101),Z6908,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2936 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1108 18),(R Z5448 u50 50),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1959 37),Z6983,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z352,Z4368,Z352,Z352⟩,⟨(R Z1355 u82 82),Z5954,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2258 108),(R (R Z7170 u55 55) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3240⟩,⟨⟨(R Z639 u5 5),Z4712,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1514,Z6483,Z1514,Z1514⟩,⟨Z2433,(R (R Z7395 u55 55) u119 119),Z2433,Z2433⟩,Z3372⟩,⟨⟨(R u80 Z809 80),(R (R Z4902 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1649 80),Z6768,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2776 u38 38) u50 50),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5574 u50 50),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7025 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z3075 u44 44)⟩,⟨⟨Z475,Z4504,Z475,Z475⟩,⟨(R u91 Z1387 91),Z6090,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z7236 u55 55) u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3273⟩,⟨⟨Z681,(R (R Z4765 u8 8) u72 72),Z681,Z681⟩,⟨Z1539,Z6608,Z1539,Z1539⟩,⟨(R u80 Z2470 80),(R (R Z7676 u55 55) u119 119),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3434⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),Z5128,(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1788 u33 33),Z6850,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2859,Z3696⟩⟩,⟨⟨⟨Z183,Z4144,Z183,Z183⟩,⟨(R Z1222 u8 8),(R Z5694 u50 50),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2100 121),Z7057,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z518 27),(R Z4568 u50 50),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z6190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,(R (R Z7281 u55 55) u119 119),Z2325,Z2325⟩,Z3297⟩,⟨⟨(R u80 Z710 80),(R (R Z4822 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1566 27),(R (R Z6712 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,Z7770,Z2537,Z2537⟩,Z3495⟩,⟨⟨(R u18 Z992 18),Z5369,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6877,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,(R (R Z2907 u116 116) u119 119),Z3810⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4292 u50 50),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5776 u50 50),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2194 u44 44),Z7140,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3197⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4652 u50 50),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),Z6262,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2379,(R (R Z7351 u55 55) u119 119),Z2379,Z2379⟩,Z3316⟩,⟨⟨(R u80 Z752 80),(R (R Z4861 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1617,Z6740,Z1617,Z1617⟩,⟨(R u52 Z2655 52),Z7805,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3575⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5407 u50 50),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1894 101),(R (R Z6915 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2940 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1112 18),Z5462,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1971 37),Z7001,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z415 1),Z4432,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1363 27),Z6017,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),Z7177,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3260⟩,⟨⟨Z647,Z4724,Z647,Z647⟩,⟨Z1519,Z6510,Z1519,Z1519⟩,⟨Z2443,(R (R Z7641 u55 55) u119 119),Z2443,Z2443⟩,Z3378⟩,⟨⟨(R u80 Z819 80),Z4955,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1654,(R (R Z6777 u55 55) u119 119),Z1654,Z1654⟩,Z2781,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,Z5591,Z1180,Z1180⟩,⟨Z2049,(R (R Z7034 u55 55) u119 119),Z2049,Z2049⟩,Z3105⟩,⟨⟨(R Z484 u2 2),Z4528,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1391 91),Z6106,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z7257,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3277⟩,⟨⟨Z691,(R (R Z4789 u8 8) u72 72),Z691,Z691⟩,⟨Z1544,(R (R Z6621 u55 55) u119 119),Z1544,Z1544⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z7687 u55 55) u119 119),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3443⟩,⟨⟨(R u27 Z941 27),Z5204,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,Z6855,Z1814,Z1814⟩,Z2873,Z3722⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4188,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,Z5737,Z1228,Z1228⟩,⟨(R u34 Z2135 34),(R (R Z7066 u55 55) u119 119),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3172⟩,⟨⟨(R u91 Z544 91),Z4592,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6209,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z7291,Z2345,Z2345⟩,Z3301⟩,⟨⟨Z714,(R (R Z4827 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1580 91),Z6719,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z7775,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3521⟩,⟨⟨(R u18 Z1003 18),Z5375,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u108 Z1853 108),Z6889,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2924 57),Z3816⟩⟩,⟨⟨⟨Z298,Z4322,Z298,Z298⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5849,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z7146,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3201⟩,⟨⟨(R u80 Z596 80),Z4666,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1502,Z6284,Z1502,Z1502⟩,⟨Z2388,(R (R Z7368 u55 55) u119 119),Z2388,Z2388⟩,Z3322⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4870 u8 8) u50 50) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1629 u16 16),(R (R Z6746 u55 55) u119 119),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2665 52),(R (R Z7810 u55 55) u119 119),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3598⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z5415,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1898 101),Z6923,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2944 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z3980 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z5428,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1933 101),Z6971,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4344,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5858 u50 50),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),Z7158,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3207⟩,⟨⟨Z605,(R Z4680 u50 50),Z605,Z605⟩,⟨Z1507,Z6450,Z1507,Z1507⟩,⟨Z2404,(R (R Z7375 u55 55) u119 119),Z2404,Z2404⟩,Z3337⟩,⟨⟨Z764,(R (R Z4887 u8 8) u72 72),Z764,Z764⟩,⟨(R u80 Z1640 80),Z6756,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7840 u55 55) u119 119),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4032 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,Z5492,Z1136,Z1136⟩,⟨(R u101 Z1995 101),Z7008,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z443 65),Z4460,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z6026,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),(R (R Z7186 u55 55) u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3266⟩,⟨⟨Z670,(R (R Z4753 u8 8) u72 72),Z670,Z670⟩,⟨Z1527,Z6572,Z1527,Z1527⟩,⟨(R u108 Z2462 108),(R (R Z7658 u55 55) u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3390⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5084,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z6824,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,Z2797,Z3665⟩⟩,⟨⟨⟨Z149,Z4108,Z149,Z149⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5639 u50 50),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2061 u72 72),Z7044,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3132 121)⟩,⟨⟨Z504,Z4544,Z504,Z504⟩,⟨(R u27 Z1399 27),(R (R Z6162 u55 55) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z7264,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3282⟩,⟨⟨Z702,(R (R Z4798 u8 8) u72 72),Z702,Z702⟩,⟨Z1549,(R (R Z6666 u55 55) u119 119),Z1549,Z1549⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z7703 u55 55) u119 119),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3460⟩,⟨⟨(R u91 Z970 91),Z5324,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6862,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,(R u52 Z2878 52),Z3750⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4244,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1236,Z5750,Z1236,Z1236⟩,⟨(R u108 Z2155 108),Z7115,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3186⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u21 Z1455 21),Z6224,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2355 u38 38),Z7337,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3308⟩,⟨⟨Z724,(R (R Z4840 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1591 91),Z6728,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2641 u116 116) u119 119),Z7788,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3546⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5399,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),Z6901,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1105 21),Z5436,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1940 101),Z6977,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z348 u72 72),Z4360,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1345,Z5870,Z1345,Z1345⟩,⟨(R u108 Z2255 108),Z7164,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3211⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4696,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1511,Z6475,Z1511,Z1511⟩,⟨Z2430,Z7387,Z2430,Z2430⟩,Z3352⟩,⟨⟨(R u80 Z804 80),(R (R Z4899 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1646 80),(R (R Z6762 u55 55) u119 119),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2748 u85 85) u119 119),Z7847,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4048 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5508,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2011,(R (R Z7014 u55 55) u119 119),Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z463,Z4476,Z463,Z463⟩,⟨(R u91 Z1383 91),Z6066,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z7232,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3270⟩,⟨⟨Z678,(R (R Z4761 u8 8) u72 72),Z678,Z678⟩,⟨Z1535,(R (R Z6596 u55 55) u119 119),Z1535,Z1535⟩,⟨(R u108 Z2466 108),(R (R Z7665 u55 55) u119 119),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3417⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R Z5096 u50 50),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨Z1765,Z6833,Z1765,Z1765⟩,Z2803,Z3689⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4124,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1206,Z5662,Z1206,Z1206⟩,⟨(R u57 Z2067 57),(R (R Z7051 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3142 121)⟩,⟨⟨Z509,Z4556,Z509,Z509⟩,⟨(R u27 Z1404 27),Z6185,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R (R Z7270 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3292⟩,⟨⟨Z707,(R (R (R Z4807 u8 8) u50 50) u72 72),Z707,Z707⟩,⟨(R u27 Z1559 27),Z6706,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R (R Z7725 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3489⟩,⟨⟨(R u91 Z980 91),Z5348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1828 52),Z6873,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2901,Z3762⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4268,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1245,Z5770,Z1245,Z1245⟩,⟨(R Z2168 u98 98),(R (R Z7126 u55 55) u119 119),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3194⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4640,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),Z6232,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2376,Z7344,Z2376,Z2376⟩,Z3313⟩,⟨⟨(R Z747 u16 16),(R (R Z4856 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1598 91),Z6736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2646 u119 119),Z7795,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3569⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z5403 u50 50),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1891 101),Z6909,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2937 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z5452,Z1109,Z1109⟩,⟨(R u37 Z1960 37),Z6986,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z406,Z4396,Z406,Z406⟩,⟨Z1356,Z5982,Z1356,Z1356⟩,⟨(R u108 Z2259 108),Z7171,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3247⟩,⟨⟨(R Z640 u5 5),Z4716,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1515,(R (R Z6486 u55 55) u119 119),Z1515,Z1515⟩,⟨Z2435,Z7396,Z2435,Z2435⟩,Z3373⟩,⟨⟨(R u80 Z813 80),Z4917,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1650,Z6773,Z1650,Z1650⟩,(R Z2777 u38 38),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u82 82),Z5587,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7026,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u108 Z3090 108)⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨(R u91 Z1388 91),(R (R Z6094 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z7239,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3274⟩,⟨⟨Z688,(R (R Z4766 u8 8) u72 72),Z688,Z688⟩,⟨Z1540,Z6610,Z1540,Z1540⟩,⟨(R u80 Z2471 80),Z7679,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3437⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),Z5155,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,(R u52 Z2870 52),Z3713⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,⟨(R Z1224 u8 8),Z5700,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2117,Z7059,Z2117,Z2117⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z522 27),Z4576,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),Z6198,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z7282,Z2329,Z2329⟩,Z3298⟩,⟨⟨(R u80 Z711 80),(R (R Z4823 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1570 27),Z6713,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7771,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3496⟩,⟨⟨Z995,Z5370,Z995,Z995⟩,⟨(R u52 Z1837 52),(R (R Z6881 u55 55) u119 119),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R Z2908 u116 116) u119 119),Z3811⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4300,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1252 u72 72),(R Z5841 u50 50),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2195 u44 44),Z7142,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3198⟩,⟨⟨(R u80 Z592 80),Z4660,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1499 u85 85),Z6264,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2380,Z7362,Z2380,Z2380⟩,Z3317⟩,⟨⟨(R u80 Z753 80),(R (R (R Z4862 u8 8) u50 50) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1621,Z6742,Z1621,Z1621⟩,⟨(R u52 Z2656 52),(R (R Z7806 u55 55) u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3578⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5412,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z6916,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1113 18),(R Z5467 u50 50),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1973 37),Z7003,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z429,Z4436,Z429,Z429⟩,⟨(R u27 Z1365 27),Z6018,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),Z7179,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3262 u119 119)⟩,⟨⟨Z665,Z4726,Z665,Z665⟩,⟨Z1520,Z6512,Z1520,Z1520⟩,⟨Z2449,Z7652,Z2449,Z2449⟩,Z3380⟩,⟨⟨(R u80 Z822 80),Z4959,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6778,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2783,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,Z5593,Z1182,Z1182⟩,⟨Z2054,Z7035,Z2054,Z2054⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z485 u2 2),(R Z4532 u50 50),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1393 91),Z6126,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z7259,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3278⟩,⟨⟨(R u80 Z698 80),(R (R (R Z4793 u8 8) u50 50) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1545,(R (R Z6622 u55 55) u119 119),Z1545,Z1545⟩,⟨Z2475,Z7697,Z2475,Z2475⟩,Z3445⟩,⟨⟨(R u27 Z945 27),Z5313,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z6857,Z1815,Z1815⟩,Z2874,Z3743⟩⟩,⟨⟨⟨Z191,Z4204,Z191,Z191⟩,⟨Z1229,(R Z5741 u50 50),Z1229,Z1229⟩,⟨(R Z2140 u44 44),Z7067,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3173⟩,⟨⟨(R u91 Z548 91),Z4596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z6210,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,(R (R Z7292 u55 55) u119 119),Z2348,Z2348⟩,Z3302⟩,⟨⟨Z715,(R (R (R Z4832 u8 8) u50 50) u72 72),Z715,Z715⟩,⟨(R u91 Z1584 91),Z6720,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7782,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3522⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),(R Z5376 u50 50),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u108 Z1862 108),Z6892,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2929 57),Z3817⟩⟩,⟨⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5851,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),Z7147,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3203⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4668,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1503,(R (R Z6286 u55 55) u119 119),Z1503,Z1503⟩,⟨Z2389,Z7369,Z2389,Z2389⟩,Z3325⟩,⟨⟨(R u80 Z758 80),(R (R Z4872 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1630 u16 16),Z6748,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2666 52),(R (R Z7815 u55 55) u119 119),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3601⟩,⟨⟨(R u21 Z1097 21),Z5417,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1899 101),Z6924,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2945 121),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z5431,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1934 101),Z6973,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z343,(R Z4348 u50 50),Z343,Z343⟩,⟨Z1307,(R Z5860 u50 50),Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z7160,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3208⟩,⟨⟨(R u108 Z606 108),(R Z4684 u50 50),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1508,Z6457,Z1508,Z1508⟩,⟨Z2418,Z7376,Z2418,Z2418⟩,Z3339⟩,⟨⟨Z765,(R (R (R Z4890 u8 8) u50 50) u72 72),Z765,Z765⟩,⟨Z1641,Z6758,Z1641,Z1641⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7841,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4036 u8 8) u72 72),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1137,Z5493,Z1137,Z1137⟩,⟨(R u101 Z1997 101),Z7010,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z455,Z4464,Z455,Z455⟩,⟨(R u91 Z1380 91),Z6028,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z7187,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3267⟩,⟨⟨Z671,(R (R Z4756 u8 8) u72 72),Z671,Z671⟩,⟨Z1528,Z6578,Z1528,Z1528⟩,⟨Z2463,Z7661,Z2463,Z2463⟩,Z3403⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5089,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),Z6826,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,Z2800,Z3666⟩⟩,⟨⟨⟨Z161,Z4112,Z161,Z161⟩,⟨(R Z1199 u119 119),(R Z5641 u50 50),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2062 u72 72),Z7045,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z3136 121)⟩,⟨⟨Z506,Z4546,Z506,Z506⟩,⟨(R u27 Z1400 27),(R (R Z6164 u55 55) u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z7266,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3283⟩,⟨⟨Z704,(R (R Z4800 u8 8) u72 72),Z704,Z704⟩,⟨Z1552,Z6688,Z1552,Z1552⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z7710 u55 55) u119 119),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3463⟩,⟨⟨(R u91 Z971 91),Z5326,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z1822 34),Z6869,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2879,Z3756⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4252,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1238,Z5751,Z1238,Z1238⟩,⟨(R u108 Z2156 108),(R (R Z7116 u55 55) u119 119),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3187⟩,⟨⟨Z567,Z4620,Z567,Z567⟩,⟨Z1470,(R (R Z6226 u55 55) u119 119),Z1470,Z1470⟩,⟨Z2359,Z7338,Z2359,Z2359⟩,Z3310⟩,⟨⟨Z739,(R (R (R Z4843 u8 8) u50 50) u72 72),Z739,Z739⟩,⟨(R u91 Z1592 91),(R (R Z6729 u55 55) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z7789 u55 55) u119 119),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3550⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5400,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6905,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2934 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3996 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1106 18),Z5441,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1941 101),Z6979,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z349 u72 72),Z4362,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1352,Z5871,Z1352,Z1352⟩,⟨(R u108 Z2256 108),(R (R Z7165 u55 55) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u108 Z611 108),Z4700,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,Z6481,Z1512,Z1512⟩,⟨Z2431,Z7389,Z2431,Z2431⟩,Z3353⟩,⟨⟨(R u80 Z806 80),(R (R Z4900 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1647,Z6763,Z1647,Z1647⟩,⟨Z2753,(R (R Z7848 u55 55) u119 119),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z5545 u50 50),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2032 u38 38),Z7015,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z471,(R Z4492 u50 50),Z471,Z471⟩,⟨(R u91 Z1384 91),Z6070,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),Z7233,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3271⟩,⟨⟨Z679,(R (R (R Z4762 u8 8) u50 50) u72 72),Z679,Z679⟩,⟨Z1536,Z6600,Z1536,Z1536⟩,⟨(R u108 Z2467 108),Z7673,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3432⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z5100,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨Z1773,(R (R Z6837 u55 55) u119 119),Z1773,Z1773⟩,Z2804,Z3690⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4132,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1210,Z5670,Z1210,Z1210⟩,⟨(R u57 Z2080 57),Z7052,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z3143 121)⟩,⟨⟨Z510,Z4560,Z510,Z510⟩,⟨(R u91 Z1421 91),Z6186,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z7271,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3294⟩,⟨⟨(R u80 Z708 80),(R (R Z4812 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1560 27),Z6708,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),(R (R Z7730 u55 55) u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3491⟩,⟨⟨Z985,Z5359,Z985,Z985⟩,⟨(R u52 (R u34 Z1830 34) 52),Z6875,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,Z2905,Z3763⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4280,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1248 u72 72),(R Z5774 u50 50),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2170,Z7137,Z2170,Z2170⟩,Z3195⟩,⟨⟨(R Z589 u44 44),Z4644,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1495 u85 85),Z6246,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2377,Z7347,Z2377,Z2377⟩,Z3314⟩,⟨⟨(R Z749 u16 16),(R (R Z4857 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,⟨(R u52 Z2652 52),(R (R Z7796 u55 55) u119 119),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3572⟩,⟨⟨(R u21 Z1051 21),(R Z5404 u50 50),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1892 101),Z6911,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2938 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5457,Z1110,Z1110⟩,⟨(R u37 Z1962 37),Z6989,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z408 1),(R Z4400 u50 50),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1357 u82 82),Z5986,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2260 108),(R (R Z7172 u55 55) u119 119),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z642 u5 5),Z4720,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1516,(R (R Z6487 u55 55) u119 119),Z1516,Z1516⟩,⟨Z2437,(R (R Z7397 u55 55) u119 119),Z2437,Z2437⟩,Z3375⟩,⟨⟨(R u80 Z815 80),Z4919,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1651 80),Z6774,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R Z2778 u38 38) u50 50),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5588,Z1148,Z1148⟩,⟨(R (R Z2037 u8 8) u38 38),Z7028,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z480 u2 2),Z4516,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1389 91),(R (R Z6096 u55 55) u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z7242,Z2276,Z2276⟩,Z3275⟩,⟨⟨Z689,(R (R Z4785 u8 8) u72 72),Z689,Z689⟩,⟨Z1541,Z6618,Z1541,Z1541⟩,⟨(R u108 Z2472 108),(R (R Z7680 u55 55) u119 119),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3439⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u50 50),Z5191,(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨Z1812,Z6853,Z1812,Z1812⟩,(R u52 Z2871 52),Z3716⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4160,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1225 u8 8),Z5734,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u34 Z2122 34),Z7060,(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3155⟩,⟨⟨(R u27 Z524 27),Z4580,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1425 91),Z6202,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z7285 u55 55) u119 119),Z2341,Z2341⟩,Z3299⟩,⟨⟨(R u80 Z712 80),(R (R Z4825 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1571 27),Z6714,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7773,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3517⟩,⟨⟨(R u18 Z1001 18),Z5372,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u108 Z1849 108),Z6882,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z2910 u116 116) u119 119),Z3813⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4308,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1253 u72 72),Z5847,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2197 108),(R (R Z7143 u55 55) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3199⟩,⟨⟨Z593,Z4662,Z593,Z593⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨Z2381,Z7365,Z2381,Z2381⟩,Z3319⟩,⟨⟨(R u80 Z754 80),(R (R Z4864 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1627 u16 16),Z6743,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2657 52),Z7807,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3589⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5413,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1896 101),Z6920,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1114 18),Z5474,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1985 101),Z7004,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),Z4444,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),Z6019,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2264 108),Z7180,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3263 u119 119)⟩,⟨⟨Z666,Z4728,Z666,Z666⟩,⟨Z1521,Z6522,Z1521,Z1521⟩,⟨(R (R Z2458 u16 16) u44 44),Z7654,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3382⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4979,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6820,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2790,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z5597,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2058,(R (R Z7036 u55 55) u119 119),Z2058,Z2058⟩,(R u57 Z3110 57)⟩,⟨⟨Z497,Z4536,Z497,Z497⟩,⟨(R u27 Z1395 27),Z6138,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),Z7260,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3279⟩,⟨⟨(R u80 Z699 80),(R (R Z4795 u8 8) u72 72),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1546,(R (R Z6623 u55 55) u119 119),Z1546,Z1546⟩,⟨(R u80 Z2476 80),Z7699,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3446⟩,⟨⟨(R u27 Z954 27),Z5317,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z6858,Z1817,Z1817⟩,Z2875,Z3746⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4220,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1231,Z5747,Z1231,Z1231⟩,⟨(R u108 Z2144 108),Z7109,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3174⟩,⟨⟨(R u91 Z550 91),(R Z4600 u50 50),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z6211,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z7332,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3303⟩,⟨⟨Z716,(R (R Z4834 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1585 91),Z6722,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z7784,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3524⟩,⟨⟨(R u52 Z1008 52),Z5379,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6893,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u121 Z2930 121),Z3823⟩⟩,⟨⟨⟨Z320,Z4326,Z320,Z320⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5853 u50 50),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),Z7149,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3204⟩,⟨⟨(R u80 Z602 80),Z4670,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1504,(R (R Z6288 u55 55) u119 119),Z1504,Z1504⟩,⟨Z2392,Z7371,Z2392,Z2392⟩,Z3326⟩,⟨⟨(R u80 Z759 80),(R (R Z4874 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1631 u16 16),Z6752,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2667 52),Z7816,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3602⟩,⟨⟨(R u21 Z1098 21),Z5419,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1901 101),Z6926,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2946,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),Z5432,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1935 101),Z6974,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z346,Z4352,Z346,Z346⟩,⟨(R u18 Z1324 18),(R Z5862 u50 50),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2253 108),(R (R Z7161 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3209⟩,⟨⟨(R u80 Z608 80),(R Z4688 u50 50),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1509,Z6459,Z1509,Z1509⟩,⟨Z2427,Z7385,Z2427,Z2427⟩,Z3341⟩,⟨⟨Z768,(R (R (R Z4892 u8 8) u50 50) u72 72),Z768,Z768⟩,⟨(R u80 Z1642 80),Z6759,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u101 Z2732 101),(R (R Z7842 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u8 8) u72 72),Z88,Z88⟩,⟨Z1141,(R Z5494 u50 50),Z1141,Z1141⟩,⟨(R u101 Z1999 101),Z7011,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z459,Z4468,Z459,Z459⟩,⟨(R u91 Z1381 91),Z6054,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),Z7229,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3268⟩,⟨⟨Z676,(R (R Z4757 u8 8) u72 72),Z676,Z676⟩,⟨Z1530,Z6590,Z1530,Z1530⟩,⟨Z2464,Z7662,Z2464,Z2464⟩,Z3412⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5090,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R Z6827 u55 55) u119 119),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,Z2801,Z3668⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4116,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5655,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2063 u72 72),Z7048,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z3137 121)⟩,⟨⟨Z507,Z4548,Z507,Z507⟩,⟨(R u27 Z1401 27),Z6168,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z7267,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3284⟩,⟨⟨Z705,(R (R Z4801 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1554 27),(R (R Z6702 u55 55) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2481 80),Z7720,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3465⟩,⟨⟨(R u91 Z973 91),(R Z5334 u50 50),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1824 52),Z6871,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2899,Z3758⟩⟩,⟨⟨⟨Z247,Z4256,Z247,Z247⟩,⟨Z1240,Z5752,Z1240,Z1240⟩,⟨(R u108 Z2159 108),Z7119,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3188⟩,⟨⟨Z579,(R Z4628 u50 50),Z579,Z579⟩,⟨Z1476,(R (R Z6228 u55 55) u119 119),Z1476,Z1476⟩,⟨Z2365,Z7340,Z2365,Z2365⟩,Z3311⟩,⟨⟨Z742,(R (R Z4847 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1596 91),Z6731,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),Z7790,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3563⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5401,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1889 101),Z6906,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4000 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1107 18),Z5443,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1958,(R (R Z6980 u55 55) u119 119),Z1958,Z1958⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z350 u72 72),Z4366,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1354 u82 82),Z5872,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2257 108),Z7166,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3234⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨Z1513,Z6482,Z1513,Z1513⟩,⟨Z2432,(R (R Z7390 u55 55) u119 119),Z2432,Z2432⟩,Z3359⟩,⟨⟨(R u80 Z807 80),(R (R Z4901 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1648 80),Z6767,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2774 u38 38) u50 50),(R (R Z7852 u55 55) u119 119),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u85 85),(R Z5572 u50 50),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7024,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3052⟩,⟨⟨Z472,Z4500,Z472,Z472⟩,⟨(R u91 Z1385 91),Z6072,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),Z7235,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3272⟩,⟨⟨Z680,(R (R Z4764 u8 8) u72 72),Z680,Z680⟩,⟨Z1537,Z6606,Z1537,Z1537⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7675,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3433⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),Z5117,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1787 u33 33),Z6848,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2805,Z3691⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z4140,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1216,Z5685,Z1216,Z1216⟩,⟨(R u121 Z2093 121),Z7056,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z511,Z4564,Z511,Z511⟩,⟨(R u91 Z1422 91),Z6187,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z7280,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3295⟩,⟨⟨(R u80 Z709 80),(R (R Z4819 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1565 27),(R (R Z6710 u55 55) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R (R Z7732 u55 55) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3493⟩,⟨⟨Z989,Z5366,Z989,Z989⟩,⟨(R u34 Z1831 34),(R (R Z6876 u55 55) u119 119),(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R (R Z2906 u116 116) u119 119),Z3764⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4288,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1249,(R Z5775 u50 50),Z1249,Z1249⟩,⟨(R Z2193 u44 44),Z7139,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3196⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4648,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1496,Z6258,Z1496,Z1496⟩,⟨Z2378,Z7350,Z2378,Z2378⟩,Z3315⟩,⟨⟨(R u80 Z751 80),(R (R Z4858 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1608,Z6739,Z1608,Z1608⟩,⟨(R u52 Z2654 52),Z7803,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3574⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z5405 u50 50),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1893 101),Z6914,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2939 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,(R Z5458 u50 50),Z1111,Z1111⟩,⟨(R u37 Z1969 37),(R (R Z6990 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z411 1),Z4408,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1358 u82 82),Z5998,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2261 108),Z7176,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3259 u119 119)⟩,⟨⟨(R Z643 u5 5),Z4722,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1518,Z6498,Z1518,Z1518⟩,⟨Z2438,Z7640,Z2438,Z2438⟩,Z3376⟩,⟨⟨(R u80 Z816 80),(R Z4946 u50 50),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1652 80),Z6776,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R (R Z2779 u38 38) u50 50),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1151 21),Z5590,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2048,(R (R Z7029 u55 55) u119 119),Z2048,Z2048⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z481 u2 2),Z4526,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1390 91),Z6102,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7246 u55 55) u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276⟩,⟨⟨Z690,(R (R Z4786 u8 8) u72 72),Z690,Z690⟩,⟨Z1542,Z6620,Z1542,Z1542⟩,⟨(R u108 Z2473 108),(R (R Z7685 u55 55) u119 119),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3441⟩,⟨⟨Z936,Z5198,Z936,Z936⟩,⟨Z1813,(R (R Z6854 u55 55) u119 119),Z1813,Z1813⟩,(R u52 Z2872 52),Z3719⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4168 u50 50),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1227 u8 8),Z5735,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u34 Z2134 34),Z7065,(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),Z4584,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z6204,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,(R (R Z7290 u55 55) u119 119),Z2342,Z2342⟩,Z3300⟩,⟨⟨(R u80 Z713 80),(R (R Z4826 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1572 27),Z6715,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R Z7774 u55 55) u119 119),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3519⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z5373,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1851,(R (R Z6883 u55 55) u119 119),Z1851,Z1851⟩,(R Z2911 u116 116),Z3814⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4320,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5848,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z7144,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3200⟩,⟨⟨(R u108 Z595 108),Z4664,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1501,Z6282,Z1501,Z1501⟩,⟨Z2382,Z7367,Z2382,Z2382⟩,Z3321⟩,⟨⟨(R u80 Z755 80),(R (R Z4869 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1628,Z6745,Z1628,Z1628⟩,⟨(R u52 Z2664 52),Z7809,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3595⟩,⟨⟨Z1095,Z5414,Z1095,Z1095⟩,⟨(R u101 Z1897 101),Z6921,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2943 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z4026 u8 8) u50 50) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z5479,Z1115,Z1115⟩,⟨(R u101 Z1986 101),Z7006,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z437 65),(R Z4448 u50 50),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R (R Z6022 u55 55) u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z7182,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3264⟩,⟨⟨Z668,Z4732,Z668,Z668⟩,⟨Z1525,(R (R Z6526 u55 55) u119 119),Z1525,Z1525⟩,⟨(R (R Z2460 u16 16) u44 44),Z7655,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3384⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5000,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6821,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2792,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5602 u50 50),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2059 u72 72),Z7041,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z3112 57)⟩,⟨⟨Z498,Z4540,Z498,Z498⟩,⟨(R u27 Z1397 27),Z6158,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),Z7262,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3280⟩,⟨⟨(R u80 Z700 80),(R (R Z4796 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1547,(R (R Z6624 u55 55) u119 119),Z1547,Z1547⟩,⟨(R u80 Z2477 80),Z7700,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3447⟩,⟨⟨(R u91 Z964 91),Z5320,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,(R u52 Z2876 52),Z3747⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4232 u50 50),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1232,Z5748,Z1232,Z1232⟩,⟨(R u108 Z2147 108),Z7112,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3178⟩,⟨⟨(R u91 Z557 91),Z4608,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,Z6214,Z1446,Z1446⟩,⟨(R Z2353 u38 38),Z7334,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3304⟩,⟨⟨Z717,(R (R Z4836 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1586 91),Z6725,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2597 52),(R (R Z7785 u55 55) u119 119),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3525⟩,⟨⟨Z1021,(R Z5384 u50 50),Z1021,Z1021⟩,⟨(R u37 Z1879 37),Z6898,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121),Z3833⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4340,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5854 u50 50),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R (R Z7150 u55 55) u119 119),Z2222,Z2222⟩,Z3205⟩,⟨⟨(R u80 Z603 80),Z4672,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1505,Z6290,Z1505,Z1505⟩,⟨Z2395,Z7372,Z2395,Z2395⟩,Z3327⟩,⟨⟨(R u80 Z760 80),(R (R Z4885 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1632 u16 16),Z6753,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2700,(R (R Z7817 u55 55) u119 119),Z2700,Z2700⟩,Z3603⟩,⟨⟨(R u21 Z1099 21),Z5421,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1902 101),Z6929,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2947 57),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25433 ok25433)
