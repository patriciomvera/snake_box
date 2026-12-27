import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s33940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178881) (lf 57349) (lf 57349)) (node (lf 6509813785) (lf 1144039659006836836) (lf 6509813785) (lf 6509813785)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 16779141346) (lf 8117450174931155845132) (lf 16779141346) (lf 16779141346))) (node (node (lf 13355901063) (lf 878304192388087836) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 954873081829687368) (lf 7315234853) (lf 7315234853)) (node (lf 14966972559) (lf 98415821029390) (lf 14966972559) (lf 14966972559)) (node (lf 8389615675) (lf 990869991937769486) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801122323) (lf 900827139401121836) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 8265042151815214858270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253227720) (lf 7382859827) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3260681) (lf 8117450182627737239578) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 1035935129564659776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 8412724198492798189612) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 8191237149027105013768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227973) (lf 103361475870780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 107215269789760) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 1026904287588679704) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 9372063005305799114848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 999876091680899084) (lf 2023669) (lf 2023669))) (node (node (lf 7379454313395251101828) (lf 1144021518205829148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123585039) (lf 1144039659342381156) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 882803943590625306) (lf 1744981) (lf 1744981)) (node (lf 70926889492573) (lf 7231862348601457147924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136316053) (lf 1026916381881040942) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 7084387486198430908456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 630578723212591112) (lf 14832853147) (lf 14832853147)) (node (lf 3195157) (lf 84670986158106) (lf 3195157) (lf 3195157))) (node (node (lf 1946329101) (lf 1035937878545055816) (lf 1946329101) (lf 1946329101)) (node (lf 106115557138605) (lf 9297969756748374245422) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 74774173548552) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 107760730341444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 139651064135806) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1008893187614048286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 891811141637423112) (lf 13490512009) (lf 13490512009)) (node (lf 8121131093) (lf 8117261024846317568014) (lf 8121131093) (lf 8121131093))) (node (node (lf 774698310208405636) (lf 1116999920575774750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417361) (lf 9371657643955939688476) (lf 1417361) (lf 1417361)) (node (lf 16443416725) (lf 103362079850556) (lf 16443416725) (lf 16443416725)) (node (lf 70927023726687) (lf 8191237155624174780436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10671546515) (lf 1035926879670681652) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 9298167911833444024360) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 7305577260705321746440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3195173) (lf 8191246171619522560036) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 1117009268907638868) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592315) (lf 9298023803242437673012) (lf 4362592315) (lf 4362592315)) (node (lf 125909249589412) (lf 6936642381429482881036) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293535) (lf 120954869874780) (lf 3293535) (lf 3293535)))) (node (node (node (lf 7231862348606289805445) (lf 1026904287253135384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825541129) (lf 1116988374764159022) (lf 3825541129) (lf 3825541129)) (node (lf 1925315) (lf 891811141905858572) (lf 1925315) (lf 1925315)) (node (lf 16443416757) (lf 846754802519474190) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731956873) (lf 1008898684836642856) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 8412616103305648078876) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101255881) (lf 135802840268868) (lf 15101255881) (lf 15101255881)) (node (lf 14167680482238421467232) (lf 81371243315220) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 12416393365) (lf 1026927929907249210) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 7084360466799689891884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 7231862342004387381256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 8191237177614407335996) (lf 3506485) (lf 3506485))) (node (node (lf 122606218076311) (lf 1026943873429831776) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 8412724209487914467392) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 6936714439023520940044) (lf 8121016361) (lf 8121016361)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 83572548526104) (lf 155655) (lf 155655)) (node (lf 6510092317) (lf 1135033559263707238) (lf 6510092317) (lf 6510092317)) (node (lf 11953940559313576148996) (lf 9150620998433449492552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517228) (lf 882782501369053196) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 22541666164743) (lf 900827138327379996) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538124849165) (lf 1117002668415320136) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843401) (lf 98415821193230) (lf 1843401) (lf 1843401)) (node (lf 16980599019) (lf 78072708431886) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 1026927928967725100) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515687) (lf 7379472340983537303592) (lf 1515687) (lf 1515687)) (node (lf 1117015867118911640) (lf 12013535342) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3195149) (lf 882790197950447642) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 1135014321366990912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570745373) (lf 9371954890327439704108) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 8117459179931387346952) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 116561319952468) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 711654512695427100) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486430125394151096454) (lf 9372063007504822370404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007219) (lf 5682263785514463297550) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 864777999202385950) (lf 1155211) (lf 1155211)) (node (lf 104465350049934) (lf 1135043455203901560) (lf 104465350049934) (lf 104465350049934)) (node (lf 51132995510293) (lf 1112496871106445348) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658288700) (lf 738671709997269012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957885309074) (lf 1135014320159031342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 9297996775047603634216) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 6936615357632695353352) (lf 16846119067) (lf 16846119067)) (node (lf 3375385) (lf 8117414159328276348964) (lf 3375385) (lf 3375385))) (node (node (lf 6241361933) (lf 1135017070347386952) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 9298023799943902789678) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 5682236762817187397644) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 990900777055387718) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 756688309610414104) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 900812294115098664) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 98415418392584) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517))) (node (node (lf 1216014782356905990) (lf 774711504212951080) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1581201) (lf 9150341751067296202780) (lf 1581201) (lf 1581201)) (node (lf 12618104422856248672278) (lf 103366106546236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1148555360443547838) (lf 8117459186528457113620) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9298185926231953539112) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 666607519023661064) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326245) (lf 8191345250811324891172) (lf 3326245) (lf 3326245))) (node (node (lf 846763051944411276) (lf 1144030866671910996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228341807) (lf 9298185932829023305780) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3178857) (lf 122054381518942) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 12416524453) (lf 1026919680751468596) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 98415686811660) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 8117450176030667472910) (lf 974951) (lf 974951))) (node (node (lf 1187981) (lf 1116985075893731368) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430052505) (lf 135802974470214) (lf 14430052505) (lf 14430052505)) (node (lf 3227907) (lf 7231862351899992031258) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 9297996777246626889772) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451415) (lf 738665112927502344) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 8117459208518689669180) (lf 3424567) (lf 3424567))) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575999) (lf 9371954901322555981888) (lf 8657575999) (lf 8657575999)) (node (lf 6778593321) (lf 8191093036038052151308) (lf 6778593321) (lf 6778593321)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 92368641548328) (lf 548883) (lf 548883)) (node (lf 1297089473536032792) (lf 1135043454868357240) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 954873085387358340) (lf 9372081006510169096264) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438291503) (lf 891789699415851020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9740205152082650513412) (lf 1008913529384468508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 1026943870007279712) (lf 12684992677) (lf 12684992677)) (node (lf 123159128375440) (lf 1112496870032703508) (lf 123159128375440) (lf 123159128375440)) (node (lf 17114816731) (lf 6936669407425293664276) (lf 17114816731) (lf 17114816731))) (node (node (lf 83418980840616371454885892) (lf 1135014320024813612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 9150359772062875484200) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 6051162634893771505672) (lf 8255152219) (lf 8255152219)) (node (lf 3326221) (lf 8191345245313766752282) (lf 3326221) (lf 3326221))) (node (node (lf 4093878299) (lf 954873085252239432) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899516968988) (lf 9371972904725949218860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838173) (lf 891787501600555016) (lf 8657838173) (lf 8657838173)) (node (lf 3342663) (lf 8191345268403510935620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 125353990381668) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 864776900026302492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 1112466082901360648) (lf 4899528773) (lf 4899528773)) (node (lf 2056419) (lf 7305577264003856629774) (lf 2056419) (lf 2056419))) (node (node (lf 147336437276676) (lf 954870333990141982) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433769) (lf 9297969744653746339864) (lf 1433769) (lf 1433769)) (node (lf 12544308438262509764628) (lf 135800692768804) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139105067049149) (lf 7305757411287486660628) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237015) (lf 900818890849321012) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 9371810772940340330536) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 8190993954647226564616) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244315) (lf 846766898489557028) (lf 3244315) (lf 3244315))) (node (node (lf 51131384569877) (lf 963886877818667092) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 9150620984139798331438) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693605) (lf 7305550241306580729868) (lf 7315693605) (lf 7315693605)) (node (lf 3195229) (lf 999907977518104646) (lf 3195229) (lf 3195229)))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1116985076229275688) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 806229005090111500) (lf 876611) (lf 876611)) (node (lf 16712114405) (lf 8191093037137563779086) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600770206283894702214) (lf 864783496760524840) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 483379) (lf 7084324429206577840156) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 1112497972765573188) (lf 14967038151) (lf 14967038151)) (node (lf 70927023841345) (lf 891794098670321684) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1677893641) (lf 878307492936286266) (lf 1677893641) (lf 1677893641)) (node (lf 4228341787) (lf 9371981909726180720680) (lf 4228341787) (lf 4228341787)) (node (lf 139103053717661) (lf 7231817306008113594376) (lf 139103053717661) (lf 139103053717661)) (node (lf 3244331) (lf 999889284478255140) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651824268) (lf 1026938375871692886) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575611) (lf 8412616119798322495546) (lf 12953575611) (lf 12953575611)) (node (lf 135255434215590) (lf 6051225687487578062860) (lf 135255434215590) (lf 135255434215590)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 1144021517937393688) (lf 4764852231) (lf 4764852231)) (node (lf 3959808045) (lf 1135009370343440442) (lf 3959808045) (lf 3959808045)) (node (lf 7449862223) (lf 135799082172428) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 882783600880680974) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 1144006673658003496) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239449) (lf 135802974634054) (lf 15101239449) (lf 15101239449)) (node (lf 3416479) (lf 738675008532152346) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426501156891) (lf 954868683447631936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860085) (lf 9150449846254446313516) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 7305757404690416893960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178813) (lf 891816088902877244) (lf 3178813) (lf 3178813))) (node (node (lf 999903581552459926) (lf 1144037459110920259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559225) (lf 9372081002112122585152) (lf 12953559225) (lf 12953559225)) (node (lf 1621351947657871400) (lf 7231970430594467725324) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 95667176431662) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1144052853146370172) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 990868891218182156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 110512261111941) (lf 1116999920441557020) (lf 110512261111941) (lf 110512261111941)) (node (lf 103365704188044) (lf 1144037460319125600) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 98416223698964) (lf 14430150867) (lf 14430150867)) (node (lf 9372081034554964132026) (lf 8191048004439824875540) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 117110136283283) (lf 900827139535339566) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023615) (lf 9297942731852075089960) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 8117197971152999383048) (lf 8255135771) (lf 8255135771)) (node (lf 3260687) (lf 999883786920116250) (lf 3260687) (lf 3260687))) (node (node (lf 51129237069845) (lf 1008916280780783688) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 9298276000423524368428) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843421) (lf 990866693402886152) (lf 1843421) (lf 1843421)) (node (lf 3260747) (lf 999906876664299588) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 136352529252472) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1134992877669023772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 846751500763291656) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 666610817558544398) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1008913529518686238) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953428137) (lf 9371954879332323426328) (lf 12953428137) (lf 12953428137)) (node (lf 16443482325) (lf 891816092325429308) (lf 16443482325) (lf 16443482325)) (node (lf 139104999932092) (lf 846758101188575252) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 5838725143) (lf 1008905281906409524) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 9298059825442386935848) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 5682263782215928414216) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178785) (lf 882795694166409252) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 1026937272601968724) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697948) (lf 8264979113515059462196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 639588120282644492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342685) (lf 999920070803832924) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 1035922481959714860) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 846775145632071692) (lf 1794255) (lf 1794255)) (node (lf 16980549845) (lf 7231970431693979353102) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 954855489308098600) (lf 79724190736521) (lf 79724190736521)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 107764152893508) (lf 15101255893) (lf 15101255893)) (node (lf 70926889590881) (lf 990873290472652820) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10268893333) (lf 963872584167505978) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 8412499018511429255212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616763703452) (lf 693629116653715464) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3440943) (lf 90168544296996) (lf 3440943) (lf 3440943))) (node (node (lf 2080563215) (lf 1135024766928781398) (lf 2080563215) (lf 2080563215)) (node (lf 12819325087) (lf 9150611983537613340730) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 8191048000041778364428) (lf 8121016421) (lf 8121016421)) (lf 3162479))) (node (node (node (lf 13355786375) (lf 774704907143184412) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354530) (lf 1035933477075992640) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1827023) (lf 1112492471583473678) (lf 1827023) (lf 1827023)) (node (lf 136905708437688) (lf 891790800135438350) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403094675) (lf 878304193461829676) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 9298275991627431346204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950537) (lf 120958292443228) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 8191201130125690634266) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 1008913531800387648) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 8486403088396713525292) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 846751504118808584) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 990895280705208380) (lf 3350935) (lf 3350935))) (node (node (lf 2080612377) (lf 1117018061242564708) (lf 2080612377) (lf 2080612377)) (node (lf 1614019) (lf 8412724213885960978504) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 846753703007846412) (lf 8255283307) (lf 8255283307)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3211649) (lf 155653) (lf 155653)) (node (lf 6510092319) (lf 1144039662764933220) (lf 6510092319) (lf 6510092319)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 8191237151226128269324) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13356032135) (lf 864776899690758172) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 963880281084444744) (lf 4094009357) (lf 4094009357)) (node (lf 1695945) (lf 78073312411662) (lf 1695945) (lf 1695945)) (node (lf 8523833451) (lf 999877189850349582) (lf 8523833451) (lf 8523833451))) (node (node (lf 29139004497941) (lf 1008900883859898412) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123072213014) (lf 9371846796239801221150) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 12013387884) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3293449) (lf 8191237158922709663770) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 1116998270033264704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661785629) (lf 8486511174787770613804) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 882780301003620360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260741) (lf 103362683830332) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204359) (lf 109960827592776) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1116976280136253464) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 9372081019704308629600) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056437) (lf 76973196804108) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793297612932) (lf 756691608145297438) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 1117019161089736806) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 1112511164086730778) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889492541) (lf 7305649324896429572116) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 117110136283269) (lf 1116988374428614702) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 7379535391378320605224) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 5460875831733246869512) (lf 16846151899) (lf 16846151899)) (node (lf 3227925) (lf 84670986174490) (lf 3227925) (lf 3227925))) (node (node (lf 4093878293) (lf 1117002668079775816) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138589) (lf 7084387489496965791790) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789603) (lf 74775381508104) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 107760730357828) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 702645114081869848) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 1026907586123563038) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 98415418376200) (lf 13490512009) (lf 13490512009)) (node (lf 8121131061) (lf 693632415188598798) (lf 8121131061) (lf 8121131061))) (node (node (lf 774704907479523466) (lf 1134993976845107230) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953395345) (lf 7379454319987958022172) (lf 12953395345) (lf 12953395345)) (node (lf 121510330671253) (lf 103361475477555) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457138711704186634747966) (lf 882786898073387028) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14429642899) (lf 1116991672963498036) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9371954888128416448552) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 8117233999950018412552) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3227941) (lf 891802893421166628) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 1135023663659057236) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 8412616116499787612212) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 7231790286609372577804) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 120954869891164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 1026927927625547800) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 837768496401563700) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 1112497969007476748) (lf 1925339) (lf 1925339)) (node (lf 9298276040562678857908) (lf 846754802653691918) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1187983) (lf 1008913530189774888) (lf 1187983) (lf 1187983)) (node (lf 64325255864341) (lf 8486403079600620503068) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 107764153057348) (lf 16711950551) (lf 16711950551)) (node (lf 14167680482238421270592) (lf 81372451274772) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 12416393353) (lf 1116994971498381370) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 7305649318299359805448) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 882808888305942588) (lf 3522869) (lf 3522869))) (node (node (lf 105014032031887) (lf 1035951068926492768) (lf 105014032031887) (lf 105014032031887)) (node (lf 9371810785588751483038) (lf 8486511185782886891584) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6912811049) (lf 7231862344203410636812) (lf 6912811049) (lf 6912811049)) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 85771571781660) (lf 286727) (lf 286727)) (node (lf 6510092313) (lf 1135033563021803622) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 9298194951023394340936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 8117459182130410602508) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 40134926082057) (lf 954848892238331932) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 1135017066924834888) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101141137) (lf 1112473780288176148) (lf 15101141137) (lf 15101141137)) (node (lf 16980599003) (lf 78073916391438) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 1116987274916986924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515671) (lf 8264916056523206393896) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 5239505895649074839560) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8117459189826991996954) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1144019867797536832) (lf 1286173) (lf 1286173)) (node (lf 95507501207548606221221916) (lf 8486529189186280128556) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 8191246156226359771144) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211591) (lf 891820485607211076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 123154967126112) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 756690508969213980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 9372081021903331885156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056439) (lf 6051198666989325418510) (lf 2056439) (lf 2056439))) (node (node (lf 1171595) (lf 878307491057238046) (lf 1171595) (lf 1171595)) (node (lf 11745468585) (lf 1144050654458658936) (lf 11745468585) (lf 11745468585)) (node (lf 64327672045589) (lf 891811143516471332) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 738671710131486740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7822230218758660702340) (lf 878304193998700596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 8265006128515753967656) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 7231763262812585050120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 8191201135623248773156) (lf 3408153) (lf 3408153))) (node (node (lf 6241624093) (lf 1144024265844047944) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 9371846805035894243374) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806341) (lf 6051171644292049518604) (lf 6778806341) (lf 6778806341)) (node (lf 3490135) (lf 990900778263347270) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 774702708119928856) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 1008898685172187176) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 98415418540040) (lf 1646729) (lf 1646729)) (node (lf 7852564533) (lf 7231862345302922264590) (lf 7852564533) (lf 7852564533))) (node (node (lf 1216014783430647814) (lf 878296496611885096) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 864786797510852752) (lf 9297915703657241051164) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 12618104419007622332438) (lf 103362683920444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204243140798) (lf 8191246162823429537812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7895918115861830975622) (lf 1144013270727770164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 9371972902526925963304) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 666607520231620616) (lf 139103322218709) (lf 139103322218709)) (node (lf 3375401) (lf 990882085223497764) (lf 3375401) (lf 3375401))) (node (node (lf 990878240020267148) (lf 1008923973604081750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341883) (lf 9298194940028278063156) (lf 8523341883) (lf 8523341883)) (node (lf 7449927751) (lf 666609717912698892) (lf 7449927751) (lf 7449927751)) (node (lf 3309929) (lf 8590835820) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 1134990678310223896) (lf 4764803079) (lf 4764803079)) (node (lf 11342749833) (lf 1035926880006225972) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 135799082156044) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 8191237152325639897102) (lf 974935) (lf 974935))) (node (node (lf 1187977) (lf 1116999921246863400) (lf 1187977) (lf 1187977)) (node (lf 93091568007182266614972436) (lf 9371909845535072895004) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 108859033698355) (lf 16711868569) (lf 16711868569)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1144021520219095098) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311931) (lf 7379562415175108132908) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 738665113061720072) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506487) (lf 8191246184813662093372) (lf 3506487) (lf 3506487))) (node (node (lf 122608365592719) (lf 1135030260728823904) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575929) (lf 8486529200181396406336) (lf 4362575929) (lf 4362575929)) (node (lf 8120770601) (lf 738667311950757900) (lf 8120770601) (lf 8120770601)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 107213659177000) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 9372081014206750490710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538450182222) (lf 891789700623810572) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 79791760605869319544422404) (lf 1026906486276390940) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 1035951069262037088) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 1112497969544347668) (lf 5839167571) (lf 5839167571)) (node (lf 17114816699) (lf 7231817312605183361044) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371656237060) (lf 1144008872681259052) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 9371720700947792756776) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 6936606350433440595976) (lf 6241869851) (lf 6241869851)) (node (lf 3162383) (lf 990876587665358874) (lf 3162383) (lf 3162383))) (node (node (lf 6241361947) (lf 963880280748900424) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187765) (lf 9150620983040286703660) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321437) (lf 8191345235418162102280) (lf 15101321437) (lf 15101321437)) (node (lf 3162443) (lf 990899677409542212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 125357412974692) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 900805697045331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 806222407751811080) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 8117234003248553295886) (lf 2056403) (lf 2056403))) (node (node (lf 147337511018500) (lf 963857191004717086) (lf 147337511018500) (lf 147337511018500)) (node (lf 12953444497) (lf 9298023787849274884120) (lf 12953444497) (lf 12953444497)) (node (lf 14832804051) (lf 90167335870500) (lf 14832804051) (lf 14832804051)) (node (lf 139104664395965) (lf 8117414150532183326740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080579607) (lf 900827139937992756) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 8412616109902717845544) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605909) (lf 639585921125171208) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 9371981913024715604014) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564549) (lf 8117206980551277395980) (lf 7852564549) (lf 7852564549)) (node (lf 3244381) (lf 108859034009670) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1134999474738790440) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1112473779751305228) (lf 876635) (lf 876635)) (node (lf 16712114389) (lf 738668411462385678) (lf 16712114389) (lf 16712114389))) (node (node (lf 7600842263877932630150) (lf 878307491728326696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 417827) (lf 7379472334386467536924) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 990899682174271556) (lf 14967038103) (lf 14967038103)) (node (lf 70927023808609) (lf 8191345242015231868948) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3825410069) (lf 900822189384204346) (lf 3825410069) (lf 3825410069)) (node (lf 8254873627) (lf 9298275998224501112872) (lf 8254873627) (lf 8254873627)) (node (lf 1135030266232520916) (lf 7305604282303086018568) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3260715) (lf 999889284612472868) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 1035945571368353878) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9150485882748046737466) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 7231817308207136849932) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 711654512359882780) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577880981538) (lf 900825488254632000) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6375989263) (lf 98415686975500) (lf 6375989263) (lf 6375989263)) (node (lf 2023639) (lf 8117459183229922230286) (lf 2023639) (lf 2023639))) (node (node (lf 5570207763) (lf 1144021519011135528) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 9371954881531346681884) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852233) (lf 120958292426844) (lf 16711852233) (lf 16711852233)) (node (lf 3449251) (lf 738675008666370074) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930962) (lf 954870336271843392) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064438813) (lf 9298023798844391161900) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 8117414143935113560072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277117) (lf 8191345264005464424508) (lf 3277117) (lf 3277117))) (node (node (lf 999903581552459918) (lf 1144037463741677664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 8412670170690432434248) (lf 106115624304824) (lf 106115624304824)) (node (lf 1621361843396739112) (lf 7305757406889440149516) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 107214464483380) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 9150621011627589025888) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1007733) (lf 990868892426141708) (lf 1007733) (lf 1007733))) (node (node (lf 92919001391241) (lf 1134992877333479452) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1035953268285292644) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 81371847311380) (lf 14698586323) (lf 14698586323)) (node (lf 2072701) (lf 693635713723482132) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 963865987097739310) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 6862999535715749363752) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 8190984947447971807240) (lf 14967087323) (lf 14967087323)) (node (lf 3293455) (lf 999883787054333978) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025421) (lf 1026930675532202056) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 9372062976718496792620) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 999873891315466248) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 999906876798517316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 138548129915004) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1144000076923781148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 846775145363636232) (lf 13490512069) (lf 13490512069)) (node (lf 1728691) (lf 666610818766503950) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1026927928028200990) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417385) (lf 7895918118056491204636) (lf 1417385) (lf 1417385)) (node (lf 14832803989) (lf 1112510066856788028) (lf 14832803989) (lf 14832803989)) (node (lf 1139548161054572732) (lf 846758102396534804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 9371846801737359360040) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 6051198663690790535176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3211553) (lf 882795694300626980) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 1026937276360065108) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 9297996781644673400884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 639588121490604044) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162463) (lf 999920070938050652) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074183301) (lf 963853892469833752) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 1135001673762045996) (lf 2751782921) (lf 2751782921)) (node (lf 1925327) (lf 1112492471449255948) (lf 1925327) (lf 1925327)) (node (lf 16980549813) (lf 7305757407988951777294) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956877) (lf 954870334661230632) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 135802840252484) (lf 14430150857) (lf 14430150857)) (node (lf 70926889590849) (lf 999880488385232916) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10268893321) (lf 1008908580441292858) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 9150368781461153497132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232471708) (lf 693629116787933192) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375413) (lf 90168544313380) (lf 3375413) (lf 3375413))) (node (node (lf 6375596047) (lf 1144031962425442390) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 8265042170506912530496) (lf 17114325179) (lf 17114325179)) (node (lf 6913040457) (lf 693631315676971020) (lf 6913040457) (lf 6913040457)) (lf 3211631))) (node (node (node (lf 10134610055) (lf 810733704162213916) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 1116998270368809024) (lf 1417261) (lf 1417261)) (node (lf 1695887) (lf 882803942785318926) (lf 1695887) (lf 1695887)) (node (lf 2056315) (lf 8191345238716696985614) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 864785695783780396) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 9372062967922403770396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101141145) (lf 135804451029084) (lf 15101141145) (lf 15101141145)) (node (lf 3178761) (lf 846761399589240858) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 1026926277485690944) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311925) (lf 9150485875051465343020) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 846751505326768136) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 999902478617788476) (lf 3547567) (lf 3547567))) (node (node (lf 4362330141) (lf 1117018065000661092) (lf 4362330141) (lf 4362330141)) (node (lf 1630403) (lf 8486511190180933402696) (lf 1630403) (lf 1630403)) (node (lf 893035) (lf 846753703142064140) (lf 893035) (lf 893035)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3277185) (lf 286725) (lf 286725)) (node (lf 4362313753) (lf 1117019160754192486) (lf 4362313753) (lf 4362313753)) (node (lf 11953940565910847266882) (lf 9298185943824139583560) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 882782500026875916) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7305658333200028598407) (lf 878307490923020316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 1008916277358231624) (lf 7315365933) (lf 7315365933)) (node (lf 1843407) (lf 135799216373774) (lf 1843407) (lf 1843407)) (node (lf 8523833403) (lf 999877189984567310) (lf 8523833403) (lf 8523833403))) (node (node (lf 46731190542357) (lf 1008913530458210348) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515699) (lf 9371954882630858309662) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 16576790636) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3326217) (lf 882790196608270362) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263818) (lf 1116999922857476160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810925) (lf 9150593961442522431532) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 882780301137838088) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293509) (lf 103362683846716) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335431) (lf 109964250185800) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1134990678645768216) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093634) (lf 9150621013826612281444) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2007267) (lf 76974404763660) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793767399558) (lf 810734803673841694) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419407) (lf 1135033559599251558) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 84669777731610) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926889361469) (lf 8117306064141126238228) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6641530511650192507012) (lf 1116999921649516590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 8412553059507934543912) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 5682236760618164142088) (lf 14967070875) (lf 14967070875)) (node (lf 3277077) (lf 7231970443788607258660) (lf 3277077) (lf 3277077))) (node (node (lf 6241361941) (lf 1117002671837872200) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472885) (lf 9297996778346138517550) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 74775381524488) (lf 15772475619) (lf 15772475619)) (node (lf 3539285) (lf 8191345269503022563398) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 878287699444989976) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1035914785378320414) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 135798813720584) (lf 1646789) (lf 1646789)) (node (lf 8389566565) (lf 693632415322816526) (lf 8389566565) (lf 8389566565))) (node (node (lf 774704907278172292) (lf 1144001176099864606) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581225) (lf 8412471988117571960860) (lf 1581225) (lf 1581225)) (node (lf 9003002017000365523092) (lf 103366106398780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204511772894) (lf 882786898207604756) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 8486529186987256873000) (lf 12416524441) (lf 12416524441)) (node (lf 123709890978005) (lf 8191020976244990836744) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260709) (lf 891802893555384356) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730837) (lf 1135023667417153620) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342687) (lf 122053173543006) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1006706695) (lf 1035911486507892760) (lf 1006706695) (lf 1006706695)) (node (lf 11342766245) (lf 864790094165835828) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 1112510063635562508) (lf 1794187) (lf 1794187)) (node (lf 991351) (lf 846754803861651470) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 1026927928699289640) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 9150485866255372320796) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 1112510067527876678) (lf 15101255833) (lf 15101255833)) (node (lf 3162371) (lf 81372451291156) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 1116999922454822970) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026805) (lf 7084387488397454164012) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 8117306057544056471560) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 882808888440160316) (lf 3359031) (lf 3359031))) (node (node (lf 122606218076303) (lf 1035951072684589152) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 8121000009) (lf 7305649320498383061004) (lf 8121000009) (lf 8121000009)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 107212853870620) (lf 548871) (lf 548871)) (node (lf 1297089471254331416) (lf 1144040758518464614) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 125908377215173) (lf 9371981927318366765128) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441399468076) (lf 8191246158425383026700) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9740061028098481635332) (lf 954870333855924252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 1144024266179592264) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646737) (lf 738671710735466516) (lf 1646737) (lf 1646737)) (node (lf 16980598971) (lf 78073916407822) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 1116999921515298860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 8412490009113151242280) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 5460866824533992112136) (lf 6376104027) (lf 6376104027)) (node (lf 3260685) (lf 891797395863027738) (lf 3260685) (lf 3260685))) (node (node (lf 1946378261) (lf 1144021520621748288) (lf 1946378261) (lf 1946378261)) (node (lf 95509714830349899919622172) (lf 9150611975841031946284) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338141) (lf 891787500258377736) (lf 6510338141) (lf 6510338141)) (node (lf 3227975) (lf 891820485741428804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 123154966773827) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 774704907478728732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 16576790579) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023651) (lf 6936642382528994508814) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 900806796221415454) (lf 1269899) (lf 1269899)) (node (lf 1433773) (lf 1144052853481914492) (lf 1433773) (lf 1433773)) (node (lf 12544308438262509879364) (lf 90167201652772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852565098911132447113276) (lf 738671711339446292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822230220957683957892) (lf 864790093830291508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 9150449844055423057960) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 7305550239107557474312) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 846766897147379748) (lf 3162395) (lf 3162395))) (node (node (lf 33537050976269) (lf 1144024264971190339) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 8486529190285791756334) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162520101) (lf 6936615359831718608908) (lf 59930162520101) (lf 59930162520101)) (node (lf 3539287) (lf 999907976175927366) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 810731505138958360) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 1026913083681701928) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 806222408020246540) (lf 745551) (lf 745551)) (node (lf 7852433461) (lf 7305649321597894688782) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014783430770703) (lf 810740301231980584) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 135802303545404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70927023841401) (lf 891794097328144404) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1253401) (lf 1144021519816441908) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9150620980841263448104) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 6051225685288554807304) (lf 123709890928797) (lf 123709890928797)) (node (lf 3162411) (lf 990882085357715492) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873428) (lf 1008923977362178134) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 8265006138411358617658) (lf 4228243487) (lf 4228243487)) (node (lf 61029808365639) (lf 666609718046916620) (lf 61029808365639) (lf 61029808365639)) (lf 3178861))) (node (node (node (lf 1543626759) (lf 1135014318682636312) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 1135006071808557108) (lf 12416524425) (lf 12416524425)) (node (lf 7449731143) (lf 76973196337164) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 882783599538503694) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1134999474403246120) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 8486511165991677591580) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239497) (lf 108863664537670) (lf 15101239497) (lf 15101239497)) (node (lf 3293443) (lf 8117306067439661121562) (lf 3293443) (lf 3293443))) (node (node (lf 10404224882845128286226) (lf 900825487919087680) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504365) (lf 8265006130714777223212) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364353055) (lf 738665114269679624) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522871) (lf 891816087560699964) (lf 3522871) (lf 3522871))) (node (node (lf 855771350710796430) (lf 1135030264486920288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575997) (lf 9298185939426093072448) (lf 8657575997) (lf 8657575997)) (node (lf 1621361843396968520) (lf 738667312084975628) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3539315)))) (node (node (node (node (lf 9518817198302440767492) (lf 94567664803884) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 303139) (lf 1144050654123114616) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 9150612004428334268512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 8191345237617185357836) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9740205152083657170950) (lf 1026927927893983260) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12684992653) (lf 1117015862554853472) (lf 12684992653) (lf 12684992653)) (node (lf 5704933395) (lf 98416223682580) (lf 5704933395) (lf 5704933395)) (node (lf 16846250171) (lf 7305604288900155785236) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516071190675) (lf 1144021519279570988) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564839) (lf 8264925063722461151272) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 7231754255613330292744) (lf 6376087579) (lf 6376087579)) (node (lf 3211535) (lf 990876587799576602) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 963880284506996808) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 9298194935630231552044) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 990866692060708872) (lf 15101321437) (lf 15101321437)) (node (lf 3195211) (lf 990899677543759940) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 126456924602470) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1026906486611935260) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528713) (lf 666607519627640840) (lf 4899528713) (lf 4899528713)) (node (lf 2056371) (lf 8191020979543525720078) (lf 2056371) (lf 2056371))) (node (node (lf 147337511141389) (lf 963877533244899358) (lf 147337511141389) (lf 147337511141389)) (node (lf 1581231) (lf 9371846792941266337816) (lf 1581231) (lf 1581231)) (node (lf 14295916741) (lf 98417297440804) (lf 14295916741) (lf 14295916741)) (node (lf 139105000128732) (lf 8191201126827155750932) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1677910023) (lf 954862086377865268) (lf 1677910023) (lf 1677910023)) (node (lf 8120639513) (lf 8486403086197690269736) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 639585921259388936) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293467) (lf 8117450188125295378468) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 1008922874092453972) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 9298276001523035996206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778560549) (lf 8190993956846249820172) (lf 6778560549) (lf 6778560549)) (node (lf 3277149) (lf 108860241969222) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 900814493138354220) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 806234502648332300) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16712114357) (lf 738668411596603406) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842271574581174410) (lf 900812293779554344) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 417811) (lf 9297933718055750565916) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 1112510067393658948) (lf 14430036119) (lf 14430036119)) (node (lf 70927023808577) (lf 990873289130475540) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10330428896601853558792) (lf 900827140340645946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 9372080988917983051816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 8117261021547782684680) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3309867) (lf 999889285820432420) (lf 3309867) (lf 3309867))) (node (node (lf 2080595983) (lf 1117010364661170262) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 9371846811632964010042) (lf 17114341567) (lf 17114341567)) (node (lf 135255433986214) (lf 7305604284502109274124) (lf 135255433986214) (lf 135255433986214)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160048162) (lf 1008911879311720512) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731087) (lf 135799082319884) (lf 7449731087) (lf 7449731087)) (node (lf 2039929) (lf 891790798793261070) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 810742500255236140) (lf 1812127763) (lf 1812127763)) (node (lf 134702859460773) (lf 9150611967044938924060) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 135804450865244) (lf 14295834777) (lf 14295834777)) (node (lf 3514795) (lf 7231970438291049119770) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 963875882702389312) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860077) (lf 9371810775139363586092) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 8191201120230085984264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309885) (lf 990895279363031100) (lf 3309885) (lf 3309885))) (node (node (lf 999903581552427150) (lf 1035953267949748324) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 9371900862525073948744) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8117414146134136815628) (lf 1925227) (lf 1925227)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 102264246198330) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 702645114417414168) (lf 29139809902627) (lf 29139809902627)) (node (lf 98530627489893313900199942) (lf 9371981940512506298464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 999876090338721804) (lf 1007699) (lf 1007699))) (node (node (lf 6198790635083801870468) (lf 1135014318951071772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468943) (lf 1117018061578109028) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 135799619043348) (lf 14430134419) (lf 14430134419)) (node (lf 70926889607277) (lf 693635713857699860) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 117108525703317) (lf 1008901983371526190) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023591) (lf 7084360464600666636328) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 630578721870413832) (lf 14832853203) (lf 14832853203)) (node (lf 3326223) (lf 999883788262293530) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069837) (lf 1026930679290298440) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 9372080991117006307372) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181475939) (lf 999873891449683976) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 999906878006476868) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 138551552508028) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 864777999537930270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 846751504722788360) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056518695862450) (lf 6051225688587089690638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 1035914785042776094) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953428113) (lf 8264852999531353325596) (lf 12953428113) (lf 12953428113)) (node (lf 16443416773) (lf 999902483382517820) (lf 16443416773) (lf 16443416773)) (node (lf 139104597278908) (lf 7305793440084505690132) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10671562903) (lf 1026919680415924276) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 9298122875837170237480) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 6936642379230459625480) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3277089) (lf 882795695508586532) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 1035944475614822484) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 8265006135112823734324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134155788370116) (lf 5682263784414951669772) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211615) (lf 999920072146010204) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221666949) (lf 1008889888743620632) (lf 13221666949) (lf 13221666949)) (node (lf 3825541157) (lf 900815592649981998) (lf 3825541157) (lf 3825541157)) (node (lf 1695883) (lf 882803942651101196) (lf 1695883) (lf 1695883)) (node (lf 16443547861) (lf 8117414147233648443406) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956877) (lf 963862688562855976) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 107759522054195) (lf 16711868629) (lf 16711868629)) (node (lf 70926889394241) (lf 999880488519450644) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 1008913531397734458) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 9371729710346070769708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 693629117995892744) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7305793462074738245692) (lf 3391797) (lf 3391797))) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 8486403099391829803072) (lf 12819226783) (lf 12819226783)) (node (lf 6913040425) (lf 693631315811188748) (lf 6913040425) (lf 6913040425)) (lf 3244399))) (node (node (node (lf 11208351879) (lf 878300893853155356) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 1135012668878323776) (lf 4094009381) (lf 4094009381)) (node (lf 14966972615) (lf 891811142040076302) (lf 14966972615) (lf 14966972615)) (node (lf 8523849851) (lf 990869990595592206) (lf 8523849851) (lf 8523849851))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950489) (lf 122057804054622) (lf 16711950489) (lf 16711950489)) (node (lf 3211529) (lf 846761400931418138) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 1026927930309902400) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221912093) (lf 9298059827641410191404) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 7305793433487435923464) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178821) (lf 999902478752006204) (lf 3178821) (lf 3178821))) (node (node (lf 6509813789) (lf 1135032459752079460) (lf 6509813789) (lf 6509813789)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 846753704350023692) (lf 7449960547) (lf 7449960547)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3309953) (lf 548869) (lf 548869)) (node (lf 6509797401) (lf 1117019164512288870) (lf 6509797401) (lf 6509797401)) (node (lf 11953868501719538221060) (lf 9371972920119112007752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639370194860933164) (lf 882782500161093644) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1122313) (lf 900805696709787676) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 1035937875122503752) (lf 7315234829) (lf 7315234829)) (node (lf 1695889) (lf 98415821045774) (lf 1695889) (lf 1695889)) (node (lf 17114833147) (lf 999877191192526862) (lf 17114833147) (lf 17114833147))) (node (node (lf 46732801155093) (lf 1026915282369413164) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 7084324435803647606824) (lf 1564857) (lf 1564857)) (node (lf 1117015867253129368) (lf 12013535340) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3178765) (lf 882790196742488090) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1135012668542779456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 882780302345797640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3342661) (lf 8117459212916736180292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 116557897359444) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1143997877900525592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 9298276031209849946212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007251) (lf 76974404780044) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793767399556) (lf 878300893987373086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819226767) (lf 1144040758854008934) (lf 12819226767) (lf 12819226767)) (node (lf 64327672045637) (lf 882803944261713956) (lf 64327672045637) (lf 64327672045637)) (node (lf 68726792364093) (lf 8191093040436098662420) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822122132367603810436) (lf 1135002772938129454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 9150422822457658785832) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 6051171642093026263048) (lf 14698569883) (lf 14698569883)) (node (lf 3293461) (lf 7305757420083579682852) (lf 3293461) (lf 3293461))) (node (node (lf 4093878285) (lf 1135017066589290568) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 8486367060699206123566) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 5460875833932270125068) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 990900776921169990) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 711652313336627224) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 783718703803252776) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 74774173081608) (lf 13490495625) (lf 13490495625)) (node (lf 8389566549) (lf 693632416530776078) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 1384593) (lf 8486258964412544385052) (lf 1384593) (lf 1384593)) (node (lf 1761367) (lf 103362683437107) (lf 1761367) (lf 1761367)) (node (lf 140204511772862) (lf 882786899415564308) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 14429708439) (lf 1135006071473012788) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 9150611973642008690728) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 666607518889443336) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309861) (lf 891802894763343908) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730829) (lf 1144030862913814612) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 9298167918430513791028) (lf 8523358271) (lf 8523358271)) (node (lf 134155788124324) (lf 8117234002149041668108) (lf 134155788124324) (lf 134155788124324)) (node (lf 3514795) (lf 122054381502558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 1116976279800709144) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 900818891184865332) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173398139018) (lf 999897532962947084) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1040503) (lf 7305793436785970806798) (lf 1040503) (lf 1040503))) (node (node (lf 9731940489) (lf 1035935127954047016) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 9371846795140289593372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 108863664521286) (lf 16711868617) (lf 16711868617)) (node (lf 3195139) (lf 6936714446720102334490) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1135009370007896122) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 8412553061706957799468) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 8191093033839028895752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 882808889648119868) (lf 3408183) (lf 3408183))) (node (node (lf 122608365592731) (lf 1117015862219309152) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592317) (lf 9298167925027583557696) (lf 4362592317) (lf 4362592317)) (node (lf 8120999977) (lf 8117306059743079727116) (lf 8120999977) (lf 8120999977)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 86871083409438) (lf 286739) (lf 286739)) (node (lf 1297089473536049180) (lf 1144040762276560998) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1026937276696404162) (lf 9298276015816687157320) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076833839) (lf 891789699281633292) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9740205143286557491204) (lf 1008892087766876188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723149) (lf 1135024763506229334) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843345) (lf 882803943187972116) (lf 1843345) (lf 1843345)) (node (lf 17114816747) (lf 6051225691885624573972) (lf 17114816747) (lf 17114816747))) (node (node (lf 83418980840616371656237074) (lf 1135001673426501676) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564851) (lf 8486276985408123666472) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 5682227753418909384712) (lf 6241869907) (lf 6241869907)) (node (lf 3293453) (lf 891797397205205018) (lf 3293453) (lf 3293453))) (node (node (lf 1946378253) (lf 954873081494143048) (lf 1946378253) (lf 1946378253)) (node (lf 95509714816837451367415836) (lf 9298185928430976794668) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838175) (lf 891787500392595464) (lf 8657838175) (lf 8657838175)) (node (lf 3293511) (lf 891820486949388356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 123158389719136) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 783712106733486108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 806221308240166920) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 7231790287708884205582) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 954849991749959710) (lf 1155085) (lf 1155085)) (node (lf 12953444521) (lf 6420178589958019465240) (lf 12953444521) (lf 12953444521)) (node (lf 12544308438262509879316) (lf 98417297424420) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792886373586534460) (lf 7231970434992514236436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7822230220957885309060) (lf 878307492533633076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 9298023796645367906344) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 8117206978352254140424) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195163) (lf 846766897281597476) (lf 3195163) (lf 3195163))) (node (node (lf 51129237020685) (lf 1144024269602144328) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 9150611976940543574062) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637)) (node (lf 3178845) (lf 999907976310145094) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000343173) (lf 864774700667502616) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 1035920282936459304) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 806225706555179020) (lf 876623) (lf 876623)) (node (lf 16980582645) (lf 8117306060842591354894) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961593105864873598982) (lf 878300894658461736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 434227) (lf 6862963500321660567580) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 891820490371940420) (lf 14430134471) (lf 14430134471)) (node (lf 70927023841377) (lf 891794097462362132) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1677910025) (lf 864793392365174842) (lf 1677910025) (lf 1677910025)) (node (lf 4094124059) (lf 9298194933431208296488) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 6936669400828223897608) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195179) (lf 990882086565675044) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873420) (lf 1026938372113596502) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 135255434215622) (lf 666609719254876172) (lf 135255434215622) (lf 135255434215622)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 1143997877564981272) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 864793392700719162) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 98415686828044) (lf 5302181903) (lf 5302181903)) (node (lf 2089207) (lf 882783599672721422) (lf 2089207) (lf 2089207))) (node (node (lf 1543675923) (lf 1135014319756378152) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9150593952646429409308) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950549) (lf 108863664685126) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 8191093043734633545754) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033204142098) (lf 900827140743299136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 8412580083304722071596) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 7231970428395444469768) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3359035) (lf 891816087694917692) (lf 3359035) (lf 3359035))) (node (node (lf 999886538786652302) (lf 1144037459983581280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575613) (lf 9150620994035402981440) (lf 12953575613) (lf 12953575613)) (node (lf 1621361843396968488) (lf 738667313292935180) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 107213927612460) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1144050657881211000) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9298185957018279116896) (lf 1630279) (lf 1630279)) (node (lf 13503584176538449985582) (lf 990868891083964428) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9740205152083657170948) (lf 1116978478823964700) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 1135030261064368224) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 81371242848276) (lf 6107619411) (lf 6107619411)) (node (lf 16846119099) (lf 8117261028144852451348) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 900815592314437678) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 8412499016312405999656) (lf 1564823) (lf 1564823)) (node (lf 6107586587) (lf 7305541231908302716936) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 990876589007536154) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025429) (lf 1008916277022687304) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187741) (lf 9371981911925203976236) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 990866692194926600) (lf 1843423) (lf 1843423)) (node (lf 3244363) (lf 990899678751719492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 136349106659448) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 1035913685866692636) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899512329) (lf 806234502379896840) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 666610817424326670) (lf 1859795) (lf 1859795))) (node (node (lf 1206988891270258692) (lf 1008893187278503966) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 14832804037) (lf 98417297588260) (lf 14832804037) (lf 14832804037)) (node (lf 139105000128700) (lf 846758101054357524) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5838675991) (lf 963869285632622644) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 9150485872852442087464) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 639585922467348488) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326235) (lf 8191237164420267802660) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186389) (lf 1008922877850550356) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 7084387492795500675124) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 639588120148426764) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293533) (lf 108860241985606) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11074117765) (lf 954846693215076376) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1026915282704957484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 1112479277309526028) (lf 1695939) (lf 1695939)) (node (lf 16980549861) (lf 738668412804562958) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842271574514024582) (lf 900827139132686376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 7084333436405832597532) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 1112511166905303108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023611969) (lf 990873289264693268) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84122774184073) (lf 954870335869190202) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393243) (lf 7084333445201925619756) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 8191047997842755108872) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326251) (lf 90167336337444) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 1135024763170685014) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 9298167921729048674362) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 8117261023746805940236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 756690508633669660) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965370924) (lf 1026926277821235264) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695943) (lf 846775145766289422) (lf 1695943) (lf 1695943)) (node (lf 16712114361) (lf 891790798927478798) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9150620974244193681436) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711852185) (lf 120953661784115) (lf 16711852185) (lf 16711852185)) (node (lf 3547567) (lf 8117414153830718210074) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 1008911878976176192) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 8412616112101741101100) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 846751503984590856) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326269) (lf 990895279497248828) (lf 3326269) (lf 3326269))) (node (node (lf 8191210140077751713934) (lf 1035953271707844708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 9371909869724328706120) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 8191201122429109239820) (lf 7449976939) (lf 7449976939)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 105562781081664) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 900803498022076440) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9298276029010826690656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395718072385586) (lf 999876090472939532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7379382255801213173892) (lf 1144000076588236828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 1135032460087623780) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 135799619190804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889607261) (lf 6936714443421567451156) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 99516071190661) (lf 1008913530592428078) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023575) (lf 9297969753449839362088) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 630578722004631560) (lf 16846135515) (lf 16846135515)) (node (lf 3178773) (lf 84669778198554) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569883) (lf 1035937874786959432) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 7084360467899201519662) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 999873892657643528) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 107759522381892) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 139647641542782) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 900806796556959774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 882803942382665736) (lf 1646791) (lf 1646791)) (node (lf 2007157) (lf 7231817309306648477710) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 1116979578335592478) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581229) (lf 8412426952121298173980) (lf 1581229) (lf 1581229)) (node (lf 14295802005) (lf 1112511166368432188) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 8117450179329202356244) (lf 2089087) (lf 2089087))) (node (node (lf 10268893319) (lf 1026927929504596020) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 8412724196293774934056) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 7231790284410349322248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3326241) (lf 8117459195324550135844) (lf 3326241) (lf 3326241))) (node (node (lf 121508719730843) (lf 1117009265149542484) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 8412580087702768582708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134155788370084) (lf 6051198665889813790732) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277151) (lf 120953661915228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 1026916382216585262) (lf 2751766537) (lf 2751766537)) (node (lf 1794243) (lf 1112496869495832588) (lf 1794243) (lf 1794243)) (node (lf 16443547829) (lf 8191201123528620867598) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956873) (lf 963877533915988008) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 107764152909892) (lf 14430150809) (lf 14430150809)) (node (lf 70926620958785) (lf 999880489727410196) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10268876937) (lf 1026922978950807610) (lf 10268876937) (lf 10268876937)) (node (lf 1126003273486450842) (lf 6862999537914772619308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034775) (lf 6936714436824497684488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8117450201319434911804) (lf 3424565) (lf 3424565))) (node (node (lf 87421577519247) (lf 1026943869671735392) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9371846814931498893376) (lf 17114325167) (lf 17114325167)) (node (lf 8121016393) (lf 693631317019148300) (lf 8121016393) (lf 8121016393)) (lf 3260783))) (node (node (node (lf 13355835527) (lf 837755301926486044) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 1144019868133081152) (lf 3020201997) (lf 3020201997)) (node (lf 13893165199) (lf 78072573747214) (lf 13893165199) (lf 13893165199)) (node (lf 8389615723) (lf 990869990729809934) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 900814492802809900) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8412490003615593103390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711753881) (lf 122057804071006) (lf 16711753881) (lf 16711753881)) (node (lf 3227913) (lf 7305793443383040573466) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 1035933476740448320) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311917) (lf 9371846803936382615596) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 8117450172732132589576) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195205) (lf 999902479959965756) (lf 3195205) (lf 3195205))) (node (node (lf 4362330137) (lf 1135032463510175844) (lf 4362330137) (lf 4362330137)) (node (lf 1859779) (lf 9371954905720602493000) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 7305793435686459179020) (lf 909419) (lf 909419)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p33940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171a191c66d10ca19e4191834906860c1c47480210032028c4ac84dd12ea272c36e86d713ae40f44ed49598cda19e419e834906160c1c05680ab005a00a400c812b0a0610444ac8939136a21744cb81070266022c69f8c35116d256633686790692140c19e834306160c1c05680ab133e2564496884d0dae04cc4a590531149256600c802d082200a43368679067a0d24095834306160c1c05680ab12b225c4427896d020e04cc0458c8d115130d661a81f692b300640168411005219b433c833d069204ac1858307015a02ac36b8959026640ec4579053138d40ee05680ab0266041c81e89ab118a022c646c1f71a7e30d6268906e933f00a400c812b08ca02b405590490aa604cc48d8c35020e267c4c388c30dae07dc2bd8a18933f1b7429a899f12d930d64e186dd12e1246e4a386dd1259219647486510caa219449b893d09ce17a449848658056195400c8651047e194c32788e908ca00a4010886509ce138c27580a30aa604ac81d891b13a726e42f4898e9237246c111886113fa266c0838535133f022c6a1491b923621842f488529237041c7528d3b0a6a022c4d348bd90de1b3c43548658c9e188c33688e913ae21944e586dd0d9e25d483889da90cb19444e782230ca626c40158655003208fc014802109fa13e4095885b0146264c083808b1a750c8e1a183490646137427785c792ea216c10589ca8647171c1a483430646215c4d8897109c6082c4da45c7867a0d241a1884d125a24dc271820b12710c8e0148019067a0d24095834311d200ac010832312b2041c2e384e7014630d4045825f1046323416082388b8f0c2c18380ad015625d40ff81ed11650c8e1a18309060e23a405585c712ea22f419182470552246a2e3c8e90b8e006433b8343005a139c208886512da17a44bd891d8b3e16f2432c01900420d2427380a309c623a42e38959020e00a419e812b06160c24183866d08ba02b4055802d123a18c42e9902503ee082c4cb9075116d171e2e3802900320cf41a4812b06160c1c05680ab209607dc432491d860e0c14056836109c623a44ac83090156082c4ad8323048e0aa448e495986920d0c183866d109e216c271895390ba412436b903d10dd171e12485c70646254c45ec307060a02b44ac83610d261a344ed86d113ad2196010801910ca274c45e810709ce028c4cf907581164182825c02900320cf41a4812b005a0084825886513a6041c27384d1014610444cf9073811634fc837c4311a81412e12485c70646254c1858307060a119422e80ad015625641b0869303da161a4a9c307060a02b427384e30bc6265c4a986d706c21a4c4d545c7868625d427385e312d90c8e32682cf069219dc191802d00320f041b283030eca1be43ad82e905ce041c10d822310b6218427384110b8d23a6474866d20de238483988d12096193c33c834904162122839d06f11c219b41a186790c46193c47686cf11e241c61ea86c6a0df123c408506d84a61752835c64f0cf141a61ea868720cf04ec36450658756073a831c635064104ee232845d015a02ac016802b004200642bf813b03d9418605680ab1a4635140ee8d38a0770064016841310ba26d44ef8939132e100c111903aa0bf040c74f505d83da15fa82dc1a91b7941660c781931b8d415605680a920aa34e282bc4191d9d41560c78d0ca0a715ec0fb505193ce119422e8983203e1b7433790509fa70b647e9505194221a1c36286c707c215fa827c2d90cde1a4c31e504d853a363a47ac8f50442087c49e48f5920e088c47a42fb85ae0bea17fc2d705fd412e47688d10dba2382824c85d10d61b74427480981162022823c15f014541165088a150da2260a7e9c6931fa5410e14390418bf6182281fc7fd0f4d40f634386c69a2302a468882871ad140ee0458d60a073043481bc7830e4b1f8439250358a42060a17cc2d705f11af635e86230d7140ce16c868d06bd40c632b86bb205f18c42df4b3185b20d622d3c6590d75094633882510b4e17422e0c5c10c4a171a596cb3116561b4c596502d8cba16f2815c3d50d9140a602b9010a04f02a402a80bea04b134421347cba01a16bc3c285f10ddf1bbc3e550238fa21e063f78780899b19ac266502180aa070c05f475980b2104a151c2a306061d643f8876888530fec21440c181520164060501f942a279c36b8982a03b0a4c060501b849e175209dc13d027615fc232803481a702ac069501984a6167c2e8501791aa17844cf50158156034406980a1013e051c1ee83451fa93fde21a8ff6a02715dc0f8501181520302807c7f30e9940361fa85af007e1022375c0b30e161bac3c08408a01716bc30350098e1a401e3f087b4a00b0fd42db8408a0070fd42db804b0811400601e8fff84be02423aac6ef0ea93ff602583f5081208bc7fdc7850e8f1f0c3a3474f8fea1d3a7fcc0cb1fc73f8c3a74fdf80863f7c0594ff780d602427fac7f70fd11e263f987889fe71d043fa86fc9fe30c0c3ad87fd0ec93fbe13580a09fdb1d343f987069fd701c40654fd787c21a1c7eb4fe98e0e1c4e3f987129fcf1fcc3964fe58e5e3f8e3fa87149fc31f543e1870e9fbf08ac7eec70b0e871fbc3a14fdb88f6034a7ecc49309913f5e33785790d913f56338824f06413f4e1ed836086bb0f6c349835c9fa3094c2eb4fcf849e17427e6c0810859) (ReplayFast.packedGroup 6 0xf840f948f583ee0fbc44b811b10ce412c0e2859913ce23d4829c20b130523d64f3833707e60f4c47a504b83ee0fbc44b869f134602b405481cf07620e8c50889830dba12244f3504983fe22fa1f7c1f70d3e268c13189bf11d2119405680a9005200640c59049024e057c27d84e913ce155429b904b1bae163c10481a71e22260c77b83ef0275412e0c78d190322097c6fa82f31bcd41260c5826308ca271c0fb869f1346098c4df80ad0152328c502903b834206346eb4a05815a02a45024ca3815a02a429b89e709f6219c0828c8da0b2416a502d0591d2d276e23280ad0152072c0e483b10aa51a7e0fb88e904c61a7a4e9c465138f16642aa49758b32154a4a0c5e912370c8c4fc469f885e006401684110bd227e432f83238bc62474502426385ae07dc474845d015a00b4010832309da13644d184270bc62814131891b0d3e258c496c3d106b1246e1c989630d3f19c42f489f920da272c49183150d3d098e0fb88e9064613644ea84ed13461174010802d084e13c4433808b0bc62814338866b026e19844c1891b142a1b441e38a1120da152c491824704c61ad23a5c5e913f1098e33883310c621a342e9896306120b4418187650df21ca43a5815504c603fc10d82fe923707dc47484d909da268c22e8021005a109c2f18a050ce2246c36386310b9d246e33883150ba90c8e33082d703ee23a44f3832313aa19cc26d84991346246c4c1901f0dba2844343863d0bc617a4502859f13f1246e0fb832313aa137c43389e710b628443678a1507aa22f447ac201117d22f605680ab028e414a42dc3370cc20b5c45e432383ee279c16b846508ba02b42638323063218ac33783610afa285480f89630d9e158c5088ca3074a0d3c65f432383ee279c33082d706460cdc42d8a150d9e284445ec3a505fa12ec35e485b87aa1b1c34989630d3e0ad4491469f866e0fcc1d0827112150c8e263905083ef07dc19188e90d3e0fa449c866d10b619e41838343125a246c36b903d1295216e33686230c9e246c4a386cf20e2252a34fc3e9098e1174016802109f2109c49885e31282171c2f4893c8b8f19b432889cb061219e21f4c66d0caa0cf433c41f78646131c33688e908ba00b401580290042006416f81f70cf219443298415047e0fa427e84f90256028c21389d30d3e21842e3899a8d3f088c2f48853020e3a842d78ea887d300ac16f80190cda07dc33c8651047e194c327863f0c4623a419183e90d3e216c4e186cf20e2271a42dc8e9064619b40fb86790c7e1944327865300560b7c00c823f0d3e0fa423285530c460c9c2638029117a27f43678a0107aa1b2409d812b10c2216c15f88f4917b11942a984c70cda17a445e84ff134e1b3c4d583d520cd22f6111832705be00a400c812b10b641c445e485b859e19ac09b810705d63a943ad858b0df2323234fc4650aa600b400c8415064e0b7c167866b005226d44ef89eb0926088c2f4899709fe04ac42e810705d63a94750875b0d3e16ac3f343e9864e0b3c335885b12ea26d44ef89eb04460dec173875d0de21cac2f4899709fe412409b810702aa0fa449b497590b61b744fe820b209213fc2f489a690b711942a9802d0032105416f802912e225dc4bd8987044614d479a840312da13fc0959049020e3a920fbc8e905be0c8c33584c70cda119422e80ad015600a400c8305060e0c2c1a18677069207dc27c84f30256216c4ba897112ee213c3268107026e40ec4a7904b1316276c4b8864d12ee11940568553130e14d474b905d86a224da825c66b079624da81dc0ad06c21a3434989870d9e262a4bac4c7005a00a4232849f06160c1c182866b12ea04dc10589b50c9a041c82586312076256c346904f13d61b444f7503b8c9a19ac81d504b815a0d844ad903b878224da3f3c6f90fce187a646c7a71fb130d681f872892eb119422e80ad015630d242dc323098e11940fb84f309f20d241a1830b060e23a4193866d08ba02b4055897510b630d6824885d0dae21bc4edc68720ba1b2242dc307064e216c09b82cf0cd602b4249864d020e0554394872b0df21bc43d3875d0f423f6417484af06c60d942c58b3112b525d6335897112ee213c249864d020e04dc0aa87290e561be437887a70f423f642c584ae92a726c4395480986120c1c36386310ba107de1a4834306120c1c19184c70cda23a422e802d0042109c0fb84ef1012254c2f1897512fe272c2f4897a92eb1174010802d084e25d24e5c59f0ba525d618485d50416278a4a9c96d0416265a404c953109d07de19184c7004200641a480a3068623a416f80290256140c0fb885710a625644238975091e20224d8c7f70eb925d64ba90610212210c05680a9133f16640e54975815a02a42c981cb1086042482a495986160c1c05680ab03d907de00c802d082207dc42d8970915f1a4c364485b86160c1c05680ab03fe07b445741f7826e131c22e8021005a109c1858307064e19ac05680ab0c9a041c839896d10b6165c0fb88ad078a24de19382cf04be096c7f882ea90cb1be43b2830290b704dc18583070cd602b405581551a4634e439486f90f4e3f642ae81dd03ee22b2191c66d11d21174016802900420064432867906920cf419184ef09c613e40958411136224dc42d84271326028c2e3c10720e50c8e33688650cf20d241a1832309ce)) (q (ReplayFast.packedGroup 6 0x265c4ef85050cba10340fb49438726250a4d1c66f0bd617842f3899713c6277c2cf84230b9d260e4c189ef0d9a27aa4c1c6d90da628624a1c9430db2259c15a8271124d252e0c58263122609ec015801904720ef44a583d10cde1a4c36348e983e60e7c489827b005600641d583a5047223a44a3894b803200a4092898312961b4c42e89a31271252e437894b1347040c10f89409307223c369889e928f19bc1ea903c928302b40548ea51d1e06746df48e983e6238436988f107aa1a1c474491392861b6435e874b859220ea1cfc1f30cea119401480190e961554282839f038a04ac489833707e60f544a08943859220aa4a0c6d3125b0b2441f491391ea24b447a885d12ee27bc1f781ff116d1fe636982bf12250e7e0f9874b08ca154c2aa80ad01520e7c0e4875f87560ecc3fc439f83e619d43a5850508ca154c2aa80ad015207244ed83ab073e23d43af892d8dbe213c4c583ef123b0804454475f84f600ac00c82390cea1414284866511c226d442e89ef12b624e44bb875f0c820fbc10f81070782112445b8d11026624da180c2d706011d2e0f984b3097612dc25c874a91eb1b4c36a897691d323c444bc66f0d8d212e05682d912591e9e16488148e97119405680a90f4e07242ab90330e96225c47a88e91096081c43cc2bf10f1212e15f884a91eb02b405481c912722174447895b02060dbc6e0818f1d21225e05680a90392225a3a5c0ad08ca02a40e485570e96225e16b82fd066e225c474c6d30dbe262c45fc6870d6d225e42e88bf111d1d2e13d80ad08ca02a40e48557206600ac00c82390e96238449c885d111e087c43f905e8e9709ec0158019047202b405481c90e96225a43fc38306da21fa44bc0ad0152072444b88488f4f1bcc2a886b10f4e21244708897840e21da3d3c7a7112e2174481888f075222fe1028976912f1b7c44983a910f2081c4254893909e081c4414867874a0ebc3fcc8fb0dbe240a3d3c27b0f4e0b5c1d2886712ee1b544f7866f0c7a224c3fc82fe912700ac00c823d0b3e17844f1486785ae09ec01580190da61b7c4c5866f0c7a219c17f823d0b3e17844bf48678cde1fe618386c68f4f09ec015801904721d2c3afc5e70b82277a3a5c5e70b82224c10388608de707dc131c8e10db223b2104c9390db2251a0fec1fd13d61b6c4bb41fd8db21b7c4c341f78bc2179c0fb86d913be24744f141f793fa247450441f3815a02a4015801911d207dc1318943059e0c9c3a5852d03e607f42cc89e7041212ec2a884b7039228441b186490dba260c1d38397121608e44b1821f0d020b9c3af86f30ff21ab430185c113f108264f3886708ca02b40548029003204ac2a981c90756414a0fec74b03e6119405680a903fa08240e484f5897625d2104c74b03fa225c0fb82631286284432488e9064e0b3c232836309ea242c10f82e70eb61d8437c86f50f4e1e8c45f85530972082245fc52d015a02ac2c984f109f613940f789bf1346275445f866b092604e42658431095913d60f983a709e9225e232802d003212dc2a984fb082113d60fb81fd14221d2c4c186dd0b32279a0fec1f70e9607cc05680ab0a9e279c0fe83ab1306407c10188bf027a0c8e1f081ec83fb07dc1318943015a40cc4b181fd06ca0db44c182bf121507f60fb80ad03e623a413189430e9602a40e480ff0aa226fc326852d064e0b3c17487610dea1e8c25884af0802124c4ea84e90646268a0f9c74b04c607f40f9420989ea25044d141fd8052006425d812c83e707dc44b874b04c6250c47480ad0156274c25b81f313ce081c0fe820910ce22fc4c1813d062f0f4c0f641f388ba00b4010801909e213b426c88670146268c213810320e507be0f7831703e51d2e0fb8263128602b4054874b11ea072c44b891b0206219c27889e7015a02a42c8903a923702b40548c8d140923d63a581f704c6250c47484bf098223d44d18a151946192c48d4a1591d207dc131874b11ea268c50a846508ba02b405580290032225c09284f109be05644f38eed09be13c48284eed9dda15f40f781fd117d3bb63379068942b250c014801914221924651812509e2137c0b089e70d9e1b7450a89830cde0f541f9813b0d920afc34983bc994703fc19382cf015a02ac05481cf023a0d8c43382e901161d74378872b02aa04c409b813313aa22fc26c81ed07de0f4c80f48f581fe1d2c47481f704c6250c19382cf015a02a40158029003213b427a84db13ce219c09289d5039e19ac09b836311ea0eac1d383971422242c11c89630c92087c174875d0de21cac0aa859120ba3bb247ac4ed09b641423a5c8e903ee098c3a58943064e26fc65180a9015a00a400c812d039e23d450883ab025613a427d9050994702b405481cb112e04246518a0491eb250c4df864d059e02b405480290032412c0e581cf01fe04ac1b184fb09d20ba44f389d50ec214d424986f50f4612ba3a5c1f704c623a40168019134610443a588f51422412c2e0802b0032412411c504b937e250c0148019112e04b408485391409412605680a90522073a47ac8e903ee268c00c802d08220c8e3a58657064522f632b85bd0d3f18c435a43ef87c222f2131c1f7015a02a41f7889711ea072c47a81f707de225c34f89a304c602b405481c913b60ec41d184fb0b2628444c188670da2285482480ad0156) (ReplayFast.packedGroup 6 0x7dc09d4131805a081c0f9802b003223840fe81310bc2179c4f189df0b3e195c2df82bf047104c61038131005a07f423288a910b60e9408d85550d7907f60f9820711c200b409d86870cde17842f389e3062a277a0fbc687122504ee47a8942805b04c417481f3040e00b40fb813b03fa260c1ea83ef056a19bc1a0846508ba02b4055802b00420fcc0f682bf077a0b5c19082570d961b1c2bf863109a2173a09dc159027507de44786d9113504ee104891a805b0ba40f9820703fa260c1ea866f0262098c05680a9005a00640e5811d074207dc20884e902761b2a1d0c66f0c461b1a174c1f3040e11942a984b709721bca103c13103e602b4054820705d2267a195c3db07dd0ba605680ab0b2e07bc27284fb09e203fc08d815f05d21904321893485d30cac00c802d0822199405683a111b2235446e88cd1146124c09c82e90de21ea47ec84cb086a10c40eb8d5085d30b3c05680a90eba1e8417484af06c614b40e743a18656206422e8021005a109c33282cf07420ea41b182e90eb61be43b285eb0bce405c4c988ad133619c44e5813920da091418183cd122d0ea616780ad0152073c29683a905d61d8437a87a3095e17ac2498992875302a410d821f0bd60a6447f43a18bd6263a199c6f70ec50cae199832b11990cd616782e8840f04c427d81f3040e220c43b4207826213ec0f98207066a165c2478359107e1b5443588d086b319bc34386c4866b0cd41ac859912350d661038029003204c4278812d074a0c5e2cc86bc840f0cd409884f103e611942ac820713861b6c4b882c9104d081e0f9813106b213ec18b82070db621aa18bc1f30262246c1ac84fb062e224c366874a873f1fdc3d04317826213c40af8019005a13ec20884e508ba008421382c907aa0fbc20680ad1076203c40e853902d20c5c6aa435991da1b6c46882c910210cd61ac833510ed0d6609884fb03e6220c19ac59904110c5e0568f011e1610cc4114209815a02a4405413183e61ae4098820914321b6c496898a841307cc09886d50d9a1d2c4c342078bd6269a098c20703e600a400c8815113e04c418b820902490c5e2cc88a9109a227c42188491236042442b84ed0bd6214a098c2070b32081c40a889f0f4e0c5c454813106b21d7a098c815062e22a40988207113e1284276839f011624c41ac8886862f081c40a889f005200640928815040e00a400c889f0413216c093413183e60cd440a8207005200641d4889f026203fc092812702aa0e9419b84d907e60f4c1044131840e20540f983350752227c05680ab11520e840aa813102661cac18b88728e5702b405580210032246c82a8593014607bc27082088743081c40a81f3113e02b405580a90e5625640f783d30b260fcc43383a1101706840c681a51bad0e861d0887a8e571cac3d3c48f10151cae081887e875307cc40a82070e561bc43ae886f0c82128419a80290032227c09388a9094200a400c8127015a02ac43c859303de1e9c1d4487f83f222923d3c2cf020e0ba41b1884b057e21fc3d3487989421d7c1678359020e21dc175821f10f121be40a820710de222c44fc54f113d222e0148019024e222c45489350b320d62454c2d7074a0cdc32d82fc90df0e7c0f98815040e152c437889f815a02a4832486f89da21bc441c5eb110d21be276854b0052006442d812506b220662f58930873f205410380ad015200a400c88d90a96219c42d81cf073d205635c820703e6205440c888309da21bc36a88f1112717ac4d5486f90de2342441c0ad015200a400c812702560ec40e7486f89da21ae2f5896c9033205405680ab10d6213c40c88a90b2e07ba435c0a9015a072c36a886f040a227a40ac0ad0156164c2a781ef102a1b5443781ff1189205605680ab03de220c42781f911511ae610388150d71219e424802900320eac1d2839e903302b405481cb10311d7e49a875f10f520660fc8882902b1a1c33785970d891fe633790708d731ae410387f910d6261c0ff840d11851fe610381f30db623442f5848912d91ae610382bf0d72123c40a46b9840e1ae424782b510311ae616486b88ebf041448d46b987aa0fbc138881c881b02b4055857903dd0fbe05682d90d260d821d4c8a503f221ea1d0c1070bd6222c2768886873f0494466887706b3040c48d4209826e04cc459420783e60e7c20682071206082415f81fc8413240c104885d11c200ac01480190d0e1ae435a88670ebe195c49c888f024a08fc4ef810304462502104c98313de082447a4207881a0e7c0f986d911260d6410387f886b323b4464820987521af2103c89307aa07cc36c840d073e1994056833311f6243c43582b5124e091c1f7894b0412081c39486f90eca0c0c1e4896705b20e541ac4207815a02a40aa820701fe072c44d4209815a0b3416782d10412259c1d083589297022c4d3848d10750fbe09b813313ae0fbc46148fb928e224a474c66f2079224e0f986df0da610341cf81fd11f6262c34386b90766224a206c1f311d223d4206894393161b7c4f7440d83e623a40fe839f0cea250c47085eb0bce268c4cb89df0a0a103445e494383e607f434386df1227234433785e10bce25fc4bd83158b3e174418a86c691d30e7c0f9891311d226d436c8943056a249c489894b11360e5c1388966936b07cc474898304c619d42f585e71346))) (q (q (ReplayFast.packedGroup 6 0x10437947cb886e1f2a18ac66b06291fae23e90248fd302a480e440787ea101a205c3f5081510161fa840488130fd420444c98cd613223f0c66b1fb1132e33584ca8d87199c361442187ee108220dc3f70835107e1fb841e85cf0b3c17342eb859e0baa20ec3f708391f1e16c88868ef3120447d46e78fe21b9a3bbc7790eed1d5e3bc87568e931de43a447378ef21cda38ec7790e391e4e3fa8792802b1fd400a47418fea1d023d5c7c70f551e8e3e387a28fb31fdc3f447c38f86201a3bac7c30ee91eee3f088048dd31fbc374478d8fde1e323b4c7f30ed11b963f986e48f371fcc3ec47998fe61eea30fc7ed0c3d1e5e3f5861e88ab1e6422a47958f2e11523c9c79508a91dae3cd84548ed31e4c22a43038ed60c0a373c7690605005637380148ddb1bb400a46e98dd20052372c6e50029272e05680ab03dd24b61fa84370b5e00fc49649c388de3faa4dfc0530825093e338824e936b19c483649ab8cde40aa4d3c0ad2069268e3389018933f19c480d4185815a06120c0c0ad0301061e0568186831302b40c44993886e4032216c3fb085910961fd842481af02ac06b498f87f63f32362c66f0d890d8616c836086bf0b641af4183815a060a24fc3fd093d030e05480c2818b02a406240bd815202f2365c66f0d950bf616b82fc931719c47e845d78ce2175a2e7c6710b9d261e3388fce8ba319c42e845d58ce21752215c3fb0855109e1fd8426881f0fe4207441587f21052209c3f90825035605580d481a302ac068498381563f6a05fc0a9017d135e33984d6908718bc421480b87f2202a454c47b115125fe05490208eb30fe43ac4977894215524b8c6170ae61f7e3ef87bf8fc21efa379c19501e21bcc05b496d8e561bf2375c3f50dd5082623e820892cf11642aa4963854a0c823f1c7c30fc5256e2d489598bf60a1c3e7494f8d82185a10ec21d0215104602983f9096e1124208494b87ee10cc375c2870dd5250603a894092870a1c059494180ee0c8249cc5f70c2d24d62e585ec92630a1c05b492d8812249e8118606814f128405347058ef21c12053c4c7029a140a052c0a5002e029a491c3f9096e017c208491d8d4e14fa3b3c06b107d090e181861f1fea1d9a11dc243003a08ea24dc49b0a55246e40e860a8ef71d5439a476d86061dec3b6472f8fea1cba48bc02f0255244e1fc841091f702ac29281e511f5243e37e87098fea1c22485c3f900be104a481cf5f0d423d9a1aec2d906b923fe4bc898d0da626123dac7b50fc21e0a47dc1830046034247ac6910d9122be5a98b410da62d523a6c8af0e9923c6039804f013923b6443855691c3139c2be48dd94fe29d43698a7a91b3164429f48d58d461a9c740472d8e5a04343f9871e9193005c46446f18b261bc23f4c7e90c3d23460b9800f04f12336012823c9193009411c46eb808a16bc3754721804e119a04bc7f50e41025604b800101291bde80585af0ded231608887238fde1c8a461c0f102e522ce39688af8fe61df2456c4db0afd0d6e16c835a915302ac03980e101a1229603980d901a5228e039804d01b2028239fc7790e7d1f5602287d50165227e1fc80530892104a44dc23f05e20c823eac70f0f861f54805489381e2042a447c03108cd222e0a68126910f1a341ad488387fe18f243fcb2906ca2c7a43dc74d0fe61dc243cc58b0a7d21de178812a90df403c3e6486b889a1d7a433c3f9088e202a3b9c7e10ee51c463bc8710904f1134413485d896e155239ec7e10e791ec63fa87b090b7196435b4857815201cc06c80d090a702b407c9034909f00e4059484d889e20422c3c6730cde161a424c6730cde15f2423c5af0b6a3d5a421c3110c721742404c66f101120fe01c8090907716c41174837831e1ff407886f28e671f843994827869e05c2411c25f1e75204640880b2903f182440ec5850f6d206616e82db0069205605888119fc21822407c7c30faa1822363c0450d8d202e02e84c308211ff602081a101611f3e02080b71fc2181a2c2c7c30fa916062c284590b011e9e22d84630afd1e8633783db115d1b2633786c88f3b0b5c08d833b05f91dfe822877f130e1b344c5477f8daa1b6c50c476f842a3f7a3b2c79d08a91bfe3f786fe881b1fd43e743ef881a25dc1f7885c881b1d94206884e8ecb082c48e435585a20d523b1c30b060e07b233cc51503ba05ba09dc67902751d7e078816e8ebb1ae4059474b8e2a1cae3fa877e8df31e243e646f7a046102237ac70701611bce0b78fe70e0d1b1e36380b08de312ec2aa46c7880e1ae638887790f0d19961fb846f00e2107c06486438f1a1fbc38b46419fd203222e9c15f013d13b6083833488cb1ff43b7440d8406211a1f7c1ff041622da1dec19d1d2507de0fb802d040e0fbc2478359058a0ef21f7c59703ed0ef640f88370daa20fa127c24f0ba50ea66e1818f1d250c5609c84930995098e336906a83ef00b416281f6841313442bf41f7805a082416381f6841300b410380ab04c604ec12b89230656082413882bb12150ba6259863c8553195c35a4263858a00b212bc3df049a0aa2104c963129e1b7c4ad42078cda0d1c83541fd8cae1ada0fbc82b0dbe207a09dc13b203d07ce33683470cf104c63368678805b07cc09886df0da600b410381f7128e23c42f585e10bce26ac5068a010b3e195c22285bc83ef) (ReplayFast.packedGroup 6 0x1b0a604c017004a0902342c0430b6245421aac68506a9300e1d183f2980301fc23f80d289db191c197837b09d92cde03c842709ca027a59ac3df11d11e761d8879c9667300459b8b350bb22cca600cc030bce17846004c0398121774601517381d2030a43cc50d10f145c6021916f851a02ca8b6c001016141a6059800b20d13f7e14685b11fbd45661fb91588be317c4377878ea2d70a4c06247a780ae1fa222dc45b0f4e45a62be83e1112d459e2908554a10f00ec84351658072458e0d480b0a01b403437d453b8e9e1c242fd82870f2602d4059816b000a09e222ac455200e14ea8b0c6e90e15457e14d80d49fd33fa4822515d83a6160a8adc1d501911d263a487d6a2b328342fb8794a2af1ea42645149a292107a3b7c27f0edd45560359061807241828a9c03922a3181c8a7cfe1016545362898792a297010405951498bba3fda8a3c47303b60332802c04b0e9a401237bc3f50ded451629281f4a28711cc28a909d0e3a1d923a5c03f08de10cc4eb874b081108ae10a822aa27f097c89f514181ee0c82508ca110ed544fe01e85b1211e3fcc1154ffb9ff608aa838c46d20e144f63828090a2774094204513992c607a60f480d09ddb3bb43035137809616dc205512ba25640ea89ac07108de03223cac78d0f2944ce3958992a2631354213488b807e101c04784a111151bc628d81c30de144be25f90e0a25b15c42638426a257276c3d751298bf609d2893c1872122060a88fd11f080d1fb623f807908521fb4213512580f20fec22187eaa24706f405f51218952414c88fc7b5207544764e187170f1a283288dc6a10b22150a88cc713222f0a744e151158b4a10b2860d0c1134d005610a8014a2271e643d751118f061e1c39287052217442c086496d809201ac219896ca21f155c2aa8659221b1a2431e510b8012023a884c0f12169441e34983db112d441621b910380ca01244b6d08712da414e0249052a20312040f28856a1ff0a747f550fd8106174421250fb83b6163485350f780d600ec21a90f6a1f3401c22a50f7a10e43d637d90f38f122832878d03b213a1c743dc50ef96aa3f8c4e150ed8c2a43ae3f1871aa1d3019443550e78076019484386fd0df61cbc389886aa1cb07544eb50e3896e438621d8912a1bf040411750dd811a0b7c12c8238a1af01cc06f896304ce435a86dc5930aa5436619090d782ba23c286ac5f70c0d434e0b1815b0641434638487fca19f195c2df50cd88e21da24b1c0d112c6034a865c33b05f94326201897c93d7057c03980df13d5431e28d85930aa9258e1ee8962a18b014403980df1fdd40ee2c6903aa18706e407c8186a183078c23381870d2a0d6a85fc6fd0e12278a85ec2870e2202ca85dc70b0f02264a85cc5f7050e181a85bc30703e142d60eb90b38a2a05ba10ec21d0dc941860d09061210d21de0b088768a3317fc13a45178a2e146425787a30f2d0e7e24984c9095e0e7c3d450b1897e244a7fac51303aa3fd40b7494182ba2502857c025047d05660b0815906413fb62fd828704f23fb405a50ad9fc60332855c05b05f542a60e980c8a14f427410690a58e7a1c62851c713213922b60af88aca08f013c823509981f24262850c08306414276239909c90d7075443580c8a13f03c4086509d83b6032284dc0f9009e426625d815f024d425e218908aa12b01c423781d5031e424e0648fe9016142461ec87c6a11f097c7fb508d80ca023a845c0450b5e422683f80b0a10f054404743538b1614ea1a8c35106a6090a842c6b91431420e392870c883711b42e5841aa10316d4059907f8d72102283ec65f0601065607881950cf141ee13f8b558bfe08545aa50798bca2b2283bc7930f7941d61fc8466a0e317fc3c9501f88da407a836c259012141ae21b90668c8711d44e9412f88de172c14e841f0c86270a094c12f003604a2834c90f107d419e01c825f204225b441f506580b608f40178126a0c3243c058505f835e12a436347278eaa1c9a82ec4a90219416e2189054a0b31c3c38387550e261fca82ac5b50811414e2548406a0a31c1c05b504b9fd202da824c59f0ba1411623a89d4941b11b4506503d8e66115281dc50d0a7940d63c3902b8e2202c280fc5b50862407a812c7890ef940862da84370811407e20485cb0efa1e2420f501d80a612fc7e7501b829a128408650198f121bea7edcfdb2029405e2db82150c1621bc13a4d1180923442376c5850dd94056078819902dd403638980c89feb1ccc38c80c89fd7033c7f182749fb722cc50c4fd9842a09d27e8c65d0b7d3f3e22489129f9b13442124eed8ed21f32651cca304e93a463d7853c9a23181c8118a1899471d5c3b24c8d80b202fa5aac29d04e92d0628687649653144c0b84b1f835e010405b4a7588a614fa2ddc5b90b7618f250cc4a908152856328859f0b7d28463f186148fff3f9c2898a1102dd1b9e37387fe942300443b44a0d8b96107a504c615140b1f8c3c749eb80a227aa4f7c5c90d7e184a4f5c26b0139279e07c818293c700e405849db8bf61da2379c5150de5275e03280c893ab01944e9c29d019523ee03280ca91db11fc03f80d6915b03e409348878b06201e34983db06b520160ee86790fef0024064426784ce09b419047f588fe01fc06847f38196002c13a47f185b223b23f7c48111591fb603990148de7)) (q (ReplayFast.packedGroup 6 0x17a4525522d885e3e7c9168f8b0b9629442f48aa3153a48be2cf85cea45b11dc03c842709ca2a52915c7c50e3a0322914c70f0eaa41ea80cc477193129e680c809294d70b945364a5984fe02ca41fc2c505760ac416382591f423e7c41f8f8b133e172c53c8a592452360c1358f390b822a6c1128a6b07d22a8c36f85e5152612245435229a1ea00dc01c90111c09489600b901094c301cc4c14a5f809a404241fcc011cda11dc7cf883f1b0609ac22080790b8210a44c3862503e60a7452e8a5f0bca298241fcf9f180239b423a825900ca489441f8e05202200dc04886fb244f1c4c4e9522580ca3e7c23a84771f4210bc9038f99213a163c36081db24471c6c38c87e30f7e15cc2ba8453098e184c2e48424907f3e7c41f86fb24431c4c82250f580d610d487a8ff6833f0d3c0cf8172a43f06f48f1521d86720be290dc2f3047147de2ff91f692e3034406981d3053625c290cc48101a1452635385f710292d7e0ed8b5e911f45242044357815a14a41ab888ea40b11bc902521781d21e9a903c59723b92cde225804d01ce11dc59b9206a42b144c0c9816ea42701347e7491d83561634286891ca423069c05b520f9fce403c0b8827303a6457a904c045080d44b628687990e26163484e81db00c644b2902c7890e2601c48c980c9098e46aa833c43700ca419a815c4770b32326621f8490883f01ac20f484d8d3618123f7cc990fde21342088d48993b1654248484d993216644268dcd0fde111423480e9092121363f7844500722134058870f0b0a1fbc64c84b71246103c75585a91dc2113c1468606909b32640c5818f1d3a14842ab869b1dc20a1c4264977831625da3f7cec5193211a42cc87ef1d9e10fc2488c9d1a9244940708edd08e638e264ecc9d08d232642cc843f0922038c71c920308e63b7264ec437007e11a464c8599087e124425084070f0e1c440748dcd12863b823f7cc990b323b14234846f08d638e476e80ab0a363274248842f0896352401f902b09421fbc26d84f3080e07ac2be87850b0a3b14234844f1dca225c77086310d1e16bc81684670c0a27ec36c89e0a05732642358edd0a36113c2a9869b1dc2264c2d79028993b11bc0718e3899333264767846f1c72038c64e50298f0a16143024c9d88d23264767846b1dba165c248842f089635242228ec5193a373401f844f1dc2264c496878704f61c14814908f1d55327676b81a921163b8264cc469193232749028edd08e638e403f902b088203844548429084e034c129814707ba0c8476e84731c7203840b1826d014940ae9028edd08e638e403f8469241240ac6e680dd087e109c26c8490a05748246a48ed7007206a481584a1240a3b7481d8ed6a41b189426252099a92481476e84731c72038c904520b9fe213b2904d2051dba11cc71c807f08d210fc21480d324123b144d1840ea413481476e84731c7211a403f80d3087e10a421b8ed71dca3b843508253134617442d786250c621ad460252078882039c248502ba0561ee2902c3fb08d2134421f87eb084a005c04192030ba218dc312859f08261312901c43f07f61fac04084d10b2e4494900d1eb0a060d240b2443b87f610ec3f551ff80fe47f61fd87eaa3f704e43f044b18a6a191c25850a181024282855c12901f2195419e90ab024d47e60de91668137026c1a28164a3ef1b0430951f5886e35da8f9c51b08fa15f28f8c059082947be225815f0a1147ae21f91ea80d301a4432441d88da10728f6c5b52111245e02d8917048147ae2688500a3d3124c257459b87a60d02121c59b0485479e0c79178a3cb01fc23f842686830d041f9488f911e061a8f1c04d017d478621d840ea3bf20242be50af802e42ba8eec4790921476e0ea816ca3b31c2c3c09021809640828ebc05b02564756017823ea3a707544eb844d02dd47462379192a39f07744eb51cd851202da8e5c54b0cb21ad28e4c579238f0f8436551c5a38a392c2d78e52a38b16d42d88e6ca387071c062437386fa0e0c1b98bb6959f2b3c5b28acd06ca2b425b2cacf06d20dbc5b04b5f80ca40340484acf959e2d7c1bc8b6496d3470c5b98b6306ca2da28e1d1c316ca0dc45b051c386d60dec5af439f8aca0e7a8e0c045016520167f3871308e620128dfc06500e2345a844c0452111050e0a180348283050401a51bd8666187a8ddc07108de033a8dcc0450eba101a8dbc065012146d602d8124a36716bc2d88ca6a3633f9433c514180b604a409382d72281108e26b84230a1119060328640a35f0e3c1c6832505d546b60f288a8a357074c2bf51a9833a144c0b751a7835e45f48d2d0090a794606289853ea1cf01c420f473b81ba02fa39cc18d21cd08360d4820d0e761ce43848713230202c20a2c145027a027a8d1c04522c5468604f80a1049a434a8cfd0070a85467623d8490a3371b042b95199838e0a5406151978e221f928cac34504dd464e038841ca3231a9c2a0518f888a463602c8912a02b144c80a518b8f6a15028c4c7370f71461e3da853ca30b05748c1c2ef0249460600080c8a2ff17ec13c517d808206bc058517b80d610728bcc045016143a60a8818d01e2043438f87131fce43a28bbc017004614840de8187134e03142ab83d9073a1f1a4a9c2eb12a605528bac3e90471454612985d0830b14940c2468b8d121a2c23346c3879e) (q (ReplayFast.packedGroup 6 0x3f7e4fc85950a3600e4032808f210e053475d84bb0aaa06e477e90951ee2280621f84d10a0527f6222880a93f310bc21b84351ece3dc440584b7240527d6217920693bf48247b349cf886e3d9a4dcc4730191266e89e878692f71434866495f886a283249ec2151fbd24860ed90a690c301cc45491a114c1212e2188b371ee11a0634086a89063192c19a445d8aca47ea195c1090a6e47a2090c6610242432a12bc385044a0b9a0fbc4bb05f900ae00c802108ba00a4015802d03ee27f412b8a010da21b34367897b13f2277c157833f07d213f427c84ef09c6248449e813110c2266c4dc812b139e109c3128107049e27d4308905684af00ac0168257058620c212bc32b04ae00ac0fb89fd005a25ec36d89f907d20aec1db4257805600b4055884b12be492c500825712420aec923524b805607dc4fe802d0da20b144bd484b83ee27f4195884b14021b444bd52498e1e02ca483c4f7024900ae0158907058220c2015c0a924964924015801904f608f41638830a49709fc1408e24a49302a47ac82871bdd491e13889068ddb17ec10a86ed0c0d4916135823ca48709ac14c52419c4a0a046f746419cca07747bf42738c82278a0b9d00f1fce09dc1398453001e05ca856c475215a2d528b7c04522de1ae489b523f9fba08ba85fc03900ca42fc048523d8672197c11b82fea47710d490249cb87a60fca1f7c9cb07dd04d619e82fc80d304d40345239867a195417d523783360d3c05b838f0ee61c32919c215044d01a60998069089a032280bc2810bfe0a7480b4873831e0754439522b801a032a415c82f105600d28d0c3dd2341297e0738a5ea44712ec28145d3809e174a908c6bf098e15f28eec65103e5186630c87df0add46ee91585709fcb1c743e2467983ba19e47f291baa39f06a405a463d84f62d520b7c6b30c7903d628d8479239d01a607a813302dd019e0338068a39f16542c1500d836a409a66dc473239d2fbe02b8bee852f015c14b901097df0a5c0624be386760be25eec5ff042a09fc30a875704e92a4e23e8fcc94bb13448f94a0980f202820ecc0711419067e289819e80db01b40ec80c8907f057c05247eba01a023a2f9c27b059517b670282831ec5056e7d08f9f02b6360c2f685f3091e12143f5883f1cda0a9c2ff8a091f3e3e849038f990d961b045464a098b1210d47c5807f240e16647cc8f9308e21b045f1483f8be6121424785890bda056c6c18f9f1f42019441f84351f16481c60d8f98907f056c6c180651f3e11d43f582b5053617cc24785ed107e29cc52480cb04be1c5438b8f390e121bfc90b8e050072023c10280b08fd717cc242848f0bda056c6c18f9f1f421fac2c484351f1630049038e6d1f32019460d47eb9f3e1fac7c58c0114ba39b23f5cf9f082e172c5f787910e3a1fac88b8e6c8fd7260c03e85d5150d17ce2f6815b1b063e7c7d0883f15261fac7c5843508da172c5f7878b0f1e1c243f186ef17ba336c1658a0904f617cc12f8f3905260a447028f63223b00e49084cdb9f3e056c6c187eb1f1610d42e58bef0f221c7407190451cd92f7614d89b50c322f7436b8bfa8fd717b423b87eb056e12425f1c50d12e11fae23b85ed0fd60b042484b159fd2213a3f5c477152617b40ad8d831f3e3e8441f82cb01c639b40328be318363e6459583fb1f3e13443f58425002e020c2e8859f047a3ce414e825f1629306e23a81db0d82488c84e4be387f63e8466c8cdb0b22163c7c98f9909a21fac28d842523e6020c040857f07c220241904a938bda056c6c18f9f1f420ad41648a930d8247747cc48cd802e2332549cbe315263e2a5f1cf9f180239b423a90450bfe0a7438d87e30c2d2cae012825108512a4e7cf843508da172c5f7878f0fc644722f6c15b1b063e7c217843f1f1611b42e58bef0f1e1f8c2f6911c949700f484745ed907e3e84244848d0bda10fc7cf8f8b0b961b4c52585e7152648bc5484a099f3e3e2c2e58bef0f1e1f8c23685ff0c261b4c36a8b2b17c6179c2e7859f17c117b67cf85ed0b9628225f7c46d083d17b60ad8d830bda39b4217843f1f3e11d47c5841f0f221c7482245ed891a1224217815b1b063e7c7d0883f1836260c6008017004a018c03e8f8b0baa2834236878f0fc61bbc2f985ed04be16a479c823f047a0fa415f8bef223b17fc3094c1b885e056c6c18f9f053617fc1068a09887e3e2a106c46d1412107a0adc44b01d608347cf92331f4220fc66c8cdb014a306c0ad8163223a26d4129915108ee01e489290d30c62258c2138f990d8a0f7473684e50b1e076c3608b04a23b2a1c2f58a4e983703ac41f80a5041a0ab452f8e051f3e48cc0b18c1b150e2a8c1f481310ca208ec79c827f161e17a45c54c1b82c63e7c7d089b522a211dc03c91250c4a18c42138f990d8a04c4272858f0d823082106cf9f01d62984736829d04192fbe5f786d7183508360758a611cda20fc7cf9233246e381410680a508823e2c038842f223948de23a80eb242e297c79c827b053a17fc5aa92358c2a1d5e3ab87e4a46717242e58f8b246311dc220922d80f210a2106c0eb14c239b47cf883f041a112c52ec29d14b908361068f93085e3e840b18599240e3e642c7923124662a52106c14d1f3e298473684751f4216440b1820d03b63e649188597245a48ce2f58a4aa46304c427e86511522) (ReplayFast.packedGroup 6 0xb5416882d310f633dc3a98c6d00723334059475384f60b5416882d3059e0a5414980e9198632cc680803d0d4e17ec13c87510ea61ba43b983f5071e33740c58c8c90f721ec64b8d7b18da3aee074897e9af7219c623806504f6213c01c827b05aa0b441698ccd8e1e1c1c3aa86e508a209e2429c1b910a521ee4338c47007609ec16a82d105a60b3c43d8c6d052a330c68081a302a245fc393810a90f721ec6598867188e00ec13d80b30e1e1d1c12f8ccc90f70b4416982910526330c6808c6d035a3fb2433c27b05a20b4c6bd8c6d10f633dc680917f0eaa1c3c059914b008a325c4338cdc9ccb10f44df4dfd8eaa492243dcd7b18da21ec65981a91cc921ee13d82d105a60a446618d0122fe21ec6fe4e659af631b413d8043016e1c3c680875504f60b44169917e9af709ec16882d3059e0a5414980e51a02330c659917f0b621d443a987430ee608bc023804b192e33744bf8c8d19ee062c6bd4dfd85a20b3c0d98d7b8d4e0e3a666c2d3059e010c1134ccb88ee48b2430c5992339212e28d90da829f069489040d9829e35ec07580d9029e35ec4258f67088e481a42bc0e110c103660a78d7b10963d9c06c901d1d75036606c8dfd10ae3de47bf814f1af6212c7b38cc980a6111c48984a1139f163428691a691071ee4388917c90af212c42b8f66909703646fe814f1af6011442587fd234602c475d8f790316063c02788828fe316543f8484b81b237f4022870b0f02212c7b88431081216bc7c1484b829e35ec4e78f3100a2212c03c8cc781d63fba4e7c70b0f021c1c06c8dfd139e39944258045029e35ec82d8f7108ee44947bf8473225a3de451fc0eb2055273e42580d91bfa01140a78d7b199a33240708073115229848d08051009e3cc475d85b5139e3dc451f870b0f0228648158f78947f03646fe814f1af601cc4258cc9199a22a40708a612342013c3fe8eba939f03646fe814f1af601cc4258cc9199a22a40708a612342013c75d81a100a23cc42da8431211122960288fee911f1ae458f4883a1323bf242bc14f082235ea06cc0d91097053c2258d7a8c8311dc21340d99096036477e814f1af601346668cc901d2481c430864103de28fa425c0d9029e35ec224884b1ece44f480e81cc81b3053c6bd844b01b239940a78d7b10ae2cdc7b8807108de297c13d80e7037a3de47c192071efe14347c285f722b2491c42587cd1ece181c2d489be90af053c2248d7a8fd311f4233444981ce478a06cc14f1af603648f1814f1af611ec42b804d01b201cc6648ccd114a468421791011efe062c0de81b51ef23aec89084491ecd1e5e3a18750822b045401a468380ca42722dcc50d0a7d130e0dc888a829f3e142618f671f0617dc496814f050e37f2253c3fd1105128e01f8287217602ca0a7c14f0dfa1cac2618f6713263e0a0a7c4c31ece16e475d8055007e128c7328065094e1c5438b872b0f1a053c7b8843308de223a0a7c5b91d7601540a784a31cca01942618f67007e11dc7ff44a78b723aec02a814f0946399403284c31ece00fc84e8f7f08f23ffa251c0dd0e021fa47b8414f8b12130c7b38cc7199616642cb8f791efe14344e78e6500ca11cc0ed909d0e321efc2b984370a1a11cc1fa8065213a1c543c986830e2e1e3437f872b214e00fc5af84070812023c25384a30b3a053c3cb87ab0996423e2ee841e939f3dfc28685b91d76015438089cf1ee11fa62618f67007e423c3f48f30939f130c7b3843300d63dfc2358f8522b23e0a380c0dd20220ab460045b989863d9c21b84c31ece03a487487010b7239944e780c2a1d3130c7b3803f0b32165c7bc8f7f0952069488f45b981d2130c7b385b90e0239944e7c73922063bf40de8f788e03467421f8f7121ee3e122dcc5b901d202fc00b87011cca0ab44c1470189863d9c39c91031dfa459c7bc45b982a2130c7b3803f0942273c77e80f121d20634732810d01ba1c7c3928fe70e02415c7bf9207085e10fc2dc9086939f442c25084c31ece00fc20384c3139d442e250815109863d9c01f87830f0e1c94382913f1ef2069421b910aa27f1e1c38284c31ece4304732910980ca10dc84350c1837a1484054847b0e76427e00d801f2181415e0c69108948f018c44549ef831a427a261c9ef0986016407487e91e6203047c290571ee20ab4600825f1cca0a745235057898603a402c87e91e620854060827b227e3e0a4f7c4c301d20aec060480b888a1d622dcc06b1ee1130e2dc880b01c6130c732480b90163dc46fe8f8313de3994926828d1e62017c8719056a49b3dfc4f78e6500ca37f401c90a381663f36851870693df038c2dc493d88fa13447e689ef0b01202e03585b91bfa038c73284c31efe427438a84450e1245943fe8f7910163aea2dccdfd088a24f4798805f1226242c2dc924d08ee124492885d101061364213525188ee1244927c4d9084949367c28f71086a173c925c5cb150d24f67c1825f1279491e1fb850d08d61da2901c43522b142c62d4840e9fbf017422290b093f311cc89649df80a610f448944c39bfa415c4fc90571fbe1bf439587090a3616540328039016241840c58ebb0aaa128426189dea377040c04a4ffb9ff610228c9c433232544f602c84b71225429e0ed84730b1a14348dd4fffa42e03a47988491085e3ffa82bcf7922ca1c1c38990451f09))))) (q (q (q (ReplayFast.packedGroup 6 0x1422174c4b905d14abe0d488d8a55b493479f48d98d422362955c521037e155a954cd490952365a953c04f10ad486e0dc921a99cb22cc672507f816e16a483f4a478046291a2dcc58d0b7149a60e2855aa323096416f823aa01717dc80545178a26145a3e3c4a90a1a464207bc0f724d10e661e883990f8d4a960d792a38d42205243bc05b10ed45262359148a5430ffc10c80348b8b195c2e2529f82be12ec284529d866e0c8294dc4bb21b54a66385878120a93e162898f84a52f11c48a442f789820bdc09552958bee28428c4d28f23124052949c81d0c194a462fd8926a51f144c25481990a794a361788128a5170a6c802479d8bfe0854651412188b204843ce855285fb048417e865b0ab54a263368506a50f097c1155281807e054417281a325023ff2449c19102a20b9444952858812408c30552838bee25ea940c00f021549fe2fb846d0ed149f62fb846d0f2549ee3d591faa22300fc0a8905309520694888505da0a640dc82e527987aa1b2a93bc08f0122053412c91d6a4eb164454852738efa264a938d053095206948cfd19f0f0549be233926d8d2a0d7a935c191221b0d3c886526981f207c2933c6fd0e564082932c5f70c11498e096802f0481498617891d6a00b4014926525f8a2a41dc2b8525d875a08fa92dc7850b0a183292cc513194544a63a79128a4af0b5c16d823ea4ab08cc19c83ad05f141560259054817b070405e525385ae0b6c31486390b7a08fa0abc13d0641052e0ab80f7029549460e28554a49b17ec1408fd8a49317dc49348b388fe22ca82ec193007e0544078905ca20312040f2910103111d7e0c6875ea48f17ec11592458e92182a3bbc7770fad48de923922d8f5e2472748c50d0b1a06942548e90a43714842ac472d82a2415c0c680f10e5947de2c2860a8ae3075c28a8570a07b145481e9056a3d72474353881ea3b70694254903aa15b149485650c38a42430a8d0c3ed041d3a5e0d0818f03523a5a8c9c2d705b609028c3c26905e208ea836c06320da23327fdc0731ff546160e890ad039d402680480b683d301ec0f44fd580fa258a478c2a701a922ce338867300fe10b2447c4a9230e414a3f6c27f05063cba04cc099014909b682988b32029057644790528283026406f8c01054e0a943fa847f07f601cc055804f203e23c440c815d21ae4264338842c8133037c60082a70fea11fc039826d0282026421484271086051c7ea414184da037c60082a7054a1fd423f83fb00e602ac40c87ed213210b433882510281146610a8518a2cf06a481d516188da45ea8a4c5150ed1245e17989170476053412c8094a27f08ec60482c722730ac406950cd8a1a17fc866512f82a2421c004810aa11f1c2c37f87070f1211ac8478766a24301ac66550bb84d242ea88fc48100e6037c89c510d8a2a075c0b8510b85ba0b640c3510180460342874c7990add439e2cc8556a1b703e40db805b05e604b285dc2ed047542b607c8188a13319cc0a38320a10b0edc0bb83bea0bf0cdc4e5494f88e2253a0a0c0730156099c04c8140a0b71d0c117501f82ae23c27ffc2f304753fee06f80d29feb012c7fd4fef850648da7f6c28f2291254e194895290d706344354fdb83263fd27c2c0491fb50cae326832a9f070a748564b5f88e62d7a5b2c47123ed0dce1b98b648d0b0a343424f7f8096407a7bcc46f2325095e32282569ee3165c8f54cf7809e4612601c337180533ae025905a99bb0fd482f4a1980922862530c46f21cd0d561e58354924f249c20440e181c229823cec65b0f3933362ff827894ff2aac53f86db1559332e2188a0c998f01e422088ac99670a740ed90ac8e671ccc3869178994b076c2c786c10ae9325e3aa917e98db1f343054c478a1a15c2616c58b233523160b09182915b014466348678cbe16f23a9c04f11591c7e16a82d3008a45848bc42cd80a2491202ec71f18da0b54168805d19ba219c8bc87071fce1d4c02e8cdd07ea1c7c636804505aa0b4c43391790e0e1b940388ceb08ee0194623844100c602b41fd870b0e460b3467b88c5192e013c65942cd815a110423b842719960fec61682d5059a0b3c29084670b4a32940dc8c970222042c250814d0b32142426785530c9e4432652c521088211dc16a82cf1ece325c08884a1138d219e38f8c6d00ba337402283f505aa0b4c4338c97194a1b943838ccd0165329638f8c6d00c601c40328ceb188e11dc2208ca51ecf013c1fd80ad196703e4595803490cf1c7c0d08c6c897f167c4c3405d80ba311c223871f097e31b202ec71f18da0b5416982cf00ca00e44338cf700ba325c8be81af0e1e1c1c38587470dca1c8c1fb811119d612848f090e10b52017c659405d8e3e31b44338cf70072019416a82d300ba45943838f670dc932ce659825f04593d9e1fb912f19d5219e43389fd192d219e38f8c6d0072068443387250e1a1ff2652c18f19493cc638391a29dfb110c82348c5808a0b54167917d095223126bdc05b24353406022908522f933361438d00897f10440298cf712260b5416784a1097e325c8be8041118b06bc462870a92ef48244bb917890f70fd43634753a3b6329238fc75314be03a462390110182030c032803700aa337464b83f505aa0b4c372871f10f5330e02c80c490f7062c433c2d5059e1dce0a8810a8ea7219c623806504f6) (ReplayFast.packedGroup 6 0x47b646692f6a37706840d38eb689670684375818f1d3606a476a852104fe3aa4028826b01d62824766807109663b6c84e87150b321302259c44d0b2a1c1c3be8976893f12cc24f50db84fe3aa27ffc517042e09ec37584011c6e068484485a9238a0b36166802525ed145e10b827b0dd6011428b8fff21b602c438387130f121e6483693190fef464484e8d9b0a361fdc6d0519180c601c46c68477087e47f42138da31b42366c2638475194942fe84e886b1b36356428d92fca0db0114058870b0dfe1c1c3c48713211216a43758065217e41b42ee8a6120c20194766909d24f63b6a86dc2171ffe1bac3f881a120cb01940c7818b008a3a6c0d48ed50a424c7484681f90b32155425084070efa1c4c06484751dc13ffe28b821704f61bac0228e37232234ca660c51b0411099613482650641145e10b86eb0a2e271c6b487f123d9271e833806520c23aa23f8c1a11a8d145e02284011c6e34cc72991c504be415483590890f0a1e1c00587470e0a46ec1164217938e016c13d86eb0a2e09ac3f890890b520b34466823b0432085c0758cc7013a175c08d8a2b0bba28da3f8c283080209ec0c59321195a063c84d8efa8a2f271c7ff827b0dd630243f88517257d1fde23a909d141a03246cd8d8d03a64c52363c1d50fee485228bc04501621c2c37f87070f121c4c84485a907ea1b1c13d86eb00ca4234836871f06620a0c0328f6d213a10fc8fe8f7a86a3330477d81d50a2e0d440b847f184f63ffc4e38c090dd6214c3f88cad834e06a47ba4853834e35da3f8c6eb031e062c4e38fff04f6011414180651df6430c290885307b21fc47bd81f516be427409e825920ca1c52604c6eb008a0fd41798cad24c6422405886c70b521c1c38584a118121bfc86d92e91ab242544028d8d1b3649ee21f91fca4c70bcc02d86eb008a062c93d92eb0dfa1cac20484070b521284931527b83523652656c6eb008a10040e292f325ca1e1c12c87110e0a46dc058818f253635624e3c9c704fe49ea500c4a1195a0114032908d213a05341988f5114023d0a4e3cfff260641543c387110b6a422437589c72612468c98553098316063c98453038dd63ffc4e38045260603ac22585d3146601e40db8f43212a3bc2981c6eb1ffe271c0c581a9031e4c247a549c784fe01141fa8d6900ca271c84480b10d8e42fc383870b0942177438987890dfe298484e908d1e863d440a68a00938f062c0d4818f1e963bc429084bb138d4bbe2da8f4aa4f71bac1418f2c9fff1bac9778e7d260606a484485a9264a34cc1358fff24f54c9637592ef1cfa0fd40d486c7094242242d491a30e161bfc981827b122e49ea977c6eb25dd4c8e135883ea64309ac97252efa4f61bac20083f52642422436384a125dd4c8625d81a7031e4c0c73090db1c854bbe2d492ef2389190603c84410c814c7e86980a48113089c004808902152dae5b582c1057e29ca5b5ca5505922daa98ec6fd0df61c24395871312ee42742ca8edaa6373adc0d98ed4a633351c66e8d94a57f0a0c6bb527b85063982468c0790886028c0f98508889b11e42ca92be883f0d3c2264331808a46dc198806508de3de420f9135138619ac09b8249079a0c0c84e927a889b11343fb816c889b113422788d0a62f1a9443c52b38bfe4aca98ac59704111fae23987eaa627063c78950658e564192988c27f1e594c3e13f8cb0a61b075490a530b84fe3d2a984d09b26094c1e13f8f42a60b09fc77852eb808a4bac12c91b6a60709fc729519b88ea14540ee919a8243058c090530184d603ac41f4efd80f23bf24a0c04f0142250405252ff87b207d2832c409080e16a42509064a0ff0a44022840125ca3ffc0c5907e93cf06dc4f352b3808a4aca97ec1bf0aa94bee16b82db04714be624081e501a14bde22588ac907f112c41f4a098882282297ac44b240d4bce20484070b52128497752f18942212a977c05b05220bcc0e29262a5db06a40d08d42871f0b7c1c7489b80b6495c012807b1135424642990c32122486a500c5971401291e26891fd0a06046c52344c381f2130a94ec2d725394bae0228fff05e635ec2d4802f081246d43c3814d0e0a4232974c291122d4b9e0d0912f82a244ba972c05b05e63ffc6bd802f043240b40965191834205443fe90890e1616a437f8723225f02548c8912ea5c71e2438343918d460fb41c852e1827a059254ac6bf11ba1b5436b8a94a5bf10dc2188d908d77154435d486fa49a21bc80552dd8b6e49343cb822aa0a343340d990508e9b1d3428c52db8896431296cc43f08514b5e3519264a1770a4485d52d58b6e4a1235ccb1f0d72286217ec29d129d0486012823f119a0a4409082fc982f305c61386df17d94b4e239876888ab11c422a52d18d424992967c3e9047d453e8a7860ca59b1e0c392811288ab1a842fb83f50b1614344bd84550f9a100c96252cb8c661ad2964c49f0046109a963c62d06414b162fb86048fd701943f5401d805e007409652c3a0521022960c2d705b20ed295fc51b24094af62fb92bca4b716dc92d9002a57b1a8c0d68814921f213c487908c9fff0a447ff52bb8b5e49223eac5f70fa94ae6143884ea56f42848fe52b58bee24b285ed0bd0f0d4ace23a9059853a41640594fed83663fb2958c5b70c1505ce1a7819b02e64142260c7090e5625da25cc1610982)) (q (ReplayFast.packedGroup 6 0x253c6f742ab94be0aac0704495892a258e52f80e1122f0aac22588a2921f172c2da8a9a915312040f44495828a12546378c711c46038414d82a5054e4014869890e90df0a0495d449581c20a6c15282a710de22a424a890f885e037c052825900960a0496e449581c20a9c152890f092a48c2487c0e1054a0a9c45485f70b6e051406f877508620a046e28d111c1522a60a28c6918d610c47078099a1a60262437c0e10536051406f8917121e46b443790051152074c6e5826d0eea385a48bd0050bfe41543c287e3129e3892487d0051c3921be8028dda90a7014497d48278e5e1ef42b947f788a615ca3e7c7810815026606f84430131107e5f180a482bb2e2c58685e11719051603992f702ba0384153847b083e1bac06f814503d21f3c315930f21ad1f3e20f86eb0f9e03840a291ad0a2e11ec06f81e902ba0a9c02287f6828b107c375815d028a18ac98787f188964a9a0a2c8a901c20a9c0ae80f7083e1bac02787cf08f6011406f814503be1fc43fbc0b7253232bc65890d68fe301cc06f818b195a06a467b8cf319ea258a0a2c1f10896051228bc1a926250d460c78f1482bb1f3c070829b083e1bac03992f70fe2057428b83508fe322a40e990db2616053c1369305235a09fc7a847cf81be1dd622588608e9b0d3c5b3415d9dc205747df471f9a06341419046b98d822a62358d01f21b118ae13f8cae8b671f8c30944958ce2125228bc74d20a9130e0d087ce883f10bc07082a7054a0a6c06f90c500e621842e9841f1166026424a9230883f10c420f84c31d9a3b3c4378ea28987107c02281a1016e1c3c3aa84c31e8614647d944c38b5e1ae495644b3851a17dc3e744959086434a0b7c6b102dd107e143930687cf18ac831438f8d6e096e3128600842f0dec56a416d850e12ca034c1a9031e3552033c2170a2e01a40334121831646ec656909b111503b60b68171001e114c13c406981d61bac02280af01661c2c3c08409089629540348cad01da0744921883e80d3112c2d480eb0b3249ec24882bb00a24bdc41f81210149019e0338517042e1bac02280af016646e4383870b0f121bfc3c0840900d2096c98c8065121e46dc2ee8a61071e0744076843f06610e3e082931a86a33aa40ae8f4a84b701a402280b30e161e0482a87070f321e2438986eb2376096c3fb804501661c2c3c084090dfe1c1c3c486eb00ca46dc83685dd14c21fc4198d0611d99096e4e38d6880d31bac1f3806904b64acc6d0426193f2366a12dc6eb195a0114059870b0dfe1c1c3c4871323720fd4032890f0e3e0cc484e825b25663eca12dc04501661c2c3c084090b52016c37f91b90942019493b86eb25663f1421f8597148d01a61f3805b008a02cc38787752372128437580691aee214c12d8d59037203e4861921b025a0d3434d838e84b702cc3838fe70e261c3c3aa81d5083d01a602d80ff008a02cc3858781081216cc2d585a90dfe1c1c3c48fe70e2646e425086eb07ea019448791b724ee130c130825b0bba2984445871f00d20d44786909d1e32166421f8a4686a33f9c38990e503aa209a034cefb00d2474c24a83509117063c0d38efa87cf0114059870b0f02415437f87070f121c4c8dc86eb14010e36032908681db28cc1608ad280cf145c10b86eb008a1004730806701d603b473e815d036638dc05b870b0f02102499191c481db019c07586eb0a2e398410b8045080203b471b81ad016e1c1c385902b0f121e0473a84091d124714506816780c64bda076c6eb0a2e398410b8045034e02dc38787070e161dd47f38781080e128473081a707ce44341a78e8310961a6c74583ed0719019e3758217008a34cc05987070f12019c73a91211d11019e37582172372019c73e815d1c6e128420085171cc2069c84491c5015e34cc02280b30e0e3f9c38586ff0f02016c0768e4301f221dc1fa8166833f10fc292931523fa079c8504167887e11dc1fd80ad190a32047448b2b20a200d474190a10a4a079c98a40ed82ce067c0e780ed0012222a033c4010dd6145c73081a7211247142d48217008a02cc38587230dfe34cc0338e37225e41840358e750fe30b0481540678dd6145c73081a7211216cc20091c50b6a16a410b804501661c2c37f87071fce1c3c3ba91b9094234cc03383e7a122390a033c0ff034e31fc641910d069e3a0c425869b1fde46bc1c682df0eb60fac1f3806724ed145e10b851705221fc4075844b14a91fc648b85170522085c3758045181202cc8dc870709421c4c7f3879919ba1fc483693192322166485f4cdd8dd6351c832906c8fe31fc4082890e922f145c14882170dd6011448b826b20fe38dc0d080b70e161e0420485a923d9245e28b8291042e1bac0228d33016646e438584a10dfe1c8c3c084090b52245c9738e368a2f085c0228517210233727ffd145030d337637580eb2372128466e8f4b02ba06a4754804f02be112c2e98a551466008c7fac3ad0255337602286eb01661c2c3c0927b0811145e10b86eb008a145c05991b90e0e1c2c38987890dfe1e0482a8a01940235a228bc2170dd601142008d331ca6471412f90691fe912ce1419310859b01c47bf4217842e09ec28b8fff096642242da85a90dd6498c66e929b059a3d2a94dd0890b521bac166927b8b6a112c2cc80eb150a481c7ac858f1ea1498e37582cd1d51) (ReplayFast.packedGroup 6 0x1a6c7bd85af0c0903f62cc84b7124647842a985a1219d03ee65f8cbd087e148407e80fb030d03f623b80ad07f61484233802301fa10a42d28599221d03ee23b80fb015a0fec2908467234a2c7c21485a50b32155424c910e963f008c03f8b1ea34b03ec8f2842700462c7e97f89a681f7020407d8427028e269a24ac5af0bee0fd4206872b0f2612549624a05895206bc8d28b1e83b3076450291cd8b9617dc2368614a373497411e4bed87be225a5e4c6cd0da62f9a3e7c0450f9d2efe5df8bed06ee2f225dfc37f070a2efa3e7c7cf016d40d60229035081546be87d815b235b16c46f150fb8b5e16d46f5508d97162ddc2ef8b8c9ef3069487d40a78e2e1e3437f87150e5610cc7bc9209014e42328c8c083204945ae0ed853b21a3434438a51618b1e1b0452091c7153145162ba87df0c2544be25d8599225314840dc8554a243459c0d490f10f72000488fc71122c51f1e0d887c6a21b16842df4185a30a06123f4c525015a0fec3f4510180f210a425f80a0a1e7473c7f092d0a1cb165492850db88762a4c86cc0170106435e8248412a18b06ec3bc4c9d88f23272732c1e50b052b76250916693bf39947e889de8aef1fd48ce857723c92b2e1af869724dd294e56580b914a52b6e01c80b695b31dc41c54acf83aa44d253ac0b50e1e1c342c2900714ea182a175c329020e0baa1b9cacf06e62b7456c836715b52b761bb836d15b9430e02d82f3048104fe09e813f01a142fe3668a7ca16b2a5454c509fa2521c5284dc6a1102126e606983dd01a1250e02b916a8a7701944dc40078e12250c003853aa12301fc23f84288113002c04442dd989a075416e508180e23faa633c18d194129be16c82d714cb2994537837114f9206605483f900b22062315c28d0c55228e10a80471145314614a81cc9077085402382e510750b760e982d905ba313462881db03121494633485384d6214a83fc525220141b60df906c8d031924340506d8a42442a834c2d905ae41a48368bd706ca2f1a836c2d905ae0dac1bd8bb8a0d30b6416b8bbd179a0dc45f35065831e3c2a828c18f20a1418e0d3818f1de9416e2868d7ea0ab011405b870f0b0a402a828cfe7252e004485a43eb83560faa476c7f5056e23b2812c5a50ba1407e0d28e009ff70bb41f8834a893f133c24f4fefa576402c00090f30f9937f64cf922f04a208f26f3c0f9039d379614586a71bcd34460c78f008b6716cc3c74cf599ea02c2681ccf5223902f602a80bc99ef0a54060449f81fa127a3ddc3ed0d464b5c37187bb0fa51f3e3e7870a99eb1c1c3c4895f80d6257a413c1d720ae1454413439183460b9414586a3072133ce3f18b64828b452c38587230342010c172810b0226003c25090b1028933762199154996309f46584cd3898e4582667c52503ca060a658c34f121d3216289819311b1320e2898c7f80d611b49014c71a5a23e72604c03d04be43d25eec06b199640944c94a798d424b12500c4310dd527ae0358f7e90af10c40f447f18156448c29081bd213d1f1614a81bb22e51dde21a806b04be29e450646f98502068c17286a30b620e461c887770c191b9e140806b0bee10d42d88a0d0df2181a1f5c6a70a850aae80187830e4a16dc145928081c3168430040998cb60c02039c3eb0dcd00de96d803700e602640708ce080e701cc070c0370c5a18842df889e81bf172c4f54073806e02644598cd101c20a6c65480730556317a039c5cb08da2f7201bc09900e602ac01b80df18e2337a06fc85701bd15c638887c4854b15c482b40df806e026406f87f11d89037e04c80371e76037c7038099042a3e7c140804701c2297c14d8295249a3d942d8875105ca416a06fc099006e3cec0d0809901c209fc14d8047016e1c3c3aa924d1f3d00de04c807301be02ac1528c71194e302466783fb1802206414d8037009a280462e4c09813202ac0398c71194e037c1fb846d1812013c40c84571ff60a6c2ff821518fe31744bf80bf2022334c0da827b24b2328263fc29b194e010c500c27f140131c61fc80531031302604c8c8f194e038460482ab18b9302604c80e10536037c13f85190eaa1c3c58f877519a52d9e02191cc95a71f343034a558b42180431185be8ae315c4523c7370f8928062ff8dfd1fb127ae2ff92350a31215e029844710ad271e14082871bc50a9615282b101c10a9606f80e1054a0a9c225931e92c716c40ae491791ee088c48444b38b6212ca085c04703460b94085490f842a3332451c2e5045d21be4378dc3008e378a437c04300823a820a2c1ad05ca48fc05b4099813227ac0a240bd852a02f2358c7850e8e08ae140822a828b258c0a244958a6610120f4c04b10dd051604c814503d231c46378495085e4a9a24ac14503d2037c0398ded1c464a2c4c141e9813201cc06f81e9092a10bc2e944958132038415282a70536051406f900518ae315415886b083d302640a080e1054a175420085c1028a037c6f5890f1c1d026696d8495013207a40a289631bd90aae1568a5e8133026421782ab1145026621790c5028a315c62a80e1054a0a9c21880991bc907a607081e9122e297a0f4c07325ee07a23eec7db0fba1cac3c68409000228320f4c0e1054e0a6c23d8495028a037c6f58c5718aa36fc2fb80490b5e10243c287e3138e07a488f826702c6112c05249c79bd2))) (q (q (ReplayFast.packedGroup 6 0x12c96a472188f61c844c14a2587f62892529c29d2101289623b8466890703a44bf80bd0d7a294c0748a25155220f480680bd0152120c7ba8acb14e1294e0748a251ee62aa2512c05501d202fc0c59011242e28945298a8b0bd23dea512c0e900aa28948084a538576294a512c2bf091213fc53e8a97041628927bdca9f1fbe17027bac0e900aa404415f8a7d017e02f47b98489152e1b7c06c8365041629b408d8a249ee703a402a9011017e062c15d8a530bd62a2a7b6c0e725e93dae206860c9933165c23c8c989ec714947b0d0ad13ce221a796c4c71bef11cc0d48df69dfb01543804805831e201438391e69df7143463b922c9df314941044eb7888a481a730c017122537e60298fce9bc310d48aa4b6385022d525b0c437029d1f3e21b91108d5f0a343e74389814a028403b90d28707499c8db405780ae02fa1bec37d0d5e0e241c18bc08d5f0df45b9838716c10df61be838106f22d8a355c6ab0c361aba0fbc33d03ed35de16b833906412ede1e981f4870b0e141ba8bb697770d9c1bf8377177505b6053816d050237826bac30906363f7c0b2443d80a610f403c80a299e706a40d08eb297931b545e4468186e21a0265ec4311fdd12e633b84b8995b0fdc8a442f780b60bda396c03b0e59149e1fb9070893f0d0c09842eb8c9a0baa0a5c527093d01d603a814a92e311c44b8421d808e087260dc46d22b1248e231910e8c3317fc3ca895e8243257c2e58cf30f1d029e05380371aee1864222843f1ec63db47c0895f18121e2c7968709242e04846fc4619814e038c4308f75006e35dc7c080d90c323db44af8c090f163cb438492171ae9186658f91e52122300407d84c70b920a6c238850d0d82162c30c488b8d1e119a21dc445124504860909178814f029c2258d77087637e421f8f6d242e3cb46048f808877029c2228f63085e019a090d1bb195a44bc44540a7887637e405380fb240e03ac6bb8f81197a3d8c7ef8eb721ee436c7b640a7887637e473081211aee306c7b68d770072019484e87150e1245947ba8599014e3d8c7ef91bb0161306e03284771f020364514c58f183504867308473087637e4075812114523db423b80792056109c7ba84c71bed28a621d8df9024228a480e86791ec528a67c080eb1cc23be42cc81d101b2076c51486c1239228ea77cc4171f0237e406c85cb0cf23d8c44f8411245e3dd42c581d115d919e621880668877398421d8f6d1df203ec77e8d7701ce478c0c58f611eea03f44bf8efb1d6e03c433c829d1f013d86730843b1eda3be407d850d1dfa35dc52f827b08de0fdc90b8f811e5a1e7614e879c9e5716649114efd80e23be407d909d0e2e1e3477e8f6319963e0277ecef901f63f7c75b913d1eea01c40a88f789df303a4903443b8876398275dc48f204d10ee59b8d7708763d8c01f80e9242e481c79680fb04be10dc5af443b8eb2463421d84bd0b3e485c2df443b8eb210ec07d913d1eea2cdc6bb806508ee109426390a6887710ec549808320913ad606e8c01134642423bbc03d0eed397e14e86789bef44b4853870722d935d68b28df88887110c2e94cbd81c603ac8fa806698f311cc3898769001a427263bc3f724fd2c7e21f91fe93fb392463c8c770b7521ce31b85be81f73df428f80e91bee03ec7b980eb1aea4594383871301c6411472f481fa2321c1a28fcf7b01f63dcc28f8f2b242e37dc0d4881f1ec221cc7ef844503a228ca439c51f1e56207c7b0842f121616a407d8f73242e37dc0d48fdf12b23ad240fc51f1e56485c6fb86eb103e10c47b5481f8a3e3cac90b8df70dd6331c21b8d748eeb024c7f992868a3f03ec7b980d90d421af410d85fb05021dd407d8f730d42147c77c81930a26207c46c451f81f63dcc35085910a3e403475a81a50a861edc2c292d11ef91dd614c8a5a8a3f128407d8f73201a3ad4254918f1ec107f614685f7213503ee07d8ebb03f903ee6fb851f03fa27f47b080fb1aea17be21b806681f703ec77c81fd13fa3d84022851f1cbe42547b5818f22f21c3c37784bb0b3248c477e91ef0b92096433a8cbd0bdd147e0fe851f13fa3d8228fc0e30a3e1dd46ba451f81f63be40c7843721163dea0fec0fb1df244a472f81d503de3ad40c68599234a473c6fb81c910e621d458f8f61096e103c42e855b0a3e07f258fc0410b3203ec77c81d5031a45e441b90950e1e142c7b585850aae11dc58f8466a39f03ec77c913d1ec2473c23b8f7d1ed62b3c03887170f1a332a8e7d13d1ec203ec77c91a50b3212440738d75086e1ce28d2c42f08961ce46ba51299d6a44a46fb80dd20561dd47b58d7521ee3df289ec445227944a675a91291ec200dc0718d75205633747b551298b3211ec22280e3092141d60718982a0b30a1c82c40fd81ce487a07dc0fb1ed603f47b084450822248c6ba8f2b18123df265fc5990a4212dc2a98445081e195c49180ad221a41d207ec59901f63dac07e91f9225237dc75a8cdd1aea112c65f80eb092132fe2cc80fd22523ad407d8f6b23f237dc23d8e5f1efa01c43fe87070f12332a07ec4bb1d6a012425080fb1ed63df47bd843117ba4aec2038d7504f61e1c52f87110ffa37da07dc521015a0fec23b846701f6062c0de81b91bee3ad4020843f0b3203f47b091790e1e1c2c2c28781163e154c250840b197b16bc7bd4b1f8bea) (ReplayFast.packedGroup 6 0x2c1e6248305061e0c4c188871f05b60b5c58382bb058e09bc3d385fb18de24b466f805f048216a48a94b079a120c3c1898311060a1c7c16d82d7160e097c65a921718de00e42518cdf00be08e41488cc50bf62c4e35181a710292c1e68483050c5204c41878635112e2c1c61482bf16162c4c3698b10985334241878635112e0c4c18883050e3e18a45968b050d361adc35a919918de00e46148291196a16c49234c2996161b7c5884b0785820b245858b0716212c1659688af0da21b6c36e8c2095cb1b042c78b0494a72b945294c27887e42425d1c43921212e7e2fb861517662ec43ed86cd1ed5213e4278ad79fc2435235dc6350c520b6416b8b9f17460dc41b78ba90d762b5a590cc7b197a31f258ec5cb13412c6e028925695370b6416b8b1d06e22c8243fc2d905ae21fc16c82d706d60dec58d4a578f4e0a4c16392fa949b46cc54d8a57153a0aec2f08a4c984b210460ac6d5107129be1f68a6e97c3017c92b4b078dbe2c1a526ca51149e17645264bd9889616642484a718bbe27ea536ca6d06ca29c22bdc57b07c2051c364863309ad2f4e1e6813310c92a965f086db18291d76022875d08152a3e0c781a119152a2e5458aa508322a3a5e8c05f12250d461a88e18970b41947054b779a2238025a9c049143212a49664b4980e2332a592cb25203e370a594ce971652375c0c68dc68333374c70081991b852cce0c981a51d252c9e5938f92965306940c98dbc964f16c479a4b258352068475f4af580822bd2591c26b16112c360ee91889613014446680a0863b0c747ea4af5835e45f48418112912b2254015803486eb2bd458685e50bce2ce4591837516112c3658685e917a6303c1ba8b7a961b2c44593837516a52bd657a8b0d0bd62e34613837517b12c366028bd106ea2dda57acb49164a0dd45864ae19626179c5c84ac98db21b3c57d4ac5958a2b82561cac315912b1656285e920f12b1657a85eb15892ba654f8aa90bca2a2a570cae915c12bf62ea8ac082e70a0c0b94af18da62bf2571caef15e21b34579494188ea17dc82c426784ce2502563cac71206029a563c6a50d463e4a08fc581023e03ea561cac30bbe17ac5634ac3958617845714af787f216f2572c6d30db230aa0c0c18103d92b265728ac90bc62bda575c2851be12ba656185e715c92b065998abd957a176c2f485e516992af655e85df0bc62d1a55ecb450bd6309255dcb0b0bce2e12529cc29184e1b3c60a41819ffe0602512c4790af928265048c650356316a504c1a9034e32ea08fc11f14122ba42b58af29413159c2b28aea823f2af455d85631581045608f8114921f481437d4879a23e1ee23f5c4790b2e149421892048ef706948784751886a4182380c6a110f11136219844c8ddb019485340c98e261da4064850b23551abe38e86828cbb076c3f5451f80e210c40974519808a428a241d08f21110f262908a2486471a3c36242a38b6e1aba12ec3f5219903be05380db0bf6485c0778d5f1ade0a042db84831ae2300414d8d790a32403c56940ef81de35c4115c4391d6a1d62077c47b01b6030413d87a707f217ec05580ef0eb246346bc85a90cba16fc30385a10f9a119c2858c7681df0fdc06d87a71abe147c69e8047042a030413d85fb018e30e461e842f0b62181c3e687d1201e1e243a1832304f208ac14d83c9048e09744c18063141a1bb407782a2890717ec24187850b0a485c6af82810b6e181a241d21719d6357a191c0c10f4e09ec7ec8d5e8413164c28d84d123fa08248f98081064508c62a783ab0d7908a601e808c82e308c4002822880ab0154074897f0906147c0b886a30d4e1c043bd890f01d2404413d834f042a45fc3a8874305763eac50485b1152e3662487d2171e9d1dee3bd87010a3e120c0b886a70d460154074897f202209ec90b8e811e9e3f0c10a81d508de294a3bdc51f090605c435386a301d225fc90b80370ef636647a786e71f851dee28f848302e21a9c351805501d225fc80882ad18023eaa380c51f090605c435386a301d225fc8068f1682e303a44bf900d0906147c0b88f130d4a3c820b8c05501d225fc80680bf0316120c28f80bd2022485c380877b165205c413d82151cbe39f41a780371b2a3efc48787510f1a257a72fc1d508de01c47df8ccd8bfe43fa0b8c34f04f61a942898ccd02e21cd43aa890f1f95333607481d303aa3bda594c27b01d202a46668b2903a6075472f86a51def3a2c15680d49cbf3e9c3fa8e7c999b0d3c28585131f4e289493682ad057e3f047df8c0107da39f414e8ba296531dec1a781710e6a1d544878fbf0d4a3f2a3bdd2171e961a947ac470184f611dc23d84790e02003c10a8ef11eae394c7a18e5f1ea11c0623d84790ef62ca438081d51d052ca678c81db1c851dee23b847b08d21dec7868f1f1c86294e2ff8a528ef711ec23c834f0e023ee47a88fc51d062ca43bd8b548e030d3c93587351fce1d543d78ccd1f7e4c5c7e5451f81d202f40538483201a25fc28f8f751ded147e02a80e9017a029c241901104f625fc7ef851f0e023dd635080d88e033d7c7b48cbd1eed147e02a80e9242e3f7c2e08f75017a403480c85970e02147c0f781d714853dd607480bd014e485c2d785b11fbe3c927b9cf25069e3ba25f3c623205d2b2e5e3836517cd14ae31b86310a552a5e01e928694fb)) (q (ReplayFast.packedGroup 6 0x9bc06085bf06e6121465a8c37194e2b045ee843f19551216042828106e718a431c92170b7e021413d80e901820c441828a5f04de04c41878635112e210c621855f1a0e056c12f8ac10b6a2d1c2448b4b0da62cfa0d9c28718a905761428c58810b0dcc04286390c6a18a4187830508f6038c4218d07112e04c40d9848500fe30045d1842905620ab42de842f0dde1aec2ec815c83670c143148131061e18d444b85f106e6029c6838843010a00dc62181b30c7210d42e586ef057e0aec14885bf195e2b0412f8489165a2d4436a8b4c8ddf2de45cb8b9309121b4c5c145f186e6021401b8c4303661dfc2f886ef090a1e9c6818c688eff038c04246ef86c60dcc0428037188606cc31c8311060a17c42eb84850a8a09bc657825f0b9621fc5878b4f057e2a6a2f8c363010a0b6416b8c01056a0ab45b485458c6a18a435b448599ce0dce1b98085006e18e431492170a8a16fc4054373861e18d444b808506e60b041568c010576210c0d985f7006e12146308c4119de00e42f88291162632e22f8c6390c5216fc65585b104be20645a28611169512161b982ad010a41d403183050c5204c415d8843036617dc31c84850b7e2b0455e8a0d0f16103422291b30c0d12160d985cb08da0dcc156808520ea005c1608c01057617dc01b80ab0c7218d492984850c0216a4390850b0efe17c44af84350f161e3c20687e30dde183430986cd126918ee06d80c086e7021401b80e306e603042a24373810a11ec42181b3006e02ac31c86350c5218ec2d485bf0b7a0fe402f8ba325f60964162860108ce142c1b985f18bee31041fb927f15a50dce1b98c6112be172c21a85f086e717dc16c82d70072181c63f87d70e2224c40c58373258232e23bfcc4b19de18661fb846d0c3118ee18286290262021423d8843006e0c4416b913f04de1aec31d8963196d1aee5c68b110bba2e4a31dc085006e0c44182847b05ae44fc137830f0c6a225c5708085006e0c44182847b05ae44fc13786290262210c369863b1582122455d463b860a18a4098815c810b06cc31c86350c520c3c18280851086225c09892310c76214c52f85bf113e1aec3bf91b317162e445c686110daa2d6415a8b6e8d77339c634867902b518ee042884324620c143148131061e18d444b81b3055a0afc31d8c811a0e339c2e5829d174e2ecc36a8bb08c77021442192310c5206cc31c86bb0c7616fc44f829d1641213e60b8a5315491dfe6778cbd19c518ee35d81b30576021442192310c5203ac31a821b00a20a4458d92530d6e111c052891309be213c3bf86350c760a744fe484f853a32223bfc6a3053a2a2c63e46bb836617dc15d82bf055a021442192310c6a18a416b884f00a20a4458d92530d6e16a422389130c0e1f34807879b239a33bc65c86a304ee1dfc35d484f8c7218a42df889f23662066182862902622c5c5d785e11759037e14e80de8eff0d945d0471fa0f63f8c8224085810a06cc31a8629061e0c1416c82d7112e04c438f877f00be206424285a91452213c6198c4b149a0ab415f829118761adc351829d17522e841b28ba4949b29340d94a29860a18a4098830f0c6a225c42181b3189a31cc5148a4da5f60ac4162829d16ae2d7436a8b5a945306cc23a8c73061e18d444b8629055a0aec14886b718b20a743518b9f176a178458c484f8e3e1dfc24285a90366213c40cc77f060a18a4098830f0c6a225c42181b3188632046838065088a206421a8ce708ee2a4c5148cfc90332dac40c86df0daa2ffc2478a8c90332dec1608a888eff02143bf815b188617bc634477f810a06cc2fb877f125a317458a8c7a8eff18a431c85bd060a04c44218085187e30bc2d78067085e2af415d908c8e3f021438f877f02b6310c6578c8120ce31a23bfc311060a09bc4218629026218e42df871f15821234526471f86220c1413786290c7216fc0988843088a2b02042c6390c520c44189854500b220640428a57087216fc3ac45458c7218d43148311061e0c144218545187e485c2de8cd9112e04c4671826f194e258c560825f057e0a5424486b71609151631c86290a8a086c2e18311060a151410d826f009618a4098830f0c6a225c42181b30b6a2af4560815d2576122415f82951886341c35b825f160915162a2855fa42e32ba2a2c1b30bee24b490b8c36890b017c5f082bb232506ce31a862906220c3c182831310861c7c44b81311a1206cc918803701d633b464383f708de12142a2877f057e29bc0288b1b0522494c2d48cc50d6e17ec2238bd10d4641a43038491014a137c3e684790ed233fc2af8561182529be42186390c5216fc2258ac08eff0c3c1898311060a1c7c42186390c52214c2df89631969151642181b3246233b401b86390c520aec1358a5f0b7e31bc44f867919bd12160d983050c5204c4187831306221c7c42186390912121415d826b0b7e32d42d8908c890b12240d980eb1a120c143148131108618e431a8ac10b7e214c14882bf198a1adc53741b39a120c143148131061e18d444b831306221c7c421863905b60b5c6248b07091212146148ac10b7e16f490b83f900be31bc11c891300720a4415f91cb198a18042fd877f0d46119c40a8545036633e2614cb0709123124187863506260c44182871f05b20b5c16282bb04de17ec4968cdf17a2472c1db8b691989) (q (ReplayFast.packedGroup 6 0x12167d1845d8b9620d21e9c6570b790f3614092468707097c21b8382842f2b3410b8ad0877b06b45b3439f896e478219ad1dd22e90cae0d083bd1d7d04e609c81a70356068c6e343158952467c50c430391061502170c66d0a010b0e5478c5e855f04ac53e923884af3f343fe42538d0e193c35b42458ca216f2101c9290db6249209cccf3151637d204dc52509023992034c49f0caa2f143298bf50c9e304433b806901362f7c122836306e22f541e883f2813719545e28069156a0ca43298bf5020e0b3c3288c070c9e30440ff837b09da1d6c3b08333207e1e8c18a84e317fe14d436e848480d313f45ff80691606026c1018bde8137194c5fa8655178a01a4581864f182213f45ff853509d62fdc31f8139073e0424573845d0f5226c43d585650b0219ac1678651180e0abc5d583cd0136095c1818b7f048e0ae459d409b864e0b8459d80fb05720cd2034c6770ca2301c32a8bc50ca62fd43278c110c7e01a404d8bdf07a6166c1b18253064e0b0a129c25715362dfc3778ae68137194c5fa8069027a193c6088655178a1944603832506f616fc418822301fe2cec04d8a8c80d304f42758bf70926193c60884fd17fe14d433b8651180e19545e2863f0c5219b43b083330f461fec19584ad15ce12c42578bab04a601a460685dd167512be25784b18caa2f143278c1107a60f645ef8bd5160a1a02257c6770ca2301c32a8bc50c9e30442578bdf06f62c142d786aa895f166c3778335872e2bec5bf4245855e2eac32a8bc5059e19446038c110c8e2ad40838329066a1d6c3b08333207e1e8c3fd8245062a138c5ff8535096212bc2d786ac862b2ad432384a1135a2fdc281866b092604dc3f084cb23d216242ce846b0a1a41dc2b94245a07e19545e28329059e18945698201181a2ffc2718bf70cd60c545e98417048a175a09cc13302722ad42758bf6855f127c3128651160e0abc59d4b07980e17748a88c0c960b0d2427e826317fe1b7460845a78aa2169a57dc27117a90b0e59d82c315192bbe28d855695c3428421648978ca6127a266c66b06061eac26643a99116225a0c6c3a9034206346e94ad38cd2092c5e942538ce2094c1904a8b834a06ac6e04a89852a297a4dacfe50ae5259e222919c8ebb2a2c544424d8ce64a22104c4590921055e8ff820880d309340ab401d834234e40c58069034e353c3ae8d59136a3f7c6a880450dd610bc00e84a1217a102a00ec29105e6016c00e82390b32259c1638490936b3f7c6a885af1ab11d7669c8fdf1aa235342da8fdf1aa2356414689b509421d724dac28d008a16642ad869b229d09562ea89b504aa260a55ec6c108e216ce2e585b312bd2aee2198066955f19cc3388424954b308461186db17d107d6185830703e92a6e084833495172a2c5b986cd16e12a2e36a86d117312a265ce8b750db62e6a53ecff5024d29be23b84412201295e1408908866f0cdc19f823e949b17ec14086069453449c8194a278bce26121a9c50d0d420d4a4fec1bb052a330a42dc68b10b5277e13f8f828c3f163c8cd411b82362f8a2cec6450cfe167430f487f8a1a4b4a35dc6bb1e5203a443f8d5f006e297c97a8b371c92029c13d80fb1e4e11bc2fd850d1e5e03641fb876b0b0a4b4243fc0a701d221fc79289df01f6481c21f8f2717ba3cba4efc0551d3e1aec794887f16c23c9243fc6bb1e5203a40608c8d1d6e111413d818b01f61d642d4885301b11aee43f8e4913be3b9c02a80e91d3e1aec6af8b37014e3c9c2fd83f708de4bd481e80fa93bf06f429080e92246006c89390e68d7721fc35d8e4890ff036c43f902b1e4d25fe00b8963855a034a43fc87f01f611ac06c90c11dce036c4bf8e9f0b1e209c3608f2e90ff036c01b80ef0b2a029c79790191e4e2f7489e8f248d77063439c80f10d7610bc07d80e91939214e35092930e01210e14e828121dd206625090b08eff17dc342472188f2119a377c3a707e51aee8d88cda8d6311dc03f85c925b11aa63548afb0dae2bba354c6d50dbe2bca31cc9b903e118be0a68af48c570b7c5a9461d8182186e6288c8c8be3227c2cf89de87bb16dc025825f0d6240820abc3dd02ad16fe324837b05cd12be30d861d095d157e1d1905e826b195409a41498caa0cf417f41438292050a2a2c1370926041c2658c3502a9121632383350ec20ccc3d187fb095e1874354437381b61e9a189c5ff08da1d92187c9f90e0d0b762fb84750ec90b6e14282150b6e17ec8018a7d1ffa1e141b88c96836709fc959415d83a624f209dc6c1104d02160428373027605741408c6882bb021409d821b0c5504ee0d98373060a18a4098830f0c6a225c042827b06260b6416b813b1a0e32bc634885305b6310c1628283014e0edc1da86b50a9e07140b282dd192904ee31a862902ba04ec35a41b3860a18a40988843010a09ec31c82c7091a0b6c2df8ac0827705741b9808504f606cc42982db05620b142a2906d010a09ec16c82d7076a153c2a481c50c6a18e4300813a85bb054454a8a2682770c4c182816506e60c3c31a8897010a18a4317828718de31cc6178c4f027605443908c4d03da0b7414e8aae82bb0dcc042827b05b20b5c24282db058a0edc143815c85b718e431482db05ae08e411d805f0b7912161b981b301090dce18286290262210c042827b0c720c4452f80e9242e) (ReplayFast.packedGroup 6 0xabc195891085cf009c22b91c901a10abe160883c843f035c10f82e7066a0abc1d69238855f0cd44a48485055e07ca27dc10708323af2157c46513fe0fe400f80310ca627142e1886d09f60abc08385b11d85170e1ff83fb09fe093c4d4853f8bb6282a242c94908ca27fc32583f911de088c79a8485016613f42c889ec890b0fe41fe886d09f6137432984c513b203fc09b84f3090a254a27dc86d07f2007c01889c5055e1f82232c3ff07f2170a19ac3ff07f20914019801f07d208fc1ff83fb049e282c3fd848d10790b9e019801f05ce0cd41aac3e904810b9e10f891101ae0ffc1fc83550b860b9a1aac3f9247205240e08ad085cf087c4ff891101ae02cc1fc894906ee089479c880f1e49087e06b80b307f200cc00f83fd0d7a193c35a868d07620ecc27d8803048214fc173893f13c2242410384fd15a2239443181c1043e1314750810713750b9e1d883b30066007c327880304820fe4173893b11ee0cae568848f20210b9e1d883b30066007c327880304820d8c1fc83250c960cac40788f9040e232c48b8f3505ce17ec3ad860908ca1f4c1aa90072301203e1fc801f07f62b4411281bb20223ccc7748f350a2623643d780db0e262b3c725480387fe2bda29fc64f0d6a1a1c06b86bd076225341d98915006619d405983f9003e1b84401815b040e1ec48ba88f3138e087c0dd8ee923023cd227dc64f0d6a00cc35e83b30d0e02cc1fc801f0dae24540ad820722ea271c0ffc0e92021035e1ca80b3110a035c0ff889909f61b7436b889d1142193c34386b489f707fc44c84fb07d221f227dc89103fe226406b839508c20fe400f83fd08ae00c416f84fb108a049443a889d0d7a193c26286b5111a0d5c3468107076a3b0c75f8e9304f6144c29f87b70bf6203a43ac2df03fe226406b8395110a02cc1ff83f907fa1a6c3688ac711420ee40ad904f0d42194c75f8107111913ee0ff84fd113107fe06b8395110a02cc019801f004e00c436d86df0daa227444888a11fae1a1c1548875112a07fc42284fb0bca222206bc395110a02cc22f83ff07f20ff401384570062272c56988990dbe1b5444888a10cde2cd47eb8687010a035c0c1887502de129c1ae865b110221f41b28ef503aa3962569c395110a272c05983ff07fa19b42cc88910dae228455ac08502de094a4e5c0b308be155c44e85590db613bc44c41b9991e05ba0dac1b5036e06e41f989cb07a24612265c01f057e40421cac3f902b60e541648ab5099600cc00f82bf058a0bd411e89c7121a232c2f389088f4315e43d04acd87f20632406c3f9031a0e9e00f8031024a13c409643958686098c55a8acd074e0fe424f865308be156416484cb00620e540c3801f07d204b40cc880c959b127c32883e905922ad426583f90066007c1208acd15a3271c0ad4acd8592205a55ac3f90592007c15f90110bda205a2e7c3ff07f6173a2f6c5ed050e2baa54dc8ef135217a44ff432b87f2056a17ac3ff07f200cc00f85c10b7a0bd411c419986560662547c6590989262e1ff83fb13152a2e0b48ef4922f245c10f8221127d121624289a894fb29f450d86d713d929f636e86d113e529c636e86df142524a64948a130dbe27b2514c1071d5d27be50b86d1142523a61f088e893631b644bc49298db61b744f449258bd217ac4fd488387fe0fec4fb824f11c920d63378687094d20c64c285d912f916fe19285be8ff727fc2ed89a88ddf1bbc538899c8ddf176c37747e1820e3a823d5c5e10bc626923d1c6ab11dd1d862e58e068b8719442e146ef8bb2269219ac033003e0cd2314d1dd04710c16182862902611a063408a0a8d57234c36d88ea8d03281c36d89808baf26942f089a0895f25bc4d286db1351122e49d86d712991216045886c88bb402429f40b387f202cc7d080b3095e389422e83fb090a4b7c059868107fe173c58e8fca88bb0fec24292df01661a04246806704aa11747e540b3890a0fec35580b325be1baa059c681090a175c1fc8d87086a122c059890089170a1c35540b387f212143408d87086a01ac35580390bae02cc40b87070e16122c07187130dfe2414738808f040244d2356c1db21251aae25783f91c1216bc1fc84af1c121a042428d21086600fc20487870e0a4a443408485095e348403583f91c1210cc01f85d70066490414280d9210e02446e782591af51a0624284af07f20fec7098f8f25be1bac7da448587f612147da84af1c26175c01380eb25ee205c1468f46890b121401b86790d0112160758027003e0ffc1fd844b0142093c242468187f212bc70485d7004e4bdc2e0924121f62422076c34f01d918fe94789ef04024052242c3f90909175e2ce863f04f60ffc1fc83fb05760b042e788350bae172c7d145d7895e175c0338e25197a389a2ebc01f004e0fec21785d68c7f0fec2578e1307f23e3c00f80270b3a019c21782bb0582175e05092de8b3b009c22b82ad0582034a1c3c45f006222141c38a291311166e410848d12dd12be90b84ae8a03198418044af8a0203a41fc85c1106616bc2574541a19225ca280c3f9003e009c28080e70892297c02a9217052a3b1c79e85c11f42036417285b1127e046c92a809c8a030fe46c383fb1f1e015476390f71f450d9e1b388fd06da24ba1b3c36706ca23da265c01f20220e9c05f44b1801e089a257c5b51eb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c00f8031128a04b408481fe8447270435e809d03160fe4019801f00621ad4154865b13f62514096810903fe0e74120890d0407089475041ff87f23afc0c5845f0062061c59941f78316117c1fc801f006211944f4866f0d0e021425386590cb6155409689c1128a14dc06bc1091d7d027611181ff03ee027406b839501660ffc1fc82330b7a188c32b8929046e27bc2e78bed0d02080c19587a3046a24341388965100e0f6c0df8360865712243d5423787f202cc111823307fe16f432b81f712521b6c247883c846708cc0ff8033003e090415d823e8467088c0fb809d01ae0e54059833304661e8c11b86db0b9e1a0415785dd13f50abe1ff83f910cd08de11180d7013a07dc199823303fe0abc242423387f202cc11180d7013a07dc199815b03fe08dc11985c30db627ec301890c844707fc019801f04464b3c122c3ff07f20912111c1ff07d20aec019801f0c5209020ffc09d01ae07fc1119239038a0522111c1ff03ee027406b80b304461b6c19583338166153c1d88354844707fc0fb809d01ae02cc19982230a9e0d5632d88bf08c90cce1fc81c7075a0b9e568890c844702cc1fc815b14261a8c792883905820a0448641ff83ee027406b839501660fe40ff833306aa24a40ad8365142625144f786030d46243416082e709163c9411182bb0f45122e1fc83fb038a06fc0e3886f05761aac1118f331dd2378c84a8e4a86cb0ccc0ff85a906aa035c04e80b303ee24a42a68663072a0ffc1fe86db0daa252450d904f12d20d9424582af076d122e1fc8f250446089447782bb12210d5605981f70666035c04e854f08ca19bc0ff83ff07fa02140b7848b0dbe25142568223044a0d5415d890c895b0fe41f68f24891727a424585e711c5122e1ff83fb049e17644f2446588ca27cc36a89e888cb1b7c36b8a1686ab238c36f88ea866707dc04e80d701660ccc2a7864f06aa119412981f311c61b5c47944658cda02741ff83fd060a05ba1aac3330c9e035c04e854f03fe16a40fb80b307f20d5431a8ca70d6e0ecc48b43558c9e19b41ff83f907fa05bc25382530d1a122c1118f2506ca257436b896a866707fc2d4833306aa2a6c1aa89a907fe0fec127853e86ab027422f84f309f2154a199c1ff013a117c19983550aa617742f485cf09e626821aac3f902b607fc30184f906aa2404160882486ab17a40ff433383fe19140fb80b30dba027429680d707f2056c34e8355119e238c167854d09c6236c46f866b092612b43cf87a50fce0ccc2d685be86ab117c3ad41ff83ee027406b80b307fe0fe400f803107f60d540ff859d08ca27fc49f88e50dba2784127854d09f2138c4fb84fd137626744e88863025613ea2cec3f90b8227fc36d89fa86ab0ffc1fc854f06aa17144f086df13f50d561ff83fd0cda11944f086d7156a280a0ffc1f7013a14b406b80b303fe27fc49f86db0dba19244fd89e10a9a138c4dd89d1092620cc25682c10f4a245c19985be83ff0fe42e041f787f207dc2e0839507fe0fec4be81ff13120d54469824f040e20c44c04355872a25f40ff898907f2056c04281f7013a035c1ff83fd0b3a0ecc1aa816f122e32a22cec395144e0fe40fb839503fe262406b809d0a9e25e42ce892f04463c9432786b70d1a25441b383f9003e0a647b980b9224516761ca80b30cb648e435b89850d0e0bd6369898c83ff0fe40ad83950c0623f40ff89850576192a0ffc39507f2056c30188fd01661a8c0fb809d01ae07fc15d88d283ff0fe40ad83fb0b3a0bd40ff8f328b3b0fe47929239044624ba0ffc3f902b6180c47e81c5037e071c17a886f1dd2378c84a859d1c9507de06b803303fe007c0fb91b9072a25f404e845f07f2056c1aa82410766087c4c2875b83e6194c4ba435587620eb44c4860311f907de1ca81ff12fa0fe41aa898902b6180c47e81f7130a087c119864b8bce234a10fc97d07fe00cc00f83fb047e093c10f41f786aa07fc04e845f0066007c32585530ca607dc0f9823e8c970fe4059839506aa26240ad86a3013a035c00f80310a9a25cc1f484fd125e21440958a2886ab07fc1ca897d0066007c1aa8985040e4b3a1aac395066b173c10fc5d9130107fe04e83ff07f20f4c1fc845f07fe40b44ba409d81ae0e541fc8033003e027410f89890d7a0ec41d9875b072a087c4c486bd076623f41fc801f03fe2b4210fc39501660fe410f85c112fa2c9c350815a85eb180c11188fd075a24ba10fc21f01660e544c286d912f2173c4c085df091225ba10fc3f907fe091405983f9158e0fa4019801f23720aec120409d81ae02cc1fc821f158e0bd419a829101390cd617a80b30db60b0441c409d88ca02cc36e83f902b61a8479a82bb164e278447283f9003e009c24784fd04be02746bf42f581660fe417a833508ca056c3508f350b62295a19ac0b30db60fe4486815b0d420a0479a42f587f202cc5638033003e0cd417a91b8866b00cc00f833523ba0d5219ac0b30db60fe4486815b0d420a1c90b8e00843f035c1fc8033003e087c19a86bd07620ecc325875b917a0902325c6bd076602cc1fc864b15a2243436f8905091e205a325c6bd0766007c0ff4335843e0cd415785c38166284c53889ed090a02cc1ca83ff07f6093c34084890bbe12ba242c3ff07f200cc00f823d10ce08e219ac0b306570fe453889ed003e) (ReplayFast.packedGroup 6 0x90a081c0c5013a040c08284ef239213e41228133935e280c20189c8820b02cc36e809d07fe0fec53e891f0af60f0c4e6866b025a47741f481f3049e278449d865313ca0b3c19289b70496100c4cc84ff10be04dc9054103818a02cc36e8103123e22e4082812d825a09144f0412d91c6173c2ee89e4820b0f0c05986dd013a0ffc1fd91dd07d207cc12789e11276194c4f282cf064a26dc334824b0806266427f885f09da04cc7f84103818a13e4081848f1049040e277809d091e20a420182451065035e45d84031161031605986db020a02ca05fc40313c1027605983f9072a02740c580bf01ae0314096818303f206640ad810314361a8475f84ef0481040e0598183020602743688169017e02cc06b8183072a13f40cc4103813a062c05f8183025a07e4062839501660fe44c4892f02b61a8475f81030212214427b8972833329f44c689890d9e25e20c1c12d017e19b404e818b08be0ffc1fc801f07fa00c432781830656129c0b7868d030e0bcc0cc81a11be2065c6e941999d5e3a4c0cd8dc2830702fc327812d018a02740c5839508c20fe422b86bd0d6a0d5c34683b5052a0662096c0c5017e02740c5801f006204b206bc0bf07d202fc04e818b003e00c406b812d920e04b206bc39503ee060c4978989017e02740c580b307fe0fe41fe81f9158e0ee4827865312e614e406b41f7817e06e632783051069060e05f809d0316117c1fc801f006203140dc84f70ab204b40fb809d0316007c0628031017e06e427b812d08be15641fc8949138a042475f853713da060c17d41b9837202740c580bf018a007c018812503f20fe40fbc1f702b507e622f855709de15620fbc09d070203140c5839507f2240c1df8295164906e604e8169840a21b2062c3e9017f02cc0fc80bf018a0416494848f107103160fc809d037202fc4b28369018a00c40c5845f030e02cc1fc81f704063f5c4608169194220d4082865b03fd02fe0fc80c5017e087c16182d70cb620d205fc1f901661b6c018809d0316117c0dc8187072a24a42e780bf0d0217644ff82af101907e60628031013a062c22f81b9030e0e5405983ff07f22614111898902b6173c35086d90d0225e40fc88ab07c215e436486230b7a20c2111c395130a031404e821f065620d432b833512f9087e04e818b003e00c411a8354818b00c404e818b08be06e40c3839501660fe41b280c5130a26343668989017e087c11182f50331088e1ca80c5043e24bc4c280b3131a1b344c48365013a062c00f80310a9604b4174421f81660e541b280c5017e26144c686cd131208d411b40bf813a062c00f848f017d0316059839506ca0d740628599043e0bd4161421f806202740c5845f0372061c1fc833b046a0662062c0b306ba0e541b28031013a062c22f81b9030e0fe400f896506d20214101810503fe0ebc11980c483ff062c1fc83fd03fe19641d384c4820b02740c583ff07f2007c1fe8031020a152c0b78945025a27040848c90840702740c583f9003e00c435e81050a96251409689c102123aba0dcc09d03160e5405983f9003e00c417f836504060d7434682e7239604b416189c1128a04241bc822303723aba101c0b3072a0bfc1b2809d03160fe400f8031130a263436689890d1a0b9c8e5892f025a25cc17481090d7a0aa41ce821f12fa080c47e436588ca23fa17fc39501660ffc1fe904f06ca0bfc49489851362262217fc09d0316117c1fc801f00620b9c32c812d0aaa0bfc35e40c5818a06621b2c09d0316060c7e941f992a2062c22f83f902d23c042ac81f909e221420c1c45f0062061c3d0818286bb27bc36d86d514350cee0c5801f05e7031416080be846f00c404e818b08be0b9c0c38acc846b0b9c04e818b072a02cc1fc801f046a1af41d782f306ba031456886d511f908d616b865b106a00c40c5845f030e0fe400f8237131a1b4c11a83af05e623f40628ad0846b25e40c58ebb07f208d40d381911ba508d61fc82351de908de16b865b106a00c40c5845f030e0fe400f86d508ca25ac2a58369024e0cec11b835d85ae196c41a83f9003e0ebc17980c515a224521aac12d09760bd2199c66f0d0e021425342f5813a062c00f8031025a19641ca80b30d6a0e9c343846505ea25e2174c0b3072a0274195818b07f20ba44c686d312f2152c4b9810903723abc1b7838712a10cae0c5845f07f2442c6338c8e85d31a1c337818b08be0ffc1fc83fd006205bc253865912e615540848fd71d5e060c1b7835d12a10b0e05983ff07f20ff436a82c30cb213142a584650cde1a1c04282e8858702740c583f9003e0b0c35e8b25052a031217fc39d018a2c9217dc3f916663afa161c09d031602cc22f83f90aaa0b0c17d83ed1d5d0bee0c5845f07f200c41208fd703060d7417d82ff125604244ab42ff86d22a2a17dc8a7021222c2161c3ff07fa06e4120866f010a05ba120c9c9021225320dcc3ff07f20ff464881b8820b02cc04e8395130a07dc2a589c10316117c1ff83f907fa00c416b82e7030e25941b48241058621a40828c9102de3aba161c65b05ae062c1ff83f907fa0cec86582ff02de2fbc16142418316007c0188241024d0b9e32d868d07361ada120c33b0cb6062c22f83f90062061c4b28369046608de17d8ef5128608d60c78df084670fe400f83af05e6031417341ff9382)) (q (ReplayFast.packedGroup 6 0xe0898003021d035e038846f1fb6000c84a40c588061baa05fc01f11ea222c36440b380c6424a051c4770872109c86c8424813b10fc8f2406997062e042ee8b0a803f007c04e4033807200c60d486ac804f19cc170401f803e03141648026803f007c013848d00d1007e10181b90166007c05f866d004e0ffc1fe8085091a123c103824502de035c01884f709ba041407f8033140617a447940338cce00cc4ae8979139a217c47182d10796022c197813702aa1ca443282470492247c4c589e480670b3c36b81688063028c06b401f84c6009c0718253017e007c018830b060e0cf41a486bd024e06d42a881250266060416084dd0066047a093c253062e060c12281268307123401340bf85b21a3405f413388be0ff422b803107f6061c0c0858309ae060c07d81a303223a6205fc66d0c9e129a019c36712a200cc49540a3817e028c2a041278166035c0138133017e1b5c164854081471b5c0994069824e01a40518657100506d62a580a28307060c4f98241118d060e0c188b90ac622d20c1c5670ad62732034c0d7010a01a409385cf0306282c2ef8a128307195c41a412781ae24942e7824281af035c4cc812712de060c16b89a4830725bc0da8183135d06d604281b50189060e36b80b2824f049c01382b3057a2464480839904e22552093c0691351035e2478027804e049c06b8829010a092c32c883505863094059412789de060a06bc2c30166035c122812681af009c24484a101ad049e60a824b0cae073a019c37711f1009e12580270c9e08c40594027806600c400f80271056049c410883905af1b7c05942cf92fa1b5c5014231846220ba161c127104108c6093882104961b5c0e7c3331081049e125808505ce196441a8841059e049c41741b58c9e20d2093c12704960fe41fe82e70a96196426283a7074a1af2093c24b046220bc16184cb04960eac1738551039e196416b845f016606d43698343024d0b0e12583ab0586210434385a710510b9e161882885af0fe41fe855109890b0e12589471082092c1ff83f907a61284167882f030620e416185e71065060e04e824509f2060a167c0b304961b4c101883885870b1440942af8fda09f46f6424f8a621da2125c0691079090e37788831342179450340c5818a01a44c440a380d2028c50d413d827a2eda120c56513b908f6231845a846f0fdc18940ef806e03ba11ac37f070908ce28d90e4825b01040964223808a1022110c47725b1087e2c98cc08407193c24f40698d3601a2044c001011107fe02092a480fb01f444d41f9886a423a0fbc28f1bc9066601d8772825b0a3c95e4107807a224a081c3f724f901a609680b300d2040c1648033003e009c01888390db220aa081c489025a0b1403485cf020623ac46b85df11cd040e2e785d70b9e17ac2f18a0681af060c04e4069820e13e408384ef025a028c04e83fb0332040c0348133139225348ee85c709c613f44798a0f13ba21c419380d6833304b4083849f0c46165c4d54183906620942018828817f02fc4db4107825a028c059845f003e115c018818303320b7c0fb89f300d213fc279887109ce154c4e4812b020e15f429a858f1da507de1ea83a1093d06660968343048a0b140fb819901460fa44a641f787d2233a0ccc259025a02cc22f8033003e009c01883d507e60afc164823d1056206c41988170746088430185570b223d2a0c1c12d0146127c2178245013a188c32987f9026504b6062812d048a173c4be89810bb603142cd412d818a261405986d912f2122425785cf025905a62f488d2820b0fe41fe86530989028e05180c501660414366898501661b34093c2c9107104160628989059220f2081c4ef05ae049a06bc08b08321512051c6bf0166117c00f84570062028c06b84ff09f213cc43684e713da0fa44e2855313b215f44a4812b0ac6041c2c88ed281af091405180d71351028e122808502061afc05986cf020a2784277812709fa091449f84f909de007c018812b09de26ec43181070652267404e84e313a2028c4418419086e1512051c3f9003e009c1fd8259014641ca082c67d01661b3c333809d0c8a05a427f84f909e6217c27383e9136e2734082893a82d302cc367810302d2060c0cc8897136d066627783ff07f617a446d824f0bb626f20c1c99909de26420b4c67d01661b3c333809d080605a44cc41278cda118422f801f006213f432a84a70d320f441c98c03024e04d20b4c09d0806191427e83e909c621544998995020b124c16785b50b5646f417541038d7e031404e80b3033213bc4b9824509f225f4201896e818b027405983e5018a1afc368819906ba13e427782451352271420189fe818b03140818a1301660f9408284af02d217ac3d14169942602cc25783ff07f6093c096c5df0d01041608180b3091224a2081c245018a27fc04e810313da13e44d4840309de2712081c0c501ae26a427f820b10d9035e4ff809d085e100c4e2865303e62a6a062c0b30dba031408180d714fa2fb431181f30259035e08180c5013a13bc12284f9131604cc27183df17da472436586230cf61a4c2ae84fd03e6041406b83c50306236c4de8859136605a44ab4183880623944fb886313a225840b4c32d049204dc20c82d10999041646b8991133a21544ca895513420cb41248647026e19ac24982d10782) (ReplayFast.packedGroup 6 0x43822f8c29d1ff22d8a2f3c6bf03a603d22ebc5af081a1cac2eb92c48bcb43ac8e645d7880a173e34d92f0874309f41d042458b2a431c1228aee874308541d045ad8b5a15fa2e3c2e117fd17162db828b2491170e5ff835917f916fe21782590bd6178c05284f7154516ce44f8447245e2a1a097c071025d11f623e851b04610aae21b82aa8b5b23a42be45ab8b5e1f722d3c6e71e69134e4598c6283c31f8c17e407589a6078403a43c38fee0f0a2cec5b504050ca681b832883ab075484943c38c260f0c2ba45678a2a159a22fc28b095206c422f44618e02036219dc4a908c107160e2833a8b37449476d4587a24a3d422bdc7491499080e101879702d115e60728cf6897f430c25f8d7a8117022c50e45738a4a08c22b3c5f720ee466a2b2c27d1965158e87589388ab316dc0d6455184ba3a422a7c5fb13b631b22a6c28b24b50c9e29081bd22460c9c2ab454b83e2051c8f24545834608622a0c7391e190b0e0e98ef88297052c16144ff85020a1435d43e1831612ca17ec5ff05f90c6e84f80ca820f041c3938cb0829706f4290814b08fa13442c987e922ee212488a8922858702a423e84d10a360b0c10f84ff04621d8c1f08ae103da0c6c812453f807a00ec7504537807a00ec7544535807a00ec7524531831e278a27fc59314b913ee28a861889db08d405344e1858a043a266c3d706dd132e312869e896316c40c144af840603ea1fdc1db07f512b62fb829d05020854651800d1fd5129e03190a8893b1c4c14e922b2199047e0ea811e88c71a54231436f86b61a541b744938272074451c42d18d420b421e0c2410b4e40c48f8406f878201ba245d1e508ff11fc03f84d509a208fa242c50d18f1119e021922914b1119603189d288c71a5c118446181e201242898193035a28647c28201207102e62d785c108c22afc05c8a4288c317042d78afe88bf1a9c2db913708be1e1422991f688bf462c89b41858a4a061222dc9db0e0e24c222bc27b119907760cb81dd01e2466c52390b28887073c5e1443d91aa3972216c5b51a010f3e3509016877340a450c419583421ccc0ca40cd9aee0ee2039ca8f0cb24b2a037c4730b1a143448e806f0f5e17dc63c406f83b6143448e81ab0f5e1ee4389879918f21cfc84e806d019a15cc2fc820f00de1b0c1e780728857276c3be441f88d6276a1ffc43522f50ff64598cd0816b418c05a43fb83ae34921fcc473061d0fae2d88e4e87bf189c439431d80e2095a017c02f06390f6e2d885af1e6d0f567a082e51d950f4e2ee861487a3136420743cb89de13e48c64089807a02221e2c4ef09f2103a157c2af0fda37ea076c28301d90f0e26385c908550f060ed8683214a08621dac1a115e50ebe12e8f3085c30c8c362869104610226172827d0a2a0b841a7819711861cd4044873084f317fc14e827904050eb617283bd1fba05c21b7c36f166202b4118439988da16ca157c363055d0c7600d839886230c4418e436788fe0d9a1d4c4bb24d10e9e024863e874b17c491843a38b12294a18ec31b06390e8623a8ccc84e309c48da439b97122db43688b86873312740a143958bba2a1a0a1c14309ad0e4e1f4849f04690e0e5578382870f29dc54e86d515410e1646e8a95216a1b7c5554383a14244c4190437f946228e41bf8a2c821f29fc08790bf14f50dee5718ac915e22be21b8caa51792307c3688be486d70dac5658bd686d70dac1bd837117990dae5dc836b17790db65328a6d06d60dec531423587062da411a8bc106da2f3a1c1c3e517762da21c0c5b503590de621b905286ef06940d6436f8d2e0d6a1b4c15100ca3de21b3c07f2122138421640898e8e1c8c044436583b6069c10c430f80ca00ca16ac30f22c508fe31c80d0837301e422141ad94321ed40dc411185ca06b425881108433163c8d0411980820684825909c822f18cc31184c4822b02b407c803480fb086402d80ab00fa4a8411f8115022e046416a435f80b604ac6f382d486bb3fcc114435780d6097c1aac03f133610220cec19d00390cee14892e4866b12d448943338352068476b432f8d522b7a138c01b23a907ee35086e10dc617640fd82710c090cb66d984111b5d0c4e70c83131c0d0bee17d8d68865735ac01b8e54865303c40cb8110864f006c893431f9ca200dc6b343199c9e00dc6b243178cd61082189c4111a3d0c1601f83831d550bfe07287a685f700dc72942f5850220ea179ced521ee3efa175c0db0c3618ea174c0ef1a510056023801485cf34ec01b8e2a85c3065c0788215069e1ba439888c285b30d3c90742d78b623cea16ad28d22810b4e7ca8f4d05b63dda168c6a701b10b3e5638f968427084c01a42c3863e0c640f68586857b108490886128567146c240823084f31d5c4a7427188a62362129c5fb050a092e3538059231a104c25085a912360faa124c6a70305091e0a8865c832306443b8401f803e0ea2122c01f10b5090e00f87208287007c0a14115803e0452120c01f0d1508c600f8466806b007c01a420384fa2d520e7d21d083d060e2fd827d030506e6254853c836b1a5c1af4191a01e09e20c1d2451145060614a91c282df00f41c1416984fa228a0aac2d305aa1b92099c1dd08e6067484941278c8248c444f8df9097e137c21e411f8a2620da089c03f0815043e36886d5155104162ae81db22c1))) (q (q (ReplayFast.packedGroup 6 0x6c10e802a82cf006c0d0804102ce3ea433491631b1e1c3c385870d00ca05442c286ff200e3ecc7db9061011a17a43da416780e219a43a88d970ca2368200dc02b0036051622282428037059c01581a100363ebc6c784730f45006e0d0804101fe11bc0389095088a12dc21d89130036095c8498f1b1b3a074c0a889a7037e05120b3c411005700ac0b3807108ca07ec6c280eb25ea12aa0fdc041212a3c1c0fd852100e2119c255c2571f35119e2cc84790ead07ee02090951e0e01c423781a11f2a458c01890930e1e1c1c3868f9b03a616143e18789200e11e42cb85250afe160c26386bf0842056c0fd8fa288cb00ac2dd416780563e340b38f870b3211943fb8d7c88cb3e3407586690cb63e220b3c02b0082458c38387130e1e1d547c68475053a41ec82280cb1e66059c6be42e382a612ac1718af485bf207c8b1421d9f5e1a54349869682273e6c21d8f528057031c33c82df0ffa1c2c37f870f0b0a0684884802b0cd2363c6c685af258a173c81a402b8ffa1c2c37f9109022600ac38387131f5e11d46c5846525ed044e01587fd0e0e1c4c3418257228e018c97b904c80570b7c0638599005603ac22592070cf210042e081a1043a044c7d68faf09663d0210ecf471f6a1dfc7db41138b1e04144238a908057031c03386790802170416f85990ffa1c3c2c281a10f4a16bc0899035005611e428d84a10462154c2fa884c82271ff438587230dfe1c1c38983f503420104233806502a21a0c0468f41043a16dc146811288cf1ff438785851ac6363c146900a85bf031c33c87f90952340416f862f0b5e119a317cfb322de3d1216fc0c700ce10bc3fc84a91a0216a416f87fd0e161bfc0d080410c5e01940a887348c5f1b646c642df81d6229413590af014a0b7c31747f99f4e0c6c7d4466981d64bd218bc669062d1fde14e847521a223ea089c00f0e161e04387874721be044a3f6d2270e0d1fa60d0804103a905c623a829d1ff241ea088c70b0e461bfc387874704be0a241729001022205c421788188caf2a4c8fe919108f9118623080fa8b770c6c0ad433580be0cd42dd415d88ea17dc0ae82728487146c25b843b081e244c42580190cae443412147e790124ada28ec4cf0a3a4b223b8c5f715790c0e0d783028eb30a1c3ee46518dc63692315c95b121506560ca8d9a847316a43158238875b16d414483ac8b47010c2a7c28d0b622b5c05b450381b646621aec47303b61dc43414281850216c412f835d152d12d62c7837087bf1114489840f0a12140c00b83df0ca204c450a830b0442135a20cc2810a9d050e02c8417231a1d6425a8fd12062167c2d18b39169e050c20c8b3c8fc314343eec5fb1dd91ee62d487b48f6f34741b48dca8eeb11cc35787748e3b1c743ba47b591b2114c34e40298896057c02784bb0b324a7c79583e9005204aa3d5c6a10b2229d23d2c4371b191e8e0ed8272861f3e647c9830f1b051e862d78a9e8f3f16d4775479788621532080c5af02011dd61fa8b408dcb21fc37247738862354a3b8c58d13691d8e21787388eb748ec3834757886a0e36487838c8e7f054401d80650f9a1bec34e838d0e6b17a40464733886e097c7548067242e372a369c6d3080d1ca621b908a8e4f44cc38a86828e4310dc12346ef886600fc12346e58f9a1a72371c5fb050e07fa36fc5af10a51a2e5fc88bd17f91a060d284a914320ddc3c1850d200e446c710422f88621a02080c5fb0d15005610a82810b6e01241fa87410e5600541178101226d1b7621f89f88db73cdc6fb8f348d9f3d2c36785868dab35946b681a509521b520cac1951ab11b662d790348dab2864369c7b522351b3e4fc8e908d9b365c6a48d6b08be35e20dad26d036a08c2361c6a70799189e31392ca81db074c07646ad903a410a355c28710211aa62fd828721351a7e2d8825f05021dd22f0cc0f1816178459c469d8d42181234cc0ad0a4208c234bc4731b1e0c3c7d446959f5e44847d44693894237e21a8c351032606a46ee43c9815a0f22348cd851d8a1ce4783468d8b82290a345c2850d464a12343c5b105022a5a340c5fb0b5e012c14089268cfb1f146b9467b903a446a339c7d3200e3212337c03d007636fa0a2cedd028a3d4a333c477088201e47b3457388f215ca0a2c14501f5198e05781a916ed069e0d3828f0d46205218dc475053a2504143800500020c6a330c6591f2119760d98f928cb704147c7465983b6277a233c4671e85177e511848f156d16fe2df80a5149e13dc2ef8a508cab41f4180866123e116ee2dd890a8ca743dc707464b8a4a221c85646478be237a2322c5b714f118fe8a6871522b508960d285f70d42446c3db87b30b0a1c8c9688605044a000a2d5cd611a762c346a6453f852a45ca1e6c5b1007a097c1e644ad8a2601c460d41fb8b2207ea1e0c0a90781091623c8244893b11d4256437d88ea1272088c289022107f602181fc842f012c2e2419b86fa085a076c19b01d910a621c8428862310c42d54309807e14fa017c309062100a6014802e82230104088407d8c5a01f206fc47501bd0e9e25483a68c73090435a463580e201946a0435986b21b1434885528be311d42f84633932e2ff412082a90d6a1964207462998e23e6230dc81d14f1180e68d8e0d0dce38720a2c289028917e60749198885311dc214924f002e) (ReplayFast.packedGroup 6 0x6a47e280c902261ca47cd4113819200e403280190226054c0998fdf1db9054e0648fdf0226006476e8ed719b610ec38a8eab0e1245c47704113803204640898fdf1dba3b5c2cc843b096e148475585550d0606fc38a8eb90e120a2488e41199fbe3a72089c03900ca00647ef87ef00623b72064c0191a923f7c6c28d9d100a03246ad912f1b2d032600c8d491fbe3614022847322c600c438380711b1e11dc36e4019803211dc0a9843f155e044c0648599010a05740d98221084e131c26781191b3a3694239858f0ffa0a943868d5b0e7a0f241b285a51af206fc49141198636032400c81b30442054c21f815d02aa16941e48119022606546c141b3803210fc064815302ba044c03181b304ae0c6c6cd41b3803210fc064815302ba044c12b8d9c82bb47f401086568193044c00c81530192057426881b3014636120d9c15d0ffa1c1c3898019087e47f40318fe710d6165c06481130342054c02084750232424c1618d5082bb032408981530082057408c8d7f1b0203ce079916282bb044c00c843f02a60572064c113003210fc0a984770ffa1c1c06481b30636365c4fc8d9c836709846ca40c98ffa1c3480387071fce1c4c1fa8113003210fc0d0815308ee0104268859723fa018c43581b308ea424c06481d30bee3be46ac41b38342165c26884771b4206cc6ad85250423079c10e857c82bb11dc0208d9705aa3672089d16b0ffa1c1c389811302ba41147e2415d803210fc0a9847701fe13442cb8a9323fa008404080830146047c81286370c4a11f426292008227054403280410ffa1c2c37f808d04b21c1c3898fe710d60064089815d0421087621f8a9308ee2abc04287e6842310fc8fe808300422a4c90382c120924094466857305023bca0d9c597043e4c5477c850b1e2a2364791415d8b2e1ff438787e3003210fc0d0815c82271fdc8b587fd0e0e1c4c0328fe710d61c2c37f80191e3606cc7dd83c90bea44243428112836745ac7e4916b0ffa1c34803870f0b0a00640d086a1255e446c22984a109523e6c8f085a9050e182a088c1110779054e0a98a3f0031059e2da876e82a7059c10e815302ce006489281b3246208447a681550c62167c0758f4b0d8a3d3c2d786c1154108460b381a1042216d44ac8fbe8423059c00c81270efe19720a9c167003244940d981531f75059e00c912503661904263844108ee37dc1088167085a3d4a108c019024e01048b1870f0b0a006422084770c82131c6fb91250366090c10886da848734042d7842d0b0d087600c9125024e11dc0d984410c82131c36d866102cd084600c91251f320a3431441b3998e00620b3c019024e1904263844108ee3e6c6fb8f9482ab05540b382110636006403c843f08ee22b40d986ce8423006451f81678ffa1c1c3cc801908ee10fc08f84c70fee11d418d8d9b194a368a0aac1190b75047e87e84268233006421f84770146131c2688127023212dc25e84d909be137424882c907de0b8431c87f7023e37dc6cf81358b220dc208fcd93096a366208cc0190146134409384c7087e244c8f08017044241246ba811902a2019400c8135087e244c00b822100be47840d083df142a1624490811f02a73d243bf8fb8823f01940a8804122c6418438586ff011a17ac2ef4119803210fc489805f026a046400c84771bee047a09dc58f027504d621f891300be16641ef411f9aca1dfc6ca41199b36364c6b381fd1b3d03ce1be8706813f1154033406d88964bdc1358b09215e2b0414881348057098c27b8552803717dc372401980da00ac0798071013e006400d843b0822358c32c8d8a81e701b404f8019003600ac079843b0822046412b80fb0512359a08cc43b0822068402080b702321c3c6b38755095d03ce015801901e614840df810d8b322172079c01b08ea1fa4036809f003200ac12b84111aad027e00c81450055006600d809f003201b4334831b1b2901b600d847500ca01b486880ca80db0a7400d4019813e157400d802b02ce087421a855d0082458c383871313860a8414f878908ea01c418b83f702aa44d4036870d200e068400c815304021db43d685cb084213248fd84970a79006602091630e0e111403883f702aa1c3439e8711023e11e423a81a101e612842528df91226103c00c805f021a142c10885330a5e08c42d08597221a433c32f8bc6821b0fdc63b87650bea15cc6ac40f38aba01048b187070f1211d4038831707ee055438989c300da1c3439e870b0e461c4423c81a115ea0434079821106061d9433f86490bfa183c3ec91570841084638989c305420a7c3c4847500e20c5c1fb806d0aba114c2e58421098e132406487ad0b121db41928210843b01048b187070e26270c150829f0f1211d4038831707ee05540368711083a298430785cd0eca143c28884c90f521eb43ec82e30ed9059e04f801b02ce019418d81fb8cd236320b3c04122c61c1c38986430035027e00d847500560684020816703f6458c383870b0e261c8c1be89d3088a018c0048065013e362a0fdc1671f4a076c0158445003611d40d080410ffa095c139870b00c600246c48723013f03ac6fc80532036027a0b3c04100360b7c00d831d06363ee200dc02b0036059c0fd8071043a095c7dd421d808201c423781a122c600c438690071bc236746fc84a11f92446c7e241fb82ce)) (q (ReplayFast.packedGroup 6 0x75208fc03302a600040068dd281af00040a98d151862347c04280330b5e047c23c8597025e142c2898d0f01ae1f343c48b491a2e10fc2688a9323be067a097c001023e165c01981531a2a347c1fa85f708ea07f43c98d170e2a1f6c21f91fd094e24f208fc0330002054c68a85af07ea347c68d801b1a41035e68f8a791a4100ce0a980011a3a3814000812f1c1e10fc23b83f500ca388c23a80331c3a134408f86310bfe035c31f85251bb500ce00080331c4504be2198001025e388a0a9c0011fbe054c7118d1d1b9608740798652843b00040a98fdf0f6e38720a9c1530002347c10e80011fbe37341b48e1e843b00040a98d1f088a14b423c85971c4e03cc35085911c2210d431941539fbe000410e80f30486095c3508479088a03cc2cb8fdf0a5a16440a9863284af00040988d1682a717dc23a8001086a054c6e242439c26348487b8dce843f1ebc3e68a7910320d4a10ec5f708ea3f7c000821d1a363724710815382a61cfa10ecfdf0002143410e8d0d0dda31fc26380a31b8908761be87af000206941b487011a41081e28990f9190904ce2e5813283fb0fdc23a87951691032e01f806508ea032c38b86ff0e361f8c38a872b086e46dc1e9840883f710d433241ed8bee253a0eac6130bb21b820b8c50d07ea17dc0b841b380ca17c20cec311239900462d792c4801b067400684750022067628985f708ea18fc16e80090e6e4c320ccc91d090a1eba0b8d0f90f8d00460088fda82cf16d450c415d82a243740cc415788661022099c29d0bfe43b488b4131853a179488b411d85164ac208ccecd13d6485c754411388622d24067c4950f15014e14e84750ac6033a010cf071dfe485c3738ee8803336146a884ad1af9001e21f8a928003014c0108001000e00640638145022644bc08c8d831ab2019c022842f212a055c0fd4119818e17bc0108001000e014c0a2815a8227051410f8d46816709041c7402180020064063802100a6365476a8fdf0bde3e4a040c6bf22ba1992010c02101020c6c0008019018e351c7ef8d8300ce044c0e981a9085e01140008007004211d421887a5016647f2089c0c7000200646a38fdf1b06019c2178007004211d4089819d1ab210c43d291fd00c604ca089c0010032351c0898006810300847f4916480a70c6c010c0c7015e0004003859708f20574029843f09a247f4549811f0042189431885a50b3e11f406b852504120d441638081060e04c47b88507023a2b12040c43f23fa02042688597043a07b42c040d788f213442cb91692629014e06380190002001c06b811900a617bc7c6415d818e0064000800701ae046402985ef1d8904667ef8ecf01e7134405140d780a600e4000800708f2006484a859701e610047ef811901ae14943ad916481e70004003859700a600e484a846f00ca11e400c80c715763b14783912f0a4a3e540d4909303a63d8206bcec5028a3b5a029c0011b42000400c8d491fbe361400385af1402363c21f91fd15260084041902508fa365c8d181a90e1e1c342c290070f6a3692018c43f02b9000600c80c7089603ac00084110b3200748158c9d0062014c033843100323b440828eca80a7006476081051d8d00c676286791d9d0006075844b003200040798031224a06e423b86411e5a3b72018c0f30002014c00c81671d8a1fbc1998ecf008a035c8bc807100623a7438387eb1db9044e29289e70225059e075883f04b24c04000805302e23e340b38f4482e34c04079800100a6031c33c8f9f1e763e8c0d4828d0b621eaa079c00100a603ac00c80c71f2a3b5c0dc86791f51000600c80eb000203cc22581b31d924c042e98f3f00c605c20d9c0eb0372331c76a877f1d4903ce00080530032031c07986791d7d03ce2e5841701d6112c980883f133e2a1c2188f350efe3e4a000c0530cd2006400080f31d82468c383878900322d247658cc703aa166a079c001260203cc7ce8f3703fa3e62079c44b01d6174c03184750fda468a000c01901e60004022804303663b1c9808f3c836711d40ed909d1fca0322029cfdf01d63adc6fc84a10366014c44f8a6f245e112c00c820703b644847648ed90b9604143608a4523922a9a103c05301d6227c537922f1bf23b2c2e585b30b7e09ac76d81d58efe3a9a0d9c0191dae448476e4133808a0752089c4790b2e192a00ec83f0896166425d929f0412081c2a94007826606cc7ef8113003a001c23a80c70bde3c14897830e836706cc00e8019018e04cc76d8ea907f23b5421d821f8bde3b0a0d9c0070e3e00720cacea718123b2a0aacfdf1e0644bc7c841538e262752089c01d000e3fa4298801c81931434616401d803a04cc6cd401d82a604cc08980450192001c079801d1b29054e09980191a8d04ce18d8006803b20140ed804508ea44bc6a9801d087e45e4849870f0e0e018c6ae87e30f321b042c783c28227001c18d80190265032600c80c9022604ce6c18fdf1a8d044e064807107ee001c2fb81131fbe36048a1909d1aa21c54897905b0205044e00380c90032351469f80710032427438a8709020645c42868d3b0876350a064c0c70cf100ce23a85ff0e3a4112003c0c9022600cc09981531f2a3e6c239912f1e0e336c38a80071f3d054e06480c70bdd04ce03280191dba3b1428c8019050e3b82019c0c900ca04cc23980328267) (q (ReplayFast.packedGroup 6 0x2d248848fad166e366a00cc0330036015400785b10032025c06783cf1dbd033e0d2833b0952117c03780fb0f8a3c7204bc0551f3a3b0453c83910fa603ec80387c5190a3c0a00cc5b10036485c2e0805501d2165c7b69207203210bc00c80cf012e34fa067c01b00aa18d40078475092a3dfc37e90011a81006600d80e9240e10bc2cb90191eda003c23a81a5008e006424a84a922061e2c3698b491b21006600d80e9240e10bc2cb90191eda16c490b85c1012e361c00c83910f8a35ba04bc01b01d240640078c09152216447c74033801e1434019835d0d820da400d8055019e3b8a019c1db0b1a006c02a80e9001e11d42968097088a187406087c504f600cc2fb80d704960362019c11b0a5a006c0748097088a015430e87c500b2104c2d48033001d046e00d852d00aa03a404b861d0f8a033c77180a704f2003a067c1db0a1a1274007409783b6143400d8055001e11d404b811b019e127476140cf8036297c13d800f07ea033a08dc50d1a8e34fc2fb83f50f261ef40648d4a812f025c0d2858d0a1a046c6d185591b0d046e0d2858d0a1a003c00d8b37070202f67d088431f1d025e0d281db0a1a003c23a801b01921ef43d8874f23b623646c1863d14bd01be30d911a80bb17dc1cc400f8036003c02e811b0a5a03a402a806f048607f40d2921700aa03a452f844b1512073c13d80bd012e3f2407d8f9b0b22094a05ec52d0d7a112c59b8a5f0152029c7cf8f571f663f2c17283ed0d4a050c15c8bc0812f07844298f5b04920362037c01b242e0154007805d00de352476e8ee11d56297c22485b704f6079a037c01b001e017403781a50036485c007805d1b3a35ac286858d070101be03781a5242e297c59b827b108e10c47d78fb710a63eca037c4a9009206940a78fc90da63f1202ec52d1eda08f40748055240e35249548da11b4a10bc0d280490da5003e00d80e900ba03fc0078597010e3adc9039019085e440c34881331f1901760078597003603a402a92171d6e3b8477285c11d8a16bc93a400f8036003c074805c801f006c1b4800f242e3d4a007c3690036046c01d806502a2023437e872f0df61c4c4358f1b0f8a03ec3a08097034a03fc08582e5001e000c11684a1095216a48f8811e80bb017400d80bd026206ac02a8153193601bc76e41538036015477040bd803602f40a982950182047a098c0551d71046e00d852d03aa046c0748055242e093c08f861d0f8a04c47708eb91dba17ec0cc41318a5a006c074811b00aa075490b824f023e111430e87c50d7a463425e830102620da47a98fc501f61a84535424f9d6e208a08dc1d5003608f408d824380aa3b847628d491dba11142bc858d04a63ae211ecf6d1b0a08760748eb6823703fc0ea801b0a5a03a408d81fd9b3a36142c684450c3a36843e282531af1046e00d921701d2075412c8a5f08962a2405282bf02363d4c7e48fc50df203ea08dc01b0892046c52f827b166e11cc2c6821d03fa11441fb91eb1edd08767cf80a71eae3f2c90983ed05ca13c45de41fd8fc207862d4889f05ad07560ea801b00aa07846a48ee114be3db422485af04f63b740f3c18b10a63b920f0c01b01d207540d28049095207847b692071b42369421786d283c3006c90b81d503c236747a98b371f5e08bc7e241e1834a14342c6814f0bd206b20ead10502a7006c90b8055060904ce23c85970a4a0e32098cfc906d23b9208fcec506d23e6a089c23d0afa148c3478230819f11d43ce40818862033c6654075886a492a019c203014d006e08f80010066044c09981310b5e03ac0a985f708ea02141fa844b03aa318c70986a10036081c1dc8e0d1baa371423c859700ea02020eac0010066047c0898133026216bc075815307ea44940dc81d51b92006c6e741d5823e00040198113026604c42d780eb02a617dc23a83f514320ee4340824f0ef9054e7088e27224a06e42c886811b9904ce00081130066049c7088475023e112c3348e131c1a076c06b41318226047c01980011bfe381c892864108ea380c263858d03b6311c3de8cc7081a38248d68a788227044c0988417023e00cc225800101d6382409985a9235a4c04452806d00ee1752099c1130262000408f81330bee0fdc23782071ba6172c038801b14f2380c3e684790b2e1e243cd85250579044e099846f0226047a099c131023e00cc225852d0002381c2d784310266387c2cb8e270b221a843454133806600040988e070862053c6e6850d023e16bc23783f72602389c6f686a1083104c6038803300023f7c6fc84a102623734099877b1c3d04ce3348032826304c408fc0330002388c23a811f1c3a44940998e0e823f0004711847503b6389406481e10f81035e10f87990191020613381e71ec500ce0a98001006638240a980010102380c28681d501ae1b041ae4033810200cc0ea85f701ae00041fa8993033e1df4350897b1c41020601981d50bee035c000815308f2165c0fe877d023e149410889931bfe172c21a808107310846292859708f213441088ef8823f07f43be81d501ae00cc4c9811e83fb035c91081d581ae00040a980331c0e264c2d787850b0a0754227869d1c4d0756000803301ae054c70389930efa1c4c3418e1f0b2e11e47f3843713ae1b1c0e98ddd1df214949028e10833f00448118992825f1da43c988010fb6) (ReplayFast.packedGroup 6 0x2d7c824843504423842016c019006600040168d2100ca00ec0a886830e2e1bfc046910904be382421d8dee805b163c00c86c103b600cc2cc855d0002031c08282c9090e0b1c01682e115ca2fa40f781f507da4b8455c820502a22bcc0df8d12806716640068001010e03ac20880330626041470440338b3203ac815844b08e61574007800107ea01240198e271c22076c2c785af08622c0420491c70efa2ffc3c489db0ad2474201ec5cb0622184a019c049020a003c0008e1300e2332c2d7843122750066239800f0002006401e80331b9a166403c8dc307ea373c1f6858f0ace37046de92ab0d36050c80b8dbe80f300cc0008153007900ce90b803d227a03a42ae800f03b6025c03c80331d5501e62ae8019007a076c04b8079227a03a400780c70b6e16642e08a911486082c0fa92e1144101e689e8078812f17e407480c714be112407e813304f6062c0f780b9227a025a05cc00f080202e201ec00d001e3b5c000803d1b8d0066007800d000200646e38ed7007b485c752803d0366350a01ec00d0002371c90b8ea5001e046c76b4019803200f400081631b8616646e6855d018e052c0ed81711a1a112c0758dcf24f20b14572813d014905c60ed800f0002050c3a585b71b7d058e0008153801e373421d84111b7e06cc686414b80023714164902a807b485c89e8019001e00f475580e9026200ce8158032807b003c03c801901d200f481581310c6a17c2098c2bf14bd00f6074800f205600f203cc079012f003c04b8ec480f344f475040198002006403c8d0d00023734341871b0fc60bf46e74079803200040068dc70b3203ac22584112056373c6e18dc50b1e10c45ed401980f2157406380e90f8a07bc00c4079801a000403c8dc11d663ae489e8eaf242e03a435d902b059a3ac203cc00100f204c46df8143801e00040068dc70876370c0a180eb0e4e34320a1c001001a371c21d8dc31b9a40ac28f8dc4826301e40984133801e3aac89e902b09fe3a8465e8ea28263076c098855d001e031c90b8eab227a03a48158a3d03de03f40194131801a485c752411b966e210c76440798aca01e204bc0e92056210c75e4079801e00340008dcd1dae03a489e902b1d8a00f61178ece801f01e402a80e90152003c006803d0cd2165c9038eb72032056c21780590bf209140de80971b423b8439c8f1e812f01e4007803d0cd203a42cb90191d6e056c08d8079001a003c01e866901d2165c80c8eb702b6016405485f9048a06f4903842f00aa04644f5854080b33efc6ca89eb1f4d00f603c8055001e003401e8fb91f8a3b6c89e85f91f321674053403d80f20154006803d1f7e3b540ed80591b2a1a0c38a87190e5e1cf47e090570a8a3c4c3e280a680b301e4007800d166e2a247d380a700e20e8201ec07900aa03a4007913d20560164217844b012e01c401e8da11efe360a01ec07900aa44f402c842f001e00f4063824716be1ccc7614097801e3e2c7668d8d0096091a02cc07901d240ac2cc80591f6604147da405980f244f42cc80e902b6003c10d85c10bf2015404b84310b6a016208fc2bb014200ae052807702c600ac57e4097814e086c7e58ee313d610c42da82e50886368a03cc001001a385c2cc8e23001e01e47078477203200c416380eb1c3a38940168d1d0d82163c170825f168501e60008e23001a385c007821b00f2302468e40798b3219a422584111c3a056c2e091af1c4a10c402cc58f17f1003e00792170002388c0068e1700b2383c21d851f1c09016621d8e050b32388c23b843f2056331c01882c71a3a389470e802d086e163c36085c6803701e425d815f208e23443128986801f00046f5800f08f200340638caf1e96165c7b686f10a3605146b48ea91e72052c7a184330719003e000800f1bd500660ed8a3c801f0154074800d1eae3aa47a58f51227a17e48158f390d763d0c3778d6901fa3bc47ac858f03b9003600d8055242e00640068ea9001a006400d921700aa03a400784750a5a069402c84450c3a3adc8c687c51ea212847ac86bb0b1a076c35280c92226150a02cc00d0032006c90b800f00b2441479c4059a42e016479c92170aa23d4202cd2171eda35a2006c0190036485c02a80e9001e14b400685971eda3adc80c803300b235842d786d480b3003c00d8055242e00640068f6d01d23adc2cb90190066481c217910321ee3cca019cd3b1d422f74751400d801e17dc00c801b242e015423a800d1d4e076c02c8ea107ea1dd44bd80330f5e247435d4059888a035c756400d801e17dc00c801b242e0154074852d001a163402c84450c3a03043e2827b04961aea02cc3690032006c90b800f08ea00cc35d8efb02e2358459b8f328067163400c801b242e015454487c50b55003600d9217001a16a440583da801b006c90b8019001a00cc35d400d8032006c90b800f0f8a00347774033801e0a742fb84750d4e0a1430587cd0e26403c3f9401980360154074800f0a5a00cc00c8059088a187475b918d082632343e284a10b52062c07d809700de1a9c0c18ede812f006c07480191d6e00cc29680550c3a1f1407d8059088a104c2d4800f04063b6a00cc01b00aa03a40078019012e165c7b69207203210bc0ad811b2206046208dc2cd1b19025e00c8033003601540078edb1f32011c25485b508161df43c387890e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x46d540b38002395204cc0011ca5025e0008e5680f3000472640718002393a036c0011d1501960008d3680870004734402d80023942013c6c108e2163c413401d8046005c0924015800217dc63b876907ea399a009c28720a900160008005006e39f40008005006e112c07585f70026485c98088ad198e36cc7198077034217544ad806c8027000401b8e810632004c6d98055151238cc72e83eb0721004e000828d002639a444f8fdf0b52130c71940138002010c14685b70c0e1f443eb87810e22102c05b914b0942062c0c78e330ea63902002c0011a5e004c6ca80051b12038c4b38d7f086207a45008319242e3462009c0051b1211b41fb8d950bee165c6c98d990d82172c30987db0f2600042cb80051a5e11ec6ca8d891b3211b46c986c1006635fc055850b0462004c68c921714aa202a009cd950bee36642cb8d930d8200146c4846d0b96184c3ed8709006635fc7ef8d4325da010449840059b2a000469780e30bfe300414d801d1b2611c400a87db0fc61c243a7924d0632485c68c828704ea09dc0028013069a24c43b5818b02d6142c6aa818701f24bb200ec001163e34ba00ac0011a5e038c600829b03da3662007c139158500363368384800300b4000800d002a003c01384a1097612dc2cc85f9242e02e4074902b01f601c400e8d811a8a355c0328d6680e3003401384b70002485c2e080e920561664026844914be112c2a3811e804f00b40068001018e01c4026808501ca0604808912303de166422581310412009c1ac82ad0576154c1c4903307c501c60068599000200348fc807908b20034000913d00aa17e490b80e9205612442178071003b003c2e0802d002a0f6c07d80c703de00745f18a43152208045104079800200340168015001e15542a981c3038e1a6c07d913d242e03a41ed85c1013240ac00e8d811ace1e5c6c5401d805a007400a8a69032a43dc1ea4071805a007400a800f1b0207a46b3402d801a000405485930a3611e411885f901d200b464e406585ca011c1949136805b008426d80b31095008608982308003003c00e85f7001a00540008021005a383481580eb1a3600f4701829d019500f62cc843b073e12dc87183df002e35d48248220805b01c400a80010042003400e800f005a380c21d8646805b147c00e4021801a007400780010cd200c48df8021007a10c4016403d804200340a2801d001e000468a876100ba179c0fd402d941a175c3c540218002003c0068031028a146c00e8d171bfe10dc2eb819f0dfa1a6c27a91091b89007600680150002007470f802100623842010c001001e005470f81451c0e19a468f8993089a1df200ec00d003a03a4815401d801a0054007801d1f5e44f42fc92171f3603ec7a9843105b5007600686f1227a02e40748f6d193a10bc348801d007e01246a4401d801e485c89e80b91eda1bc40748c9d085e1a4428d80a908f208c42fa85f909fe1bda006c015001a000400e8e191f76485c0748f6d1e9a3adc6cb816f1f29007600e800d0002008468c800f053a00b401e8e0a805b003c000800d053a008468c80151c2a17dc23a80070b9243b447d4021801a000400a8e1501d6449475b8e0b0a3e380200ec015001e0034016801d1b262cdc17f8fa510863d2200ec01d1eda0082016c065002a003c006802d242e17c47a4402d803a021c010c05501d2485c00685971d6e481c80c842f005a14d4006809700423cfa016c00f001a35cc6b282171afd0086007800d17ba169a00eca890f8a0054007800d003a3c446aa859701d2406475b802117ba3c2a00ec01d242e00540068f491aca01540748ea50ec6481a00ec015001e003400e8d9301d23adc03c9206803b06cc0074015802a00b405e80df003a00340008fdf1c0244bc6e986830e321efc30f8e0881bf00047ef8e06817b076c00e853b0e2a1cac4c9800e803b0074016c0550029007600a8473001e00340008fdf003a386468c8e0101d6386c0dc86c10066382a00ec0151fbe11cc0078001225e007468a8d1f1a1e0fd42fb85150f261ef430f8d20803b005400cc0eb0039005600a802d0aba003c06380190802485c07480b903de076c2d7868c8173166405c401980320054016921701d2166489e8f3d020a3cea00cc015005a00642fc80bd227a003c7d186f91ec902f6016801501d2166489e902b020a02f205cc5f901d20c9a04bc00f001a1b9c7b485c51f0d02363a4860c80f310bc0f48d7e802b00b490b8019001a01e4032803b02a21a0c38a87170dfe023400a89210b1e097c7a7401581d2485c007800d0316068c8b98c8d052a3d7c00a86ba80f300640168097242e01e204bd217001e00347a68fc31b2e2a2437c8f7680f301e452f8a8904f62cdc007800d012e3d3c4218faa812f003c2c786c10f76003435d80df1ed101e60169217003211cc007800d1b32359409d85b11aaa0e4433e403d886a0762016c03d005a00340008d1900f2003c70c8473012e0a7449c4097801a000470c86c11c3501e635787e4807b003c0068001005a38642fb84731c36076c2c786c1007a382c91886410b92131c8a240538fbe15d201ec001005a00340078e191c361b040ed807100a500ce2fb803c805b00640008033005a347c01d80790e42381a03cc0011a3e16642ae843b096e11146f6840f12260f7c12f80171aea) (ReplayFast.packedGroup 6 0x80c68a8d8108e2075c6c380c90f7a1ec49578d82840735442cb8d8100aa34fc0138d8683fb11ec0f2907f218a133406a41fb81ba0a5a0ecca9909122a320e1c50d18ee087a0b0c16124c105be28683f708d600e422d414b829609840b7822e810311ec23c8591010106f6041810483670e6c5b986d7173906566cd8f511f5a1ddc7e241719a26029c6fd8df317ba37c20b4c25f1e99047e0028d96819f07d460481c6811b009411c88cc8107000429685f701d2015408f8083030608740a780c1048a08f413d858d246e092c21c81f48107047c07480cf000214b404185f702d205c40a787c5032a046c2cb90190119065610d8027027905c60b785f701060004067811f02d23dd41e6416f8bee020c00080cf023e1b0c0b4c0e90a5a04c410e814f01820494160827b0b1a1114125411f80aa033c00080830b6e047c063845f067607743e28204823f033c000811f0f8a05a40a884a908be089406c4169823e1f1402a800102d208f208fc11f0002033c2db80550676093c3398644823f015406780010486054425482250501033e000811f019e485c0ed820300aa071c14f833a819f485c04180cf023e00040ed87c50d7605a6353819e823f000408f852d029f03a402a89fd0c39047e00085f7242e076407480c104f608748f5802c819f485c0ea4001800217e407482950182010c90b8071000a10dc0f4400181d2020c00080cf023e0a2c0a78005205632f40f6414f8002047c14592b5019d047e00080e901060b040fe902b0dce052a000c001242e03a404181d503b601c48158bdd00f1033e00080e9010604c4021902b011b1b9c072400181d2030413d921700aa44f44058071000207f412385a9011a05a2041c08308962cdc52f80e7009a021c14985c1019e00142cc8209023d033e52f8293053e015414a8f6d0892062c13d80870bee181c3e9900708c2247408d82c3019e0912041c447231a1284224818b14be09ec04385f708223db400282d51512036412580818b1a03f2024c06b06a9011e04181fb0386053c0de804701d606cc2e58431032a3adc174816e808f053c0de844b0386020c0fd846d0092094c0b88047115a03ac0318081183606542868eb702dd053e04181fb0386053c0ca8fdf21ee0a720a7c08303f6070c5ee81708107011c15c8083032a017c21c90e1014603cc26c82e28107020c0a7816e810710fc0e181710bee011c003912523fa17240de80830f9624b4824825908ad053e1fa81c30092094c0b8814f037a085e4c992830ef9053e15c804904a6053c14e858d038611c41fa81710bee190433384c724be085a171c16f038605c4024825303661a84360858b0b850ae615c81bd05ce028c17142e982e2012412986a1038610bc2fb84710d82184c3ed879b0f62103410f8353258a100c0ca42e7885e070c0b8804904a6131c268816f0a1a11c417382e903661b04874821e85d3012412984d10b1a05ba173c2b9037a0b8e21b81948573331c0234221932611ac21542018c6e4832024c047038610ec0ca83f50b3205c42fb820103f611b42e5843117ba32f401981bd04f61afc028844b1bfa2fec02487890ed2106c2858561098e28940b74049808e070c21d819502e208040fd8bdd037a10c42d785990efa1f242048405126a0124250867523de0a72100c171008e08840e1803102de1664023843b032a17dc1fa8993033e1df434d92970366085c35192ab0401088666381bc817b15541d58552808f0ae40de82e3032a3f7c14e815102e208840fd82b9037a01ac05e82e3032a3f7c14e8047086a1a7a15cc2e3032a3f7c14e8445057237e44df84a10b5206940e181b300de05c2171c1c3044207ec05e885702e1088605e82e3037a08840ca83dd02e104a60db812884430b9c21c82e308ee051425b90e30b320e7c28e8017084e088426a8a15209235d421142e7817a094c0b88fdf053a03cc0b7850d05ce1f4c80381b3034a2362173c1c30b6229e40d942e385c60e940ca42e3817a0b8c2da829d02e203ac23b912517b205bc129858d0d010b8e07581b885bf257c07242dd84fa48ca16bc87922cd0b5633d92d0856702ac15942cda3b245e2164c43720b909fe13f8ada845305443a287470e4a1c0c085800904510006000843c8587000418f42c180020ba215ec00105f50ae6000832c854b000417342a180020caa14fc00123890a760008da6850300047234279800234ca13bc0011a6909ce0008e7c84cf00047204261800239d212bc0011cd9094e0008db2849f000471d4249800238da123c0011c6509160008e3484870004714423d800238b2117c0011ced08b60008e628437000471f4217800236a2105c0011c8908160008d248407000471e4201800236b20fec0011cb907ee0008db083eb000471841ed800234b20f3c0011ce507860008d2e83bb000469441db8002392a0ecc0011c9107560008d26838f000471541c3800236e20dec0011a1506ce0008dba83570004721419980023a020cac0011b5d060e0008e2e8303000471c4171800236da0b7c0011b6905ae0008e8482c700047464153800239fa0a5c0011cb5050e0008e58827b00047384133800239ba098c0011a5504960008d30823700047354113800239ea082c0011d0503f60008e8681cb000473340df800239e2065c0011d11031e0008d22817b)) (q (ReplayFast.packedGroup 6 0x1b0410f80d70f36074c8af8616818f0194062805b000a002c23d80ab002211146c882e10d82087c4d69282818b016c002850d02061f6c3c58c770f5e002c8e6829b20ea005c0318a0d085e2b74489406580b6001407a80650dd611545008d9080cb03d4238804b1a2e00cc3608d2080b7031402d82b700160a6c02588610b32406403284451a2e067407a40c58096031202dc04b00b603160328d1e80b7002c0718c0104aa0044055847b05c2016c032c00b01c6218421784450495016e0258d1b1a42345c2c7859901d9002e00881250096011c032800b03c21a842c5805b01ea0444062405b80ca002c0f0804b008e3f7c37180c68017002c02d82050096011c00881251fbe10ec06381d507f60a34379405b8016019400881250096011c07a8a0103de0fec0f6858f0b3211dc13b88b705c22b92005c065002204940258047015a09dc00585f700b603d40888a0103da163c0d38599225e11dc0ee80c705c206fc1da405b84ee148402580471fbe10ec08680c707c20752008c01104ee012c023828700ca016c87981e080b705140258011008e0a1c13b87d501e9004600880e3030a0a1c07a81110dd610bc64e811f0352016c82a8da480230044055851b01c611e42ca8021098e3274025842f1a3e061407a85d70f16106c58f8d16830b038c75b417388c60d82008c04b1a42047c0718eb70d42012c68f80e301ea00443e99007190a165c1128d0e818b06a42fd828712621c3c3868585200e03120b3c0e3205504c62c786c1091a123c5ff411d885e123c098409b83ca026c403818481df02ac23d823081db1b0411c40db86de078c1eb80d48153011405b81730e1e1c1c14d87551fce03b406a404ba42e0154101847b0152036c0258d951ad2351c28180b9042a03bc6d18d5903460b9413e83ed069e065c1c58453032102a690b80550406036c02580a901ea04746b48d4702ce012c101877d0f063f9c12e8725200e366c0fe83a703d104760258da08153080c025822b1b42012c29680551a8e485c6b482030c760a5407782e50caa11ec06d8c8d078200bc2ea8d8d0b962f2c3528da28097080c02580a901ba030413d811f0f4e015414a80ef0d4e0bac10e822b042604742fb86a70c1247ac3e882c30e860bd208ec4b11ad502a689e804b840603d406e80a9023e11ec02a9217009603bc3e28295202207a400b907501a20a6c0e9811d085e46742c48147231241ba08ec26d200a34ea025c0a9242e0154101811f01ea03741b186cd036217dc35383f5009616dc22f828b023a4a143e6842f2506481c6a241b1854a35b414284a903620b52054c20301ea03741b9850301de02a400b807f20220afc12a85af0b82218421782270d460fb42a68beb0542172c6b1422785b635b2054c20306e6140c07780b903d202a423d81b520ea03d415685af0b820a143a64213818e351c6a18d3d1a8207f42fd92371a89065e0cb834f05b22b62062c543018a182a0a0c4790a3613cc27385ad0aa50446022803901e9042e0a2825681ef3da47bb86e71e51036619f8d770469016e2fd92a28077193c35a400b80ca04943608276800705047aa80f71b3e097c02d8edf0076054410980d903460b940058e2105ba1d143a387250e06042c00180090942024c2178437231a3e72005c1411eaa016c76f821301b20b9407b8d9f04be00ec1d6828904523e74113800b0221084e02d8edf01ee367c0a880fd01c605047aa825f0076084c71081a1059a3e74121870b0dfe3fdc04a8fb1085e2e8c8f28c0104a740644d183d08487016c76f82131c42068407b8d9f028209fc7aa421381ee367c02d8edf0bf2053c3e28fbd1f3a0b2478e41418282485c710414181ee367c07e847b01c600bc7e384a31f3a017c0a08ba3087e435a0a0c0f71b3e016c76f8de11f6103de01b80fc80b703f402d80371b3d016e02a8e211f8e016c7d88fdf12963e7202dc0fd01c603f40a08d9f00fe11ec05587f5180226e407b829b20563bf47de8e2122ca1c3c3aa8fc91f8e17fc92682871eaa09d402d8212840709e4041827683d3081423d820301ea090c1298d0f01ba46740a392171ab235346ad877303d1094e121820301ea08140718d5904a61baa0a3c07f0fea47944dc81472025094e102848b0ee5092e37580f4848710bc10180f51ab2356c37581e91a1e485c6a64203840a038c102847b040601fc21c87f5137215dc2a542039aa635646ae8205088a3adc4308d571ab6070c6aa41d980aa0baa07ac0f51b0904c65ff8c210bd62d0a07ac13103b22c7c6be846d07ee04c407181d9040608946a88d871b0617dc23d81eb0156081c002851b193a008400f842f098e136c07a884b0aaa106c27484e70f1e1f8c8e6829b20ea008c00b8385057e0eac2af901102560722112d07f220e026a101c59703b336046c386c103b21624098847b01c6080c2ff8d8112e2143411241d9826211ec0718d81015646741708d87085e1b042c781d88407360409880e308f602ac03f8d7d040609541708d87047b1b042c782398b963072101c13100fe35f46c082030472345405c87c5000a360c77d82c08473360c098807f1afa0fdc6c08d870b32001428692830f5e4aba097c6c10bee11c4296850d0b161a844f88c23025e22f460c4203840608962cc80048407165c10141eb83d623c2101cd510a26) (q (ReplayFast.packedGroup 6 0x8bc019804701060982019c1f51992001a015c033005500f62c48081092100ce25080130066011c000800701ce1e9c0098001000e11240c5850d08d60fdc01e912b019500f604180990492004c000800701ce202c22284170af2073c053922f206201b417285cb0d4a2f2a000c153000209ca019c4a1002600cc123800521ee054a019c3f70a1a163401991a7030100ce8b387af0b1a143494191a7049100ae0098df90016001c0a984451226017c60480708027004c043802b024e00f2015c033001600ac009843b227a011c06790f7034201e4259826080671044009402b8026104402540278946002a009c013004e166404382450056112c0758491049e40640c084690d82092401981f48057002c0138013008207d42198067008e485c14f8357038d004e013859900ee03ac80c802b008e0684033843104c2004c117402b8b3203ac80c844b0412297c90b82bb0b8200ac0264077804e01dc00581510a5a01942f78047242e17e400080990eee052a03bc00b008340ac07485ef008d009e12b8027008e020c09940278306021c09985f7023611c402081a10b32009c0058de101620284072870f043640ac1e487e3058e04f419186c10b1e04c45a185e30c25009e2cc81a1026612cc0ed8cc725ee04f407280770b1e04b401385cb0baa050c10d81bf15d9021e04386690015021e04380308143414437a40978b6215ec3434005800a054a026c04d01ce0282018c0070096002c04b8047000209cc01886f104c243dc1244097800e012c00580970146079c87b824701673f7c2f780428147001c04b800b0bde03cc0214097812e002c2f7810a812f0514025800b09464ae438380310f120b7a003c0970146002c0598047018a128c003802d023606a47ef84450c560912003c04b0016031405980470072458c383878912be1c2c39186ff0352028c2518fed01ae076c0a180e50522001c21f821123fa094425f821b002e018c0c180f102b9035e025800b018a02cc023803922c61c1c3c4895f0e1a401c38785850352028c22280f300f2037c3dc890a818b02cc02380a30efe012a04bc00b009602cc02380a322ca03140238097027a1c3480381a90e01025e3869007008e14347ef8097255e093a04bc445008e1c3480381af0e02035c250891300be168c04b40d7939e011a064c5a9217103161fa82168147002c05980470072012c051810522c61c1c3c485ef12be095c079826081471434051861904c1028e02385ef04ae11c42868039014601b426385910d82458c2b8856e816702cc06280e91919031602a804b0106095c005824906f21e0c8038083059206ac25481a5207606f44b6821104c102ce02580830166015412440b38096020c00580b3018a1f3c12b40c58096020c005815101fe029c2968445231a485c10e80990caa06f403686bd05ca16343528ab109e22f1a059c083038206ec12481ab01661284254918f04ad02ce041852d0e5a06f40749217029e326404c815b13d60982025c0650096011c00580c502a602cc11681c10376060410582c9029e04ca059c0cb0d4e485c1e680b2818b01940a9804b008e032c0748055242e14fc6468181016608b422f813280cb002c025804700ca060489e81330196485c2fc80b3055608b2032c04b00b70154023404b8016016c065804b02d601947ef818108ee058c0d087fd0e0e1c347f3900720ae1c041058cbf02a501967ef80c50301016e005805b0302019409980f3018b378411740658946032a02dc0cb1fbe012e2518132804b0f640bf81f08023188c12d400b801609e4071847b005e02ac6228c43009634740088d951b46016c6c68da10b96019423688a903d632742ca851b05660c842178141003e00842fa84c708361e2c3c7872b0fc6185414d9075002e009406280f519d6088c15e85a9066e0e12062c00b04f20614032c00b04f200446ca80e300ca02de222886080cb016c005827901c611ec01785d51b1a366c6d08da301560b8436085cb01ea10c460684890479016e00582790022059c6ca4011801609e40088d9b00b62c7c6c6405b801609e4071847b005e00446cd88a9188a310c0f58321009634740d4805b0f161c243958eb701ea04442188ceb016e088c82982bd04f616a48c38d4680b7002c0088d9b0096347413c80e31d6e03d46d08ccb00c6002490c92f903a6356428991a90e6e08da008c00b1b42143400580111b1a172c29387db16ca368a008c4710a1a002c13c80e30fea074c2ff80c701ea0fd43c987bd0192368a005c04b0022002c02d80e300ca300408f829b018a346c68f80d7018e03d206bc4710a1a0fd43589294818b002c02d80e300ca0a1c08f8011018e03d40628d9d03524152062c00b00b6038c03280c701ea16bc1fa811f0a1a03142388758818f3004051843904a62e8a062c05b023e06a46d286a10d5a1c02032c05b023e031403280c701da035c150828d0b62214c6d240ed809606a468f40c781ae06a406340d780ca012c68f40c7850e035c06380f481af031450085af10a63642063c287018a1434032805f088a104c6c785a907ee11ac3ee40c580ca00446ce406580b60044025800500ca346c6c58a0101ea367c7ef86e31a8901960258065018a345c222804b00b600140e18d20818b016c0328471000a17dc005847b01c60314063842f1b22) (ReplayFast.packedGroup 6 0x19e0018fa30bee11c430a919722c9016e02d80031c4e382428685fb08e20fd4508405b8d420164701812f1c0d016621b85af1809014e35081b280970d141a38504804b0a140b840198002038c02d40158002001407180450032012c4b3847b006e002c02980b9002a1484815869910c244bc05f85f5085e056c02c802500d63ecc7d6858f0d7101667128fb519ba3b8a029c0191f82000401b800b01c6011400c804b12ce3e4c21b8fbf00ca1b2c7dc858f0d8204845ff843f1f4d012e00080e3006e002c2c485970b323ee47e08fbf02421b042388fa7184e02743fa85c9098e074c0298b64804b00941988e0e804b00944af83990f161b04384872b12ee3872012ce231bc23b8200cc001003214b4022847b01c600bc01b800b03524594386873d009616242cb86cb004a309c04e87f5018e174427181d30c4a18c410786b507ca043c02c8002804b000400c804b0b2e019c01b800b22ca1c34803870b0f021c1c3c481a9007211ec071802f0baa015c16b85b909421a6c012406f875e3eca036cf8b1f3e04847d040258002165c23d80e3009200dc0058489056a0ac4156806d02b6244c207801700be295406880ef02f200941bf83bb014d01b621b8409072a2922033c0010b2e00dc00591650e161e0437f87070f1200e423d80e3005e41d4600801700c6175402b82d709421224489815b086e10241ca80908097000400c804501c6089400080e3006e002c000896722ca1c34803873d0e0e1e24365804b03a6019c00089671f8e3e6402b8591086e10fc5424067835216342dc882d1532083c86686d11f95012e00091650e0e1e243fa8057009601667e583af1f41012e00087f50b2220b454c804b1481015e7e2895f1f59012e3c490cd0ada15ac1ff8fb280330004296808508f6038c0248045005e00dc005801900ca1b2c02c80550f8a485c014818b0096015c76d822b02a20652025c0010a5a1af4286858d00963f2c7ac8ee3070205440ad877704563ed2025c0a700960fb45f886c11dc234147ab81510642097c5598345165d01667128e231c3a164402c40658002016e2cb822480b300042ff850d0d8204844b8807f1c1d006600080e3006e002c15f82b5003241d46008017202238747128e230242383a00cc001003241fc3bc8597072e026a02bc001006e002c7cc8e1d1f8e10dc02a87c50b223b6c025927080a3005c01181b72305013e3018e1e80831434020404d827207441bd404b8d4a1a840534049800201ec0ef80d0808f38340358e0d1c06387c7bf8de8808b0004071847b054e078c06a404180721172016c3b10695006e59385af25dd002600080370016076424080dd0082006c58f9207085e00a40c581cd052a404400b921903a600b42898031001205443af87311fce1bfc3d78095210e321412f806b1e8d01060008b1f000203744fa800101ba010497a800a8037000406e801b00ad010602080451d923e9c0a889930f0e1c1404a825f242e3cfa022c041242e0bcc2d78bdd02d20122021ceb71f290106000803703b2002c75f8f8721ee3e5201ec001006e00f47a58f3f033a3d3201ed00500b100a601480008067489483a40098a26002476286191d7900262d789930f0a1df43c185851fce401c90a87b500123b947568f7f1da100c60ad826d02323b82016c02b005a3ba47758ef317ba3bc2016c151005a1ddc77f8f0d1e1e1e7c254806e805b025c78f402b9d3a3a3c74d86e71d2900a639d897f0185006e00081fd03f6073200cc00101ba07f200ac00120fe1de40bd8001199e06fc0f285250312120406d401380020a0c0544007852a073439d40058156000600280011fbe001c00a8019008e03ac98081b9002604cc33c822e802700047ef801b0026168c0ed401b800a011433c80790352153a00cc005000e00047ef80831eda112452f8163026605ac0c5827b0dbd0056000805b000a001c0008fdf01d606e400c40138002015402381a9000b001400a80870025006612b867904c1004e00980011fbe006400585ef04ad00662cc8001009e112c014801b246100560028001002a00640324015800a004c00085991fbe17dc00a83a90d3600ac08886aa805700042cc83a90d6612ec119804f02be23440144015800a004c000912f097616647ef8287002a1a6c425855b031600642fb800b02224ad408d80a1043500560098001225e3f7c93287d70e22470405a401380b60002002c0050002015402380b3000300040188669000300ac00980150086004c00080470bde001200ac02d005600cc01e8133002a011c0418256802b001c09e813308e2143412b85f7255e07fc3d7828d002a331c0ed403d807a011c0d7800701d61434033842f0082014413588ad014a0534046827b0b1a2812020c50d0b1a0a7c1bb403d800e03ac2868449242e062c14f844b007a06b2019c02d0056060c0c08033008e020c1244033849e060404f8248805b00ac0098113048a05ac0de8047035e001c225811b095203ac07e8105054601bc16a802d0b5209ec591402b802600ac0898245000e05ac6fc889f094216a40d280fd00de0412015c013005600cc12381e708ee00140a9800102a211c402381990276099c05682e104e6163c360847103ce10e423b85f70ffa1c3c3f186130b9210a4212849117fe2ae416384eb023900ce0158007024e)))) (q (q (ReplayFast.packedGroup 6 0x12402287c50066259c222880b231a13c40124033800a0004025843f085e003c3e2847b01c61fc490b801b0b821af406d804503fa02fc02a8015006e002c014848900820b4c07b81790bee03bc008830100a6016c15a82bf0065016e5df836b125a0e8c7cb4053893e0db2025c001001e1f1423d80e30fe2485c00d85c10d7a036c02a8015005e00dc0058491005201040bc80ef0bea40940088367060203dc0258ac1093e2efc4968f870b4e3e52025c2bb058a08d2007c001001e11ec07187c50a5a1af400a82d101b6485c02a80190052062c020817901de17d40088301009609ec15f86090fa6401c1b6846080970004071921709fe296a020c00101c611ec06880d5002e0ab480840258002038c23d921700aa021401785c120fa259c22280c10796463415f82bb1fa20d2c963400f800214b40078c2701c611ec01785d10c4a18c435a8c01134610fc59580c7004a027427184e509b20124042804511660c843fa807f002a00dc005804b086e014c0208b250075014e02c82d115d1012e000852d001e309c071847b005e174431286310d6a031c012809d09ca13640248085008a22cc190843f002a00dc005804b01f221dc029805985de04a2029c2d1053201c45be404b800214b40078c2701c611ec01785d10c4a18c435a8c01134610fc59580c7004a027427284d90fea22cc03f8015006e002c020803b164a16bc02c853917e5010629682d1092500ee000800508f6038c024802f010a0114190803700160fc485d8061006a05d40be80cd008d003e0008005004a16242968019002a011423d803b0d96003c27c84ef09fa138c1a18677068e0cf402081290096062c0298001006e002c03386a100d2017c02d816f0dc63b02034c001006e002c25185af033e0c546e64053922618e400b805280bf019c75e86e31bfd014e00080e308f6034406982ad2109012e002800101c611ec01b800b008e012c21b8b25122618e400b8963077d012e00080370016287c5418a6714922a045468a730cd604dc084864d078e24da023ca33011628aa020c0010076003c19e8677004a13f427780450a5a00641868589002a11ec071802f006e002c16886bd092603e47ef90ab06be04ac0c5801701a205dc14c839302e203ec0b68040801f000401d830d004a14b400a847b01c60124022802f0912012c7ef8047001e0ac415d82c51aee41d406a80170826244c5f391cb210a0d6c16881d1027203640b68ad4801f00040258fdf004a122423d80e3005e14b42ea803b00a60fc40e8800e80a70004296847b01c600bc0228025003217542448ac10076012c0238be705521b2c00a80370016043c001850d00a6025c30c8f5a80a7025c7a3404780023f7c18680250a5a021423d80e300920114132805f008e244c09c84f11ff5012e0008025091211ec071802f008a14b400c85d50d9600ec1868015010a012401b800b00ce1a840258265158222f42f08437086a3e347c486c11559012e000801500320114012806708f6038c024808500760c34244804b005e175436585c115820b141c3405180a637fa025c00108f6038c01785d5006e002c2d485af0b622b04158826520ea005c209806707b63cec3b88f32808f000418680250b120054042847b01c60124022826500be0cd448589130a5216a425084f101de17d40238ffb05a1011e2a1881d0c0900ee00080e3002a14b400c802508f601240178085008a0c841f386c90c421ad4244803b1fbe00dc005804b0d42011a025ccf118ea378464f4047800211ec0718049005e02140228321004a122400a852d00320f9c36486210d6a00ec7ef866d0ce200dc0058047058a178421a84d30dc6324a023c00108f6038c022852d0032012401783e7010a0c8431086b50cda1b24087403b8cda18b431086710b7a2b042708066804b00042968019002a021423d80e30092011401780370016259c365802507ce0c84310862d0cda22cc35a85bd00ce1a8401d82b5058a0afc83a88af119a097c62b84a3195100ee350866d182e0dc42d7858b19ad009600080e30a5a009401d8c271802132c8a8403b800214b401286bd01c6259c45e90bb07e2189c34d8019008a1b2c00a847b009200bc2ea806709ae012c02380510b220ecc156839d20ea008c00b88c5030e2c94294803b065d011e000803700160fd42518993033e011c708877d0a1a107a028cad10b2201a2025c0010d7a038c4b382b1068a012c83a805100e50096000801901c6259c00a80370016009413d82ad1802019c35090410fa21f5c3c087111326459402dcdff1c06014e3b88e06804b00041868019008a1b2c0718967002a021423d8049005e016c82485c1184e0994033807900a60094176908511920342012c001006e002c2f684a3004901e6000847b01c600bc15a929d119241d202dc001061a1b2c071896708f600bc01b800b00b60ad4162929d07e20d0c600823b05a2175403388af00e22e542ee8b8e80e317b40cf82ae80b7000436580e312ce11ec017805b0c4a19dc2e88c27026a019a02dc0010d96038c4b3805b18020b2c03381f30269016e00080e312ce0a6c02d806700a601c435087a080cf000401b800b0006143403384a300ef384c5ee8e2680cf3e3c63f8fa280b700040718967006e002c613843f0b92016c251806700a601c62f690bb15a1) (ReplayFast.packedGroup 6 0x37543b88ddc803f32b494b8e10803700140008003010a0064071847b005e003401b800b0b2a327415988a903d6146c0a08849085e17d4010801f0642006c15882c504d2465419c90750046005c26d812b1096431c33781c90d361acc8868415235e4b0c1c28e0880370004071847b005e07ac04288a90006146c2ca88490642327400ac141000a00042ca847b0a3600840718c9d09d2136c42590c7002202f401640038002000c58f800101c6000c00c80370016005470c8e0b17ba3adc70040158002006400a86a108f6038c00181eb1152021400680370016006c6298dd51bba1b9c21a895f0b9617dc6e8878b041a0994206829b00d217cc932401b8016006c64287b30f02264c75b8e068037144c350800b18fe067c75b8dfe802b000400680370016377c7138e1b1906384a001c0010032003401b800b0bf6000c00a80250036377c713851518fd006e000846b07ee0064006803700161dc46ee82071c310056000808501c611ec017800d00fe23b460089b9047e005484c801b131d000e00080e3001a00dc0058dd90006387c70a85130d4231fc0cf8e0d018e380a012cdd51c1638440eb81930bee11c43ff87af0e02384a00cc001000a038c23d802f001a00dc02a9217003200a40208025233a051c12a80450012076400381cd0b82005400b80bb04de260c4dc8ac1056a05cc01340458002038c43040258002001490b804108f6038c0148055001a009414a82bf0d7606d40e68011006a0db2012c001000a1224020847b01c600a4042921700aa00348088017130626e415a8173004a1aec0e68011046a00d617c850110960052008c005000211ec12085490d6e00440774025800a000423d800d01c6404400b89b902e618ec90b8055005e00dc2fc8009002a4b8484c80250a0a009e0a48263076d009600081170402126c30080ee803700048a885a50a5603ba003c00100aa038c0068007202100660008037012e002a00ac30b216d003e01b8026801b000400d80e300922184012800f002a11ec0178037001600347ef80c70baa00642d48035007738647d48de11dad00d62fb80751c163b2414384c2803300041e284131582005c89c400d8002038c024886100320094007801500660004002802501c60124430804500360034042847b005e00dc03f88b3184e02743fa8c0116560e0c2e8904909b213941f886250c6242ec02c86b500c200ec01a818b055a05f41dd401b8002038c024886100320034012800f002a0214022847b005e259c02f86cb0066309c3fa8c010706174482482ad056a189431890bb0d6a006c84283e9109d01260008015001e0094217843f088a011402580e300ca0034042847b009200bc01b800b00661a6489792ab0bea1a24070869b0c0218b419090bb061201343758ad11021013602891af2052264a019c001006e00cc005404b8002111421f80370016165c2cc803380be01342518e1917ba382a006c00d09120014000847b00661af4120838f0d3100ce0068445087e10bc012804b0066000400a80370016009421f844501c60194028803f085e040400e40519c06014470440338002038c0328445087e10bc012800f002a00dc00586eb0066017c026cf871f221dc47ca4033800210bc00a86eb051e00dc0058039088a10fc23d85210d3244bc2ab85f5031620543518032809700040078015006e002c0b8805b0dd644bc7578de11eb900ce7638de11f1d007603b8e08801b000400a800f004a038c430804508f6012400c86bd0066012c02f805b0d461b2c042802f001a09342498321097201341f4849f00a641d406a801d02ee0db2029c6a3055a0a140d9404d800211ec0718049005e0214022824d0642006428385090932135c03f8c0116560ad4158811502460d2a006c341001a0c840ac83490099012e000804b008a11ec0718049002a003c012886100321af4019805f0b821b2c029805b0d46124c07c82f70b7a18b4000808508f6038c017832104ca0bc443b806909de0d2a034c2bf00f1016e000803700163d7c2518df480970004022847b01c6012400a800f004a218400c86bd0066017c02586cb00a70d0427e810e80970004029818b01c6011423d8049010a0054007802510c21af4019804b005e016c034826519aa339484b8c6480d3000403e85d1158213bc1f491d680b7000400a800f004a038c430804508f6012400c86bd0066017c042804b01f21b2c01780370016006c02d80690cda13bc27183e9064204ac04e8343002e03dc0698bbf0d460ab45c7405b800200dc005826f06720d1c19f82b1057630043ae8bbf01ed014e0008015001e00940718861008a11ec02480190d7a00cc02f808500961b2c017805314120c8402d807100d235dc00e913880d300040718ac100d2095415a8c0080e313bc85540698002038c23d8ac104aa300415680db0eba0dd40b6405f800200dc0058f970946386a02dc26505e209c2029c0010d7a00dc0058a35008e006c13282690cda33ec1f9810e80971af40e8813909260b3c2d78a3480670004071886108f600dc00589671fbe04e40e880330826103c00b84f101a60ac402340338002038c063825510c23f7c0e88139010a00dc00580330926011c15d82c5247a012c1328cfb0d4632ea025c1d101ee07dc0cd40339fbe05941a4834515850096000847b01c6)) (q (ReplayFast.packedGroup 5 0x3d5c25085a90012058200ac001000a00dc005800308661204009851b098200843c58cd28027000401b800b0006280401c800d0a2e33d2008c00101c62c7c003848103d622a40178321000200dc005800301c6056c58f8255090207ac45485970072003421a80111e0e3c246048c7f21ea01742e58ee90a16096435f8a8700d223841c240118002000c071815b006e002c6f0843500d612040f588a90b2e00e40c780b10e0e1c2c38687890dfe401c4af8ff71496023c7628fa304b23cec0a682f1190a01a41a5804302822182003c0010902038c0f588a9005e0c8401b800b000600e4006800702b63e3477f8f8f0bee063c0d3868501623d74799870f2176161406440078002120407181eb115200bc1908003001a00dc0058007086e3c340c79089059a16a47a190bb0026029a007d1e7000500260008481058e07ac13240078002003c001c0010012001c00180e308f600bc01b800b18d2388c6358e1d163e3adc45481eb1c1e3814190806b086600fc4af878b0e5600446e58f7f02ae101c6f585a9094209940b04011800200dc00580031c462c7c70780e30b2e257c3c887051d6e381401f843300d611ec0178c6918d607ac4548321001a376c0a882c90126385c12c801510c100260008055000e000c0068037001600442fc814f00123ee47cc8edb05923c62008d21700aa001c001800d014e005c00480050002038c23d80290022165464e851b1096136c01040178002003401b800b1db63c647e281071ea1001e000801b242e015400180e308f600dc005801d000e12440148041085e062c0e9844502b60fd400f80310046005c0319011052a029c0128f5701123b82012c00107ea015400180370016485c29b811901e242cc398878d0dd208544af8f4280470014000804108f6038c014921700aa000c006898313720a6c15682b502e600f42818011006a13b200fc001001a00dc0058f1f1de227ac78640078002007400d921700aa000c071847b001a00dc0058589005201040c581d30b320bac003815b002e10dc4c1829b007a143444780310055007600e800101c611ec0068489028d007600080e32031006e000800301c6003400d80191c1d006e0018e230002006c0068037001613ec6ef401b800200dc090800a8033000423f809c8007000400c80370016006c0118025003a000c02883f5004e17dc00f9272804f00041fa800d006e002c6ee8e110a2a0882001c00101c602dc001401d80020094001801901c600dc00580b70039009600081670005008e000800301c640ac00080190036387c00180370016013c7068de917ba10ec701401f8002003401b800b003e) (q (ReplayFast.packedGroup 4 0x398411f400f800200dc005800f086a3eca007c001006e002c001800d015e2ca401c80b10e1a401c3878585007610d42ed87b51f6d0026002800108f6038c017800d003200242cc85d510c210bc01b800705c2000c005801102b600540098fb31e3e063c241800e802b0004006803700163c6402b92e3001d004e00680131e1a08f479040138002000c01b800b007217fc0c780a080230004071800910c210bc00186eb0a5a001c0068019015e00dc0058011031a063c78381551e121dc477f40118002000c3758037001600e400680b10e0e1c2c38687890dfe1cf4008876722aa257c52582591d8a3e6c7d18f071e7607140eb82191ec900460008003006e002c01c800d1dfe3e247c685f7014100260008007001a038c00c80370016002421b843500223e2a004c001001a038c00c8009000e00440098001006e002c001806d22f242240fc806f1f4d004e7e28fad00263e62008c001006e002c0018039015e00cc35480668013000c057800d0352198c28b8a011709001e000800d01c6006423d80850006165c75b80071092481c285851b085e00243758d05002633a2004c001006e002c0ad8ce118fe0ff2003c0010902000c00680370016038c2cb8b1f115207ac0178321000e01ac0088a010866337400a8f1f1dc2063c835887b2112) (ReplayFast.packedGroup 1 0x50002000c057800d006e002c23d80e30032001c0048967088a02dc7ef82e104aa2ca40e58a33146e28ec0078611145e0ac4023813f09e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33940 : (runProg 6 (evenMask 217) (s33940,get4 s33940 0) p33940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h80 h85 h88 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3887,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z784 16),Z4690,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),Z6995,(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1102 21),(R Z4859 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1999 101),(R Z6158 u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z3112 57),(R Z7162 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z469,Z4332,Z469,Z469⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R u108 Z2270 108),(R (R Z6701 u118 118) u119 119),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3355,Z7356,Z3355,Z3355⟩⟩,⟨⟨Z665,Z4536,Z665,Z665⟩,⟨Z1516,Z5488,Z1516,Z1516⟩,⟨Z2431,Z6843,Z2431,Z2431⟩,⟨Z3635,(R (R Z7730 u118 118) u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4008 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z896,(R Z4745 u8 8),Z896,Z896⟩,⟨Z1791,Z5851,Z1791,Z1791⟩,⟨(R u121 Z2930 121),(R Z7030 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z190,Z4188,Z190,Z190⟩,⟨Z1168,(R Z4893 u8 8),Z1168,Z1168⟩,⟨Z2117,Z6254,Z2117,Z2117⟩,⟨Z3172,Z7205,Z3172,Z3172⟩⟩,⟨⟨Z501,Z4398,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5352,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),(R Z6730 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3413,(R (R Z7396 u118 118) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z682 16),Z4572,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1537,Z5519,Z1537,Z1537⟩,⟨(R u121 Z2519 121),(R (R Z6881 u118 118) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3708,(R (R Z7767 u118 118) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4048 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z4777 u8 8),Z934,Z934⟩,⟨(R u104 Z1851 104),Z5994,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2949 57),Z7062,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4244,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5072,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u108 Z2159 108),(R Z6523 u118 118),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3219,Z7252,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z550 91),Z4450,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),Z5401,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),Z6755,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3489,Z7534,Z3489,Z3489⟩⟩,⟨⟨Z714,Z4612,Z714,Z714⟩,⟨(R u27 Z1554 27),Z5606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2590 u116 116) u118 118),Z6906,(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩,⟨Z3755,(R (R Z7841 u118 118) u128 128),Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z87,Z4098,Z87,Z87⟩,⟨(R u52 Z1009 52),(R Z4823 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1899 101),Z6066,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2982 121),(R Z7125 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u104 Z386 104),Z4286,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1319,Z5151,Z1319,Z1319⟩,⟨(R u108 Z2254 108),(R Z6564 u119 119),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3285 u56 56),(R (R Z7290 u118 118) u119 119),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u108 Z607 108),Z4492,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1499 u85 85),Z5432,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2385,Z6796,Z2385,Z2385⟩,⟨Z3569,Z7692,Z3569,Z3569⟩⟩,⟨⟨Z763,Z4652,Z763,Z763⟩,⟨(R u91 Z1598 91),Z5732,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),Z6948,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z793 16),Z4702,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1735 u38 38),Z5780,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7000 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z149,Z4152,Z149,Z149⟩,⟨Z1112,(R Z4865 u8 8),Z1112,Z1112⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6166 u128 128),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z3136 121),(R (R Z7170 u118 118) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u91 Z1380 91),Z5317,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2275 108),(R (R Z6710 u119 119) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3373,(R Z7361 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z670,Z4548,Z670,Z670⟩,⟨Z1520,Z5493,Z1520,Z1520⟩,⟨Z2435,Z6850,Z2435,Z2435⟩,⟨Z3642,Z7736,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4016 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R Z4751 u8 8),Z905,Z905⟩,⟨Z1814,Z5861,Z1814,Z1814⟩,⟨(R u121 Z2934 121),Z7037,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4210,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4901 u8 8),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2135,Z6364,Z2135,Z2135⟩,⟨Z3181,(R Z7212 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z508,Z4416,Z508,Z508⟩,⟨(R u27 Z1397 27),Z5361,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6737,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3432,Z7516,Z3432,Z3432⟩⟩,⟨⟨(R u16 Z686 16),Z4584,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1541,Z5540,Z1541,Z1541⟩,⟨Z2541,Z6885,Z2541,Z2541⟩,⟨Z3718,(R Z7785 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),(R Z4789 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),(R Z6022 u119 119),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4254,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5085,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R Z2193 u44 44),(R Z6530 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3260 u128 128),Z7259,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4464,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5406,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R Z6762 u119 119),Z2365,Z2365⟩,⟨Z3496,Z7552,Z3496,Z3496⟩⟩,⟨⟨(R Z718 u80 80),Z4620,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1564 27),Z5641,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6912,Z2594,Z2594⟩,⟨Z3793,(R (R Z7848 u119 119) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1026 88),(R Z4832 u8 8),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1958,(R Z6090 u118 118),Z1958,Z1958⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7131,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4302,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1330,Z5165,Z1330,Z1330⟩,⟨(R u108 Z2258 108),(R Z6592 u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3321,Z7310,Z3321,Z3321⟩⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨Z1503,Z5452,Z1503,Z1503⟩,⟨Z2394,(R Z6803 u118 118),Z2394,Z2394⟩,⟨Z3575,Z7699,Z3575,Z3575⟩⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨(R u16 Z1616 16),Z5737,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2663 52),Z6954,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4722,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1760 u102 102),Z5788,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2824,(R Z7007 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R Z164 u8 8),Z4164,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1132 88),(R Z4883 u8 8),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 (R Z2059 u102 102) 104),Z6196,(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u121 Z3143 121),Z7177,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z484,Z4364,Z484,Z484⟩,⟨(R u91 Z1384 91),Z5324,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),Z6717,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z674 16),Z4556,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1526,Z5498,Z1526,Z1526⟩,⟨(R u16 Z2451 16),(R Z6855 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3651,Z7754,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4757 u8 8),Z909,Z909⟩,⟨(R u52 Z1821 52),Z5956,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2939 121),Z7044,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4220,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4989,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2143 u44 44),(R Z6392 u118 118),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z3194,Z7239,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4430,Z512,Z512⟩,⟨(R u27 Z1402 27),Z5372,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3445,(R Z7521 u128 128),Z3445,Z3445⟩⟩,⟨⟨Z690,Z4590,Z690,Z690⟩,⟨Z1545,Z5578,Z1545,Z1545⟩,⟨(R u52 Z2554 52),Z6892,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3743,(R Z7790 u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),(R Z4796 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z6038,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2974 121),Z7090,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z348,Z4270,Z348,Z348⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5091,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z6536,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3268,(R Z7264 u128 128),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z576 16),Z4472,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u21 Z1461 21),Z5411,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2374,Z6769,Z2374,Z2374⟩,⟨Z3521,(R Z7558 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z723 u80 80),Z4628,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1580 91),Z5666,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6918,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1044 21),(R Z4847 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),(R Z6096 u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7136 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4310,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R u108 Z2262 108),(R Z6600 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3331,(R Z7317 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z642 u5 5),Z4518,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨Z2404,Z6830,Z2404,Z2404⟩,⟨Z3598,(R Z7704 u128 128),Z3598,Z3598⟩⟩,⟨⟨(R Z773 u80 80),Z4671,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1643 88),Z5752,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6982,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3994 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z866 65),Z4730,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨(R Z2831 u56 56),(R Z7025 u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z183,Z4180,Z183,Z183⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z4888 u8 8),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u121 Z2093 121),(R Z6226 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3155,Z7183,Z3155,Z3155⟩⟩,⟨⟨Z495,Z4384,Z495,Z495⟩,⟨(R u91 Z1389 91),Z5338,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),Z6725,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3386,(R Z7389 u118 118),Z3386,Z3386⟩⟩,⟨⟨Z678,Z4564,Z678,Z678⟩,⟨Z1530,Z5506,Z1530,Z1530⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z6873 u128 128),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3666,(R Z7760 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4040 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R Z4766 u8 8),Z930,Z930⟩,⟨(R u104 Z1845 104),Z5985,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2943 121),(R Z7051 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z287,Z4228,Z287,Z287⟩,⟨(R u88 Z1238 88),Z5041,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2155 108),Z6498,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7246 u119 119),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4442,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5380,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,Z6748,Z2348,Z2348⟩,⟨Z3469,(R Z7528 u118 118),Z3469,Z3469⟩⟩,⟨⟨Z704,Z4598,Z704,Z704⟩,⟨Z1549,Z5591,Z1549,Z1549⟩,⟨Z2577,(R Z6899 u119 119),Z2577,Z2577⟩,⟨Z3749,(R Z7834 u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z4808 u8 8),Z989,Z989⟩,⟨(R u101 Z1895 101),Z6058,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2978 121),Z7118,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z380,Z4278,Z380,Z380⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),(R Z6558 u118 118),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3276,(R Z7282 u128 128),Z3276,Z3276⟩⟩,⟨⟨(R u108 Z595 108),Z4482,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1494 u85 85),Z5425,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2380 u102 102),(R Z6776 u118 118),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3539,(R (R Z7565 u118 118) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u16 Z729 16),Z4644,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1591 91),Z5695,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),Z6927,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4854 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6128,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7144 u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4324,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z5190,Z1354,Z1354⟩,⟨(R u108 Z2266 108),(R Z6666 u119 119),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩,⟨⟨Z648,Z4528,Z648,Z648⟩,⟨Z1512,Z5468,Z1512,Z1512⟩,⟨Z2418,(R Z6837 u119 119),Z2418,Z2418⟩,⟨Z3613,(R Z7722 u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z778 16),Z4682,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5768,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),(R Z6989 u118 118),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3888,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),Z4692,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1726,Z5776,Z1726,Z1726⟩,⟨Z2771,Z6996,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1103 21),(R Z4860 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z6159 u118 118),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u57 Z3116 57),(R Z7164 u118 118),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z471,Z4342,Z471,Z471⟩,⟨(R u27 Z1377 27),Z5276,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),(R (R Z6702 u118 118) u119 119),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3357,Z7357,Z3357,Z3357⟩⟩,⟨⟨Z666,Z4542,Z666,Z666⟩,⟨Z1517,Z5489,Z1517,Z1517⟩,⟨Z2432,(R Z6845 u118 118),Z2432,Z2432⟩,⟨Z3637,(R (R Z7731 u118 118) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z4748 u8 8),Z898,Z898⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨(R u121 Z2931 121),(R (R Z7034 u118 118) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z191,Z4190,Z191,Z191⟩,⟨(R Z1173 u24 24),(R Z4895 u8 8),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2122,Z6276,Z2122,Z2122⟩,⟨Z3173,Z7206,Z3173,Z3173⟩⟩,⟨⟨Z505,Z4410,Z505,Z505⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z6731,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3415,(R (R Z7397 u119 119) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u16 Z683 16),Z4578,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1538,Z5521,Z1538,Z1538⟩,⟨(R u121 Z2523 121),(R (R Z6882 u118 118) u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3713,(R (R Z7768 u119 119) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4778 u8 8),Z935,Z935⟩,⟨(R u108 Z1853 108),(R Z6018 u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2950 57),(R Z7065 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4246,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1244 88),Z5078,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2161,(R Z6525 u119 119),Z2161,Z2161⟩,⟨Z3233,(R Z7254 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z554 91),Z4458,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z5402,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z6758,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3491,(R Z7536 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z715,Z4614,Z715,Z715⟩,⟨(R u27 Z1558 27),Z5611,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),Z6907,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3756,(R (R Z7842 u119 119) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R Z1010 u24 24),(R Z4826 u8 8),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1901 101),Z6068,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2998,(R Z7126 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4288,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1323,Z5152,Z1323,Z1323⟩,⟨(R u108 Z2255 108),(R Z6566 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3288 u56 56),(R (R Z7291 u118 118) u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z4502,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨Z2388,Z6797,Z2388,Z2388⟩,⟨Z3570,(R Z7694 u118 118),Z3570,Z3570⟩⟩,⟨⟨Z764,Z4654,Z764,Z764⟩,⟨Z1603,Z5733,Z1603,Z1603⟩,⟨(R u52 Z2657 52),Z6949,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3978 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 Z796 16),Z4704,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),Z5781,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),Z7003,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z161,Z4154,Z161,Z161⟩,⟨Z1113,(R Z4866 u8 8),Z1113,Z1113⟩,⟨(R u104 Z2055 104),Z6172,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z3137 121),(R (R Z7171 u118 118) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z480,Z4358,Z480,Z480⟩,⟨(R u91 Z1381 91),Z5320,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6713,Z2276,Z2276⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨Z1521,Z5494,Z1521,Z1521⟩,⟨Z2438,Z6851,Z2438,Z2438⟩,⟨Z3644,(R Z7738 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R Z4752 u8 8),Z906,Z906⟩,⟨Z1815,Z5862,Z1815,Z1815⟩,⟨(R u121 Z2935 121),Z7039,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4212,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1228 88),(R Z4902 u8 8),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨Z3182,(R Z7213 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R u27 Z1398 27),Z5366,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6738,Z2325,Z2325⟩,⟨Z3433,Z7517,Z3433,Z3433⟩⟩,⟨⟨(R u16 Z687 16),Z4586,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1542,Z5550,Z1542,Z1542⟩,⟨(R u52 Z2544 52),Z6887,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3722,(R Z7786 u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),(R Z4792 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6026 u128 128),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2955 57),Z7085,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4256,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 Z1248 88),Z5086,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R Z2194 u44 44),(R Z6531 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7260,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z560,Z4466,Z560,Z560⟩,⟨Z1446,Z5407,Z1446,Z1446⟩,⟨Z2367,(R Z6763 u128 128),Z2367,Z2367⟩,⟨Z3508,(R Z7554 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R Z719 u80 80),Z4622,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1566 27),Z5645,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2600 52),(R Z6914 u118 118),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3799,(R (R (R Z7852 u118 118) u119 119) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1027 88),(R Z4833 u8 8),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1969 37),(R Z6092 u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7132,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4304,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1331,Z5171,Z1331,Z1331⟩,⟨(R u108 Z2259 108),(R Z6593 u119 119),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3322,Z7311,Z3322,Z3322⟩⟩,⟨⟨Z628,Z4512,Z628,Z628⟩,⟨Z1504,Z5454,Z1504,Z1504⟩,⟨Z2401,(R Z6804 u119 119),Z2401,Z2401⟩,⟨Z3578,Z7700,Z3578,Z3578⟩⟩,⟨⟨Z770,Z4666,Z770,Z770⟩,⟨(R u16 Z1618 16),Z5738,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2667 52),(R Z6956 u118 118),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3988 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z830,Z4724,Z830,Z830⟩,⟨(R Z1761 u102 102),Z5837,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2827 u56 56),(R Z7008 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z165,Z4166,Z165,Z165⟩,⟨(R u88 Z1133 88),(R Z4884 u8 8),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u57 Z2067 57),Z6200,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3144 121),Z7178,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z485,Z4366,Z485,Z485⟩,⟨(R u91 Z1385 91),Z5326,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6720,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3382,(R Z7385 u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z675 16),Z4558,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1527,Z5500,Z1527,Z1527⟩,⟨(R u108 Z2462 108),Z6869,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3661,(R Z7756 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4028 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z920,(R Z4758 u8 8),Z920,Z920⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u121 Z2940 121),Z7047,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4222,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1235 88),Z5010,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2144 108),(R Z6393 u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3203,Z7242,Z3203,Z3203⟩⟩,⟨⟨(R u27 Z518 27),Z4432,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5376,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2335,(R Z6745 u118 118),Z2335,Z2335⟩,⟨Z3446,Z7522,Z3446,Z3446⟩⟩,⟨⟨Z691,Z4592,Z691,Z691⟩,⟨Z1546,Z5580,Z1546,Z1546⟩,⟨(R u52 Z2555 52),Z6895,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3745,(R (R Z7794 u118 118) u119 119),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),(R Z4797 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6040,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2975 121),(R Z7092 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z349,Z4272,Z349,Z349⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5092,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),Z6546,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3270,Z7278,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z577 16),Z4474,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u21 Z1467 21),Z5415,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2376 u102 102),Z6770,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3522,(R Z7559 u119 119),Z3522,Z3522⟩⟩,⟨⟨Z724,Z4630,Z724,Z724⟩,⟨(R u91 Z1585 91),Z5669,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u116 116),Z6922,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4849 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R Z6098 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7139,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4312,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,Z5177,Z1350,Z1350⟩,⟨(R u108 Z2263 108),(R Z6662 u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3333,(R Z7318 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z643 u5 5),Z4520,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1508,Z5462,Z1508,Z1508⟩,⟨Z2406,Z6833,Z2406,Z2406⟩,⟨Z3602,Z7718,Z3602,Z3602⟩⟩,⟨⟨(R Z774 u80 80),Z4672,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5755,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6983,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4000 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4732,Z883,Z883⟩,⟨Z1786,Z5844,Z1786,Z1786⟩,⟨(R u57 Z2915 57),(R Z7026 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z184,Z4182,Z184,Z184⟩,⟨Z1148,(R Z4889 u8 8),Z1148,Z1148⟩,⟨(R u121 Z2096 121),(R Z6227 u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3158,(R Z7185 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z497,Z4390,Z497,Z497⟩,⟨(R u91 Z1390 91),Z5340,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z6726,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3388,(R Z7390 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z679,Z4566,Z679,Z679⟩,⟨Z1533,Z5507,Z1533,Z1533⟩,⟨(R u57 Z2490 57),(R Z6875 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3668,(R Z7761 u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,(R Z4767 u8 8),Z931,Z931⟩,⟨(R u108 Z1846 108),Z5986,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2944 121),(R Z7052 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5065,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u108 Z2156 108),Z6512,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3209 u118 118),(R Z7247 u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u91 Z541 91),Z4444,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z5381,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6750,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3470,(R Z7529 u119 119),Z3470,Z3470⟩⟩,⟨⟨Z705,Z4600,Z705,Z705⟩,⟨Z1550,Z5596,Z1550,Z1550⟩,⟨Z2587,(R Z6900 u128 128),Z2587,Z2587⟩,⟨Z3750,(R Z7835 u119 119),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z999 52),(R Z4811 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1896 101),Z6060,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2979 121),Z7119,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u88 Z382 88),Z4280,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),(R Z6560 u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3277,(R Z7284 u118 118),Z3277,Z3277⟩⟩,⟨⟨(R u108 Z600 108),Z4486,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1495 u85 85),Z5428,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2381 u102 102),(R Z6777 u119 119),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3563,(R (R Z7566 u119 119) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z733 16),Z4646,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1592 91),Z5710,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2650 52),(R Z6929 u118 118),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R Z4856 u8 8),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6130,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3105,Z7158,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z443 65),Z4326,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1355,Z5191,Z1355,Z1355⟩,⟨(R u108 Z2267 108),(R Z6672 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3351,(R Z7350 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z650,Z4530,Z650,Z650⟩,⟨Z1513,Z5470,Z1513,Z1513⟩,⟨Z2427,(R Z6838 u128 128),Z2427,Z2427⟩,⟨Z3620,(R Z7724 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u16 Z780 16),Z4684,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5769,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6990 u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z789 16),Z4698,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1733 u38 38),Z5777,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6998 u118 118),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z139,Z4148,Z139,Z139⟩,⟨(R u21 Z1104 21),(R Z4861 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z6160 u118 118),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z3118 57),(R Z7165 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z472,Z4344,Z472,Z472⟩,⟨(R u91 Z1378 91),Z5297,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),(R (R Z6704 u118 118) u119 119),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3359,(R Z7359 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z668,Z4544,Z668,Z668⟩,⟨Z1518,Z5491,Z1518,Z1518⟩,⟨Z2433,(R Z6846 u119 119),Z2433,Z2433⟩,⟨Z3639,(R (R Z7732 u119 119) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4012 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R Z4749 u8 8),Z901,Z901⟩,⟨Z1812,Z5854,Z1812,Z1812⟩,⟨(R u121 Z2932 121),(R (R Z7035 u118 118) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z192,Z4202,Z192,Z192⟩,⟨(R u88 Z1180 88),(R Z4896 u8 8),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2124,(R Z6285 u119 119),Z2124,Z2124⟩,⟨Z3174,Z7209,Z3174,Z3174⟩⟩,⟨⟨Z506,Z4412,Z506,Z506⟩,⟨(R u27 Z1395 27),Z5357,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z6732,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3417,Z7512,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z684 16),Z4580,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1539,Z5530,Z1539,Z1539⟩,⟨(R u121 Z2525 121),(R (R Z6883 u119 119) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3715,Z7782,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z4779 u8 8),Z936,Z936⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6020 u118 118),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2951 57),(R Z7066 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4250,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5082,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2168,(R Z6526 u119 119),Z2168,Z2168⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7255 u119 119),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4460,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z5403,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2356,Z6759,Z2356,Z2356⟩,⟨Z3493,(R Z7537 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z716,Z4616,Z716,Z716⟩,⟨(R u27 Z1559 27),Z5616,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u118 118),Z6908,(R Z2592 u118 118),(R Z2592 u118 118)⟩,⟨Z3757,(R (R Z7846 u118 118) u119 119),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4102,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),(R Z4827 u8 8),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1902 101),Z6080,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7127 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u88 Z391 88),Z4292,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1324,Z5154,Z1324,Z1324⟩,⟨(R u108 Z2256 108),Z6580,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3317,(R (R Z7292 u119 119) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z612 u80 80),Z4504,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1501,Z5443,Z1501,Z1501⟩,⟨Z2389,Z6800,Z2389,Z2389⟩,⟨Z3572,(R Z7695 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z765,Z4656,Z765,Z765⟩,⟨Z1606,Z5735,Z1606,Z1606⟩,⟨(R u52 Z2661 52),Z6950,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3980 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4706,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1752,Z5782,Z1752,Z1752⟩,⟨(R (R Z2779 u38 38) u56 56),Z7004,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z162 u8 8),Z4156,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1114,(R Z4867 u8 8),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2056 104) 120),Z6179,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u121 Z3138 121),(R (R Z7172 u119 119) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z481,Z4360,Z481,Z481⟩,⟨(R u91 Z1382 91),Z5321,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6714,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3376,(R Z7367 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z672 16),Z4552,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1524,Z5496,Z1524,Z1524⟩,⟨(R u16 Z2439 16),(R Z6853 u118 118),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3645,(R Z7739 u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4023 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z4753 u8 8),Z907,Z907⟩,⟨Z1817,(R Z5946 u119 119),Z1817,Z1817⟩,⟨(R u121 Z2936 121),Z7042,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4214,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4903 u8 8),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2138 u44 44),(R Z6389 u118 118),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3183,(R Z7214 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z510,Z4426,Z510,Z510⟩,⟨(R u27 Z1399 27),Z5370,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨Z3441,(R Z7519 u118 118),Z3441,Z3441⟩⟩,⟨⟨Z688,Z4587,Z688,Z688⟩,⟨Z1543,Z5572,Z1543,Z1543⟩,⟨Z2548,Z6890,Z2548,Z2548⟩,⟨Z3724,(R Z7788 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R Z4793 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z6030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2956 57),Z7086,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4262,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨(R Z2195 u44 44),(R Z6532 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3265,(R Z7262 u118 118),Z3265,Z3265⟩⟩,⟨⟨Z565,Z4468,Z565,Z565⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨Z2368,Z6765,Z2368,Z2368⟩,⟨Z3517,(R Z7555 u119 119),Z3517,Z3517⟩⟩,⟨⟨(R Z720 u80 80),Z4624,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1570 27),Z5656,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2606,(R Z6915 u119 119),Z2606,Z2606⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),(R Z4836 u8 8),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1970 37),(R Z6093 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7134 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨(R u108 Z2260 108),(R Z6594 u119 119),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3325,Z7314,Z3325,Z3325⟩⟩,⟨⟨(R Z639 u5 5),Z4514,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1505,Z5457,Z1505,Z1505⟩,⟨Z2402,(R Z6805 u128 128),Z2402,Z2402⟩,⟨Z3579,(R Z7702 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z771 u80 80),Z4668,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1622 16),Z5741,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z6957 u119 119),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3990 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4726,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1763 u102 102),Z5840,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2829 u56 56),Z7022,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z166 u8 8),Z4168,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1135 88),(R Z4886 u8 8),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u57 Z2074 57),(R Z6222 u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3149 121),Z7179,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z488,Z4368,Z488,Z488⟩,⟨(R u91 Z1387 91),Z5333,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6721,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3384,(R Z7386 u119 119),Z3384,Z3384⟩⟩,⟨⟨Z676,Z4560,Z676,Z676⟩,⟨Z1528,Z5501,Z1528,Z1528⟩,⟨(R u104 Z2463 104),(R Z6871 u118 118),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3663,(R Z7757 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z4762 u8 8),Z922,Z922⟩,⟨(R u52 Z1828 52),Z5963,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2941 121),Z7048,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4224,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5020,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u108 Z2145 108),(R Z6394 u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7243,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z520 27),Z4434,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1404 27),Z5377,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R Z6746 u119 119),Z2341,Z2341⟩,⟨Z3447,Z7525,Z3447,Z3447⟩⟩,⟨⟨Z702,Z4594,Z702,Z702⟩,⟨Z1547,Z5584,Z1547,Z1547⟩,⟨(R u52 Z2557 52),Z6896,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3746,(R (R Z7795 u118 118) u128 128),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),(R Z4803 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6046,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2976 121),(R Z7093 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z350,Z4274,Z350,Z350⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5100,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z6548,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3271,(R Z7280 u118 118),Z3271,Z3271⟩⟩,⟨⟨(R Z589 u44 44),Z4476,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,Z5417,Z1470,Z1470⟩,⟨(R Z2377 u102 102),Z6773,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3524,(R Z7560 u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z726 16),Z4638,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1586 91),Z5671,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2645 u116 116) u119 119),Z6923,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4852 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R Z6100 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3052,(R Z7142 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z417 1),Z4318,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1351,Z5180,Z1351,Z1351⟩,⟨(R u108 Z2264 108),(R Z6664 u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3337,Z7343,Z3337,Z3337⟩⟩,⟨⟨Z645,Z4522,Z645,Z645⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨Z2407,Z6834,Z2407,Z2407⟩,⟨Z3603,(R Z7720 u118 118),Z3603,Z3603⟩⟩,⟨⟨(R Z775 u80 80),Z4674,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5760,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,Z6986,Z2700,Z2700⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z4733 u8 8),Z885,Z885⟩,⟨Z1787,Z5846,Z1787,Z1787⟩,⟨(R u57 Z2924 57),(R Z7028 u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z188,Z4184,Z188,Z188⟩,⟨(R u21 Z1164 21),(R Z4891 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),(R Z6228 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3160,(R Z7186 u119 119),Z3160,Z3160⟩⟩,⟨⟨Z498,Z4394,Z498,Z498⟩,⟨(R u91 Z1391 91),Z5341,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),(R Z6728 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3390,(R Z7391 u128 128),Z3390,Z3390⟩⟩,⟨⟨Z680,Z4568,Z680,Z680⟩,⟨Z1535,Z5508,Z1535,Z1535⟩,⟨(R u57 Z2493 57),(R Z6876 u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3670,(R Z7762 u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4044 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4773 u8 8),Z932,Z932⟩,⟨Z1848,Z5987,Z1848,Z1848⟩,⟨(R u121 Z2945 121),Z7054,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z294,Z4234,Z294,Z294⟩,⟨(R u88 Z1241 88),Z5066,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 Z2157 108),Z6514,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3210 u118 118) u128 128),Z7248,(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4446,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z5395,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6753,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3472,(R Z7530 u128 128),Z3472,Z3472⟩⟩,⟨⟨Z706,Z4604,Z706,Z706⟩,⟨Z1551,Z5601,Z1551,Z1551⟩,⟨(R (R Z2588 u116 116) u118 118),Z6901,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩,⟨Z3752,(R Z7836 u128 128),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z1004 52),(R Z4816 u8 8),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1897 101),Z6062,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2980 121),Z7122,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u104 Z383 104),Z4282,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),(R Z6561 u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3280,(R Z7285 u119 119),Z3280,Z3280⟩⟩,⟨⟨Z605,Z4488,Z605,Z605⟩,⟨Z1496,Z5430,Z1496,Z1496⟩,⟨Z2382,(R Z6778 u128 128),Z2382,Z2382⟩,⟨Z3564,Z7688,Z3564,Z3564⟩⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨(R u91 Z1596 91),Z5712,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2651 52),(R Z6930 u119 119),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1100 21),(R Z4857 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1995 101),Z6134,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z3106 57),(R Z7160 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨(R u108 Z2268 108),(R Z6678 u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3352,(R Z7352 u128 128),Z3352,Z3352⟩⟩,⟨⟨Z656,Z4532,Z656,Z656⟩,⟨Z1514,Z5471,Z1514,Z1514⟩,⟨Z2429,Z6839,Z2429,Z2429⟩,⟨Z3632,(R Z7725 u119 119),Z3632,Z3632⟩⟩,⟨⟨(R u16 Z781 16),Z4686,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5772,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R Z6991 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3891,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z790 16),Z4700,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1734 u38 38),Z5778,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6999 u119 119),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z141,Z4150,Z141,Z141⟩,⟨(R u21 Z1105 21),(R Z4863 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u120 (R u104 Z2047 104) 120),(R Z6162 u119 119),(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u121 Z3132 121),(R Z7166 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z475,Z4346,Z475,Z475⟩,⟨(R u91 Z1379 91),Z5316,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2274 108),(R (R Z6706 u118 118) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R Z7360 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z669,Z4546,Z669,Z669⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨Z2434,(R Z6847 u128 128),Z2434,Z2434⟩,⟨Z3641,Z7735,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4014 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R Z4750 u8 8),Z904,Z904⟩,⟨Z1813,Z5860,Z1813,Z1813⟩,⟨(R u121 Z2933 121),(R (R Z7036 u119 119) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z193,Z4204,Z193,Z193⟩,⟨(R u88 Z1182 88),(R Z4897 u8 8),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2134,Z6362,Z2134,Z2134⟩,⟨Z3178,Z7210,Z3178,Z3178⟩⟩,⟨⟨Z507,Z4414,Z507,Z507⟩,⟨(R u27 Z1396 27),Z5360,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6734,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3418,Z7513,Z3418,Z3418⟩⟩,⟨⟨(R u16 Z685 16),Z4582,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1540,Z5537,Z1540,Z1540⟩,⟨(R u121 Z2529 121),Z6884,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3716,(R Z7784 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),(R Z4785 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1857 104),(R Z6021 u119 119),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2952 57),(R Z7067 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5083,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2170,(R Z6529 u128 128),Z2170,Z2170⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7256 u128 128),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4462,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5405,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R Z6761 u118 118),Z2362,Z2362⟩,⟨Z3495,(R Z7538 u128 128),Z3495,Z3495⟩⟩,⟨⟨Z717,Z4618,Z717,Z717⟩,⟨(R u27 Z1560 27),Z5636,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6911,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3763,(R (R Z7847 u118 118) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4110,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1021 88),(R Z4828 u8 8),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6082,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7128,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u104 Z392 104),Z4296,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1329,Z5156,Z1329,Z1329⟩,⟨(R u108 Z2257 108),(R Z6590 u118 118),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3319,Z7309,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨Z1502,Z5448,Z1502,Z1502⟩,⟨Z2392,Z6801,Z2392,Z2392⟩,⟨Z3574,(R Z7696 u128 128),Z3574,Z3574⟩⟩,⟨⟨Z766,Z4662,Z766,Z766⟩,⟨(R u16 Z1609 16),Z5736,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2662 52),Z6953,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4708,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1759 u102 102),Z5786,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2819,(R Z7006 u118 118),Z2819,Z2819⟩⟩,⟨⟨(R Z163 u8 8),Z4162,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1115,(R Z4881 u8 8),Z1115,Z1115⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6194,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z3142 121),Z7174,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z482,Z4362,Z482,Z482⟩,⟨(R u91 Z1383 91),Z5322,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),Z6715,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3378,(R Z7369 u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z673 16),Z4554,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1525,Z5497,Z1525,Z1525⟩,⟨(R u16 Z2445 16),(R Z6854 u119 119),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3649,(R Z7740 u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z4754 u8 8),Z908,Z908⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u121 Z2938 121),Z7043,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z247,Z4218,Z247,Z247⟩,⟨(R u88 Z1232 88),Z4923,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2140 u44 44),(R Z6390 u118 118),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3184,Z7238,Z3184,Z3184⟩⟩,⟨⟨Z511,Z4428,Z511,Z511⟩,⟨(R u27 Z1400 27),Z5371,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨Z3443,(R Z7520 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z689,Z4588,Z689,Z689⟩,⟨Z1544,Z5574,Z1544,Z1544⟩,⟨(R u52 Z2553 52),Z6891,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3742,(R Z7789 u119 119),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),(R Z4794 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6034,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2973 121),Z7089,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4264,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5090,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z6534,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3267,(R Z7263 u119 119),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z570 16),Z4470,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1455 21),Z5410,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,Z6768,Z2371,Z2371⟩,⟨Z3519,(R Z7556 u128 128),Z3519,Z3519⟩⟩,⟨⟨(R Z721 u80 80),Z4626,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2641 u116 116) u119 119),(R Z6916 u128 128),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u116 116),(R Z4838 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1971 37),(R Z6094 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7135 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4308,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5175,Z1345,Z1345⟩,⟨(R u108 Z2261 108),(R Z6598 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3326,Z7315,Z3326,Z3326⟩⟩,⟨⟨(R Z640 u5 5),Z4516,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨Z2403,Z6829,Z2403,Z2403⟩,⟨Z3589,(R Z7703 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R Z772 u80 80),Z4670,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1634 88),Z5744,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z6958 u128 128),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),Z4728,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨(R Z2830 u56 56),(R Z7024 u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z167 u8 8),Z4178,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1138,(R Z4887 u8 8),Z1138,Z1138⟩,⟨(R u57 Z2076 57),(R Z6225 u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z3150 121),Z7182,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2294 37),Z6722,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3385,(R Z7387 u128 128),Z3385,Z3385⟩⟩,⟨⟨Z677,Z4562,Z677,Z677⟩,⟨Z1529,Z5502,Z1529,Z1529⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6872 u119 119),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3665,(R Z7758 u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R Z4038 u8 8),Z35,Z35⟩,⟨Z924,(R Z4763 u8 8),Z924,Z924⟩,⟨(R u52 Z1834 52),Z5974,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2942 121),(R Z7050 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4226,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5039,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R u108 Z2154 108),(R Z6398 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7245 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4438,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),Z5379,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R Z6747 u128 128),Z2342,Z2342⟩,⟨Z3449,Z7526,Z3449,Z3449⟩⟩,⟨⟨Z703,Z4596,Z703,Z703⟩,⟨Z1548,Z5587,Z1548,Z1548⟩,⟨Z2560,(R Z6898 u118 118),Z2560,Z2560⟩,⟨Z3747,(R (R Z7796 u119 119) u128 128),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z4807 u8 8),Z985,Z985⟩,⟨(R u101 Z1894 101),Z6048,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2977 121),(R Z7094 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z352,Z4276,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5104,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6552,Z2222,Z2222⟩,⟨Z3274,(R Z7281 u119 119),Z3274,Z3274⟩⟩,⟨⟨Z593,Z4480,Z593,Z593⟩,⟨Z1483,Z5420,Z1483,Z1483⟩,⟨(R Z2379 u102 102),Z6774,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3525,(R (R Z7564 u118 118) u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z728 16),Z4642,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z5691,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2646 u119 119),Z6926,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4853 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6126,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u108 Z3094 108),(R Z7143 u119 119),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5184,Z1353,Z1353⟩,⟨(R u108 Z2265 108),(R Z6665 u119 119),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨Z1511,Z5467,Z1511,Z1511⟩,⟨Z2415,(R Z6836 u118 118),Z2415,Z2415⟩,⟨Z3604,(R Z7721 u119 119),Z3604,Z3604⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5767,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),Z6987,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4006 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z4741 u8 8),Z894,Z894⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨(R u57 Z2929 57),(R Z7029 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z189,Z4186,Z189,Z189⟩,⟨Z1167,(R Z4892 u8 8),Z1167,Z1167⟩,⟨Z2112,(R Z6232 u128 128),Z2112,Z2112⟩,⟨Z3161,Z7204,Z3161,Z3161⟩⟩,⟨⟨Z499,Z4396,Z499,Z499⟩,⟨(R u91 Z1392 91),Z5350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R Z6729 u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3412,(R (R Z7395 u118 118) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z681,Z4570,Z681,Z681⟩,⟨Z1536,Z5510,Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R Z6877 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3707,(R (R Z7766 u118 118) u119 119),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4046 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z4774 u8 8),Z933,Z933⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5990,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2946,Z7058,Z2946,Z2946⟩⟩,⟨⟨(R Z295 u102 102),Z4242,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5067,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u108 Z2158 108),Z6516,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z546 91),Z4448,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z5397,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6754,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3475,Z7533,Z3475,Z3475⟩⟩,⟨⟨Z707,Z4610,Z707,Z707⟩,⟨Z1552,Z5602,Z1552,Z1552⟩,⟨(R (R Z2589 u116 116) u118 118),Z6903,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3754,(R (R Z7840 u118 118) u119 119),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z1005 52),(R Z4820 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1898 101),Z6064,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u88 Z385 88),Z4284,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R u108 Z2253 108),(R Z6562 u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3283,(R Z7286 u128 128),Z3283,Z3283⟩⟩,⟨⟨(R u108 Z606 108),Z4490,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1498 u85 85),Z5431,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2383,Z6795,Z2383,Z2383⟩,⟨Z3566,Z7691,Z3566,Z3566⟩⟩,⟨⟨Z761,Z4650,Z761,Z761⟩,⟨(R u91 Z1597 91),Z5716,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2655 52),(R Z6931 u128 128),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1101 21),(R Z4858 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1997 101),(R Z6157 u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z3110 57),(R Z7161 u119 119),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z459,Z4330,Z459,Z459⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨(R u108 Z2269 108),(R Z6682 u119 119),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3353,Z7353,Z3353,Z3353⟩⟩,⟨⟨Z660,Z4534,Z660,Z660⟩,⟨Z1515,Z5472,Z1515,Z1515⟩,⟨Z2430,Z6842,Z2430,Z2430⟩,⟨Z3633,(R Z7726 u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u16 Z783 16),Z4688,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5773,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6992,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33940 ok33940)
